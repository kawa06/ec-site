'use strict';
/* トレカ販売サイト（ECサイト / standalone）— 買取サイトと同じ構成で動作する。
   決済は管理画面で Stripe／Square を選べる（§186）。オンラインは Stripe Checkout か
   Square 決済リンク、店頭レジは Stripe Terminal か Square Terminal。キー／トークンは
   管理画面から設定でき（DBに保存）、環境変数はフォールバックとして使う。
   キーが無い／決済が無効の場合は「注文のみ」モード（注文を受け付け、支払いは店舗からの案内）。
   送料は発送元（兵庫県）から届け先の都道府県（地域区分）ごとに変わる送料表方式。 */
const http = require('http');
const https = require('https');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const zlib = require('zlib');
const dns = require('dns');
const net = require('net');

const PORT = process.env.PORT || 3000;
const DATA_DIR = process.env.DATA_DIR || path.join(__dirname, 'data');
const UPLOAD_DIR = path.join(DATA_DIR, 'uploads');
fs.mkdirSync(UPLOAD_DIR, { recursive: true });
/* 仕入レシート画像の保存先。公開フォルダ（uploads）には置かず、管理認証付き
   エンドポイント経由でのみ配信する（本人確認書類と同じ考え方） */
const RECEIPT_DIR = path.join(DATA_DIR, 'purchase-receipts');
fs.mkdirSync(RECEIPT_DIR, { recursive: true });
/* レシート画像は1件につき複数枚（最大10枚）。1枚10MBまで、1回の送信合計15MBまで */
const RECEIPT_IMAGE_MAX = 10;
const RECEIPT_IMAGE_MAX_BYTES = 10 * 1024 * 1024;
const RECEIPT_IMAGES_TOTAL_MAX_BYTES = 15 * 1024 * 1024;
const DB_FILE = path.join(DATA_DIR, 'db.json');
const PUBLIC_DIR = path.join(__dirname, 'public');

/* Stripe クライアントの解決：管理画面で保存したキー（DB）を優先し、
   無ければ環境変数 STRIPE_SECRET_KEY をフォールバックとして使う。
   管理画面の「Stripe決済 有効／無効」が無効の間は、キーがあっても決済しない（注文のみモード）。
   キーはサーバー側でのみ保持し、APIレスポンスには末尾4文字以外の形で絶対に出さない。 */
let StripeLib = null;
try { StripeLib = require('stripe'); } catch (e) { console.error('stripe パッケージを読み込めませんでした:', e.message); }
/* Stripe API の接続先。通常は api.stripe.com。環境変数 STRIPE_API_BASE_URL は
   起動時にだけ読み（管理画面・リクエストからは変更できない）、ローカルでのモック検証用。
   http は localhost のときだけ許可し、それ以外は https のみ受け付ける */
const STRIPE_API_OPTIONS = (() => {
  const raw = process.env.STRIPE_API_BASE_URL;
  if (!raw) return null;
  try {
    const u = new URL(raw);
    const local = ['localhost', '127.0.0.1', '::1'].includes(u.hostname);
    if (u.protocol !== 'https:' && !(u.protocol === 'http:' && local)) return null;
    return { host: u.hostname, port: u.port ? Number(u.port) : (u.protocol === 'https:' ? 443 : 80), protocol: u.protocol.replace(':', '') };
  } catch { return null; }
})();
const clientCache = new Map();
function stripeClientForKey(key) {
  if (!key || !StripeLib) return null;
  if (!clientCache.has(key)) {
    try { clientCache.set(key, STRIPE_API_OPTIONS ? StripeLib(key, STRIPE_API_OPTIONS) : StripeLib(key)); } catch (e) { return null; }
  }
  return clientCache.get(key);
}
/* 現在有効なキーと、その出所（'admin'=管理画面で保存 / 'env'=環境変数 / null=未設定） */
function stripeKeySource() {
  if (db && db.settings.stripeSecretKey) return { key: db.settings.stripeSecretKey, source: 'admin' };
  if (process.env.STRIPE_SECRET_KEY) return { key: process.env.STRIPE_SECRET_KEY, source: 'env' };
  return { key: null, source: null };
}
function stripeClient() {
  if (!db || db.settings.stripePaymentsEnabled === false) return null;
  return stripeClientForKey(stripeKeySource().key);
}
const stripeEnabled = () => !!stripeClient();
/* Stripe Terminal（店頭カード決済）用クライアント。オンライン決済の有効／無効とは独立に、
   Terminal 自体の有効設定とリーダー登録で制御する。キーはオンラインと同じものを共用する */
function stripeTerminalClient() {
  if (!db || db.settings.stripeTerminalEnabled !== true) return null;
  return stripeClientForKey(stripeKeySource().key);
}
function stripeTerminalConfigured() {
  return !!(db && db.settings.stripeTerminalEnabled === true && db.settings.stripeTerminalReaderId && stripeKeySource().key);
}
/* ---- §186 Square 決済（オンライン＝決済リンク／店頭＝Square Terminal） ----
   管理画面で Stripe／Square を選ぶ（settings.paymentProvider）。選んだ方が
   オンライン決済と店頭レジのカード払いの両方に使われる。ただし切り替え前に
   作られた未払い注文・追加請求は、記録された決済方法（payMethod）の方で
   支払い・検証・返金を続ける（キーは両方保持したまま）。
   アクセストークンはサーバー側でのみ保持し、末尾4文字以外は返さない。
   接続先は本番 connect.squareup.com／テスト connect.squareupsandbox.com。
   環境変数 SQUARE_API_BASE_URL は起動時にだけ読み、ローカル検証用に使う
   （http は localhost のときだけ許可。Stripe と同じ考え方） */
const SQUARE_API_BASE_OVERRIDE = (() => {
  const raw = process.env.SQUARE_API_BASE_URL;
  if (!raw) return null;
  try {
    const u = new URL(raw);
    const local = ['localhost', '127.0.0.1', '::1'].includes(u.hostname);
    if (u.protocol !== 'https:' && !(u.protocol === 'http:' && local)) return null;
    return raw.replace(/\/+$/, '');
  } catch { return null; }
})();
function squareTokenSource() {
  if (db && db.settings.squareAccessToken) return { token: db.settings.squareAccessToken, source: 'admin' };
  if (process.env.SQUARE_ACCESS_TOKEN) return { token: process.env.SQUARE_ACCESS_TOKEN, source: 'env' };
  return { token: null, source: null };
}
function squareLocationId() {
  return (db && db.settings.squareLocationId) || process.env.SQUARE_LOCATION_ID || '';
}
function squareEnvironment() {
  return db && db.settings.squareEnvironment === 'sandbox' ? 'sandbox' : 'production';
}
function squareApiBase(envOverride) {
  if (SQUARE_API_BASE_OVERRIDE) return SQUARE_API_BASE_OVERRIDE;
  return (envOverride || squareEnvironment()) === 'sandbox'
    ? 'https://connect.squareupsandbox.com' : 'https://connect.squareup.com';
}
/* Square API 呼び出し。失敗時は errors[0].detail を message にした Error を投げる */
function squareApi(method, apiPath, body, opts) {
  const o = opts || {};
  const token = o.token || squareTokenSource().token;
  if (!token) return Promise.reject(new Error('Squareアクセストークンが設定されていません'));
  const url = new URL(squareApiBase(o.environment) + apiPath);
  const payload = body === undefined ? null : JSON.stringify(body);
  const lib = url.protocol === 'http:' ? http : https;
  return new Promise((resolve, reject) => {
    const req = lib.request({
      hostname: url.hostname,
      port: url.port ? Number(url.port) : (url.protocol === 'http:' ? 80 : 443),
      path: url.pathname + url.search,
      method,
      headers: {
        Authorization: 'Bearer ' + token,
        'Square-Version': '2024-10-17',
        'Content-Type': 'application/json',
        ...(payload ? { 'Content-Length': Buffer.byteLength(payload) } : {}),
      },
      timeout: 20000,
    }, (res) => {
      const chunks = [];
      res.on('data', (c) => chunks.push(c));
      res.on('end', () => {
        let data = null;
        try { data = JSON.parse(Buffer.concat(chunks).toString('utf8') || '{}'); } catch { data = {}; }
        if (res.statusCode >= 200 && res.statusCode < 300) return resolve(data);
        const errs = data && Array.isArray(data.errors) ? data.errors : [];
        const detail = errs.map((e) => e.detail || e.code || '').filter(Boolean).join('／');
        const err = new Error(detail || ('Square APIエラー（HTTP ' + res.statusCode + '）'));
        err.squareStatus = res.statusCode;
        err.squareErrors = errs;
        reject(err);
      });
    });
    req.on('timeout', () => req.destroy(new Error('Squareへの接続がタイムアウトしました')));
    req.on('error', reject);
    if (payload) req.write(payload);
    req.end();
  });
}
const squareConfigured = () => !!(squareTokenSource().token && squareLocationId());
function squareEnabled() {
  return !!(db && db.settings.squarePaymentsEnabled !== false && squareConfigured());
}
function squareTerminalConfigured() {
  return !!(db && db.settings.squareTerminalEnabled === true && db.settings.squareTerminalDeviceId && squareTokenSource().token);
}
/* 選ばれている決済方法（'stripe' | 'square'）。旧データ・不正値は Stripe */
function paymentProvider() {
  return db && db.settings.paymentProvider === 'square' ? 'square' : 'stripe';
}
const paymentProviderName = (provider) => (provider === 'square' ? 'Square' : 'Stripe');
/* オンライン決済が使えるか（選んだ方で判定）。stripeEnabled は Stripe 専用のまま残し、
   注文・追加請求・公開APIはこちらの onlinePaymentEnabled を使う */
function onlinePaymentEnabled() {
  return paymentProvider() === 'square' ? squareEnabled() : stripeEnabled();
}
/* 店頭レジのカード端末が使えるか（選んだ方で判定） */
function terminalConfigured() {
  return paymentProvider() === 'square' ? squareTerminalConfigured() : stripeTerminalConfigured();
}
const TERMINAL_PAYMENT_METHOD_SQUARE = 'Square Terminal（カード）';
function terminalPaymentMethodLabel() {
  return paymentProvider() === 'square' ? TERMINAL_PAYMENT_METHOD_SQUARE : TERMINAL_PAYMENT_METHOD;
}

const ORDER_STATUSES = ['注文受付', '支払い済み', '発送済み', '完了', 'キャンセル'];
/* お問い合わせ・メッセージのステータス（買取サイトと共通） */
const INQUIRY_STATUSES = ['未対応', '対応中', '完了'];
/* 会員ランク：買取サイトと同じ考え方で、購入実績（支払い済み・キャンセル以外の注文の
   件数と税込合計額）から自動判定する。両方の条件（件数・金額）を満たした最高ランクになる。
   店頭販売（POS・完了・支払い済み）も実績に含める。未払いの注文受付は含めない。
   ランクは2〜10段階で、管理画面で追加・削除・名前・条件を変更できる
   （商品のランク制限はIDで参照する。IDは一度決めたら変えない安定した識別子）。
   先頭が全会員の初期ランクで、削除できず条件は常に0件・0円に固定する。
   初期値（新規・複製・譲渡用リセット時）は5段階。既存DBの保存済みランクは
   そのまま保持し、初期値へ寄せたり改名したりしない */
/* pointEarnAmount/pointEarnPoints はランク別のポイント付与レート上書き
   （◯円ごとに◯ポイント）。null＝店舗全体のレート（初期値300円=1ポイント）に従う */
const DEFAULT_RANK_TIERS = [
  { id: 'regular', name: 'ノーマル', minCount: 0, minAmount: 0, icon: '', pointEarnAmount: null, pointEarnPoints: null },
  { id: 'bronze', name: 'ブロンズ', minCount: 3, minAmount: 30000, icon: '', pointEarnAmount: null, pointEarnPoints: null },
  { id: 'silver', name: 'シルバー', minCount: 10, minAmount: 150000, icon: '', pointEarnAmount: null, pointEarnPoints: null },
  { id: 'gold', name: 'ゴールド', minCount: 25, minAmount: 500000, icon: '', pointEarnAmount: null, pointEarnPoints: null },
  { id: 'secret', name: 'シークレット', minCount: 50, minAmount: 1000000, icon: '', pointEarnAmount: null, pointEarnPoints: null },
];
const RANK_TIER_MIN = 2;
const RANK_TIER_MAX = 10;
const RANK_MIN_COUNT_MAX = 100000;
const RANK_MIN_AMOUNT_MAX = 100000000;
/* ランクIDの形式。'member' は商品の「会員限定」を表す予約値なのでランクIDには使えない */
const RANK_TIER_ID_RE = /^[A-Za-z0-9][A-Za-z0-9_-]{0,63}$/;
const isValidRankTierId = (id) => typeof id === 'string' && id !== 'member' && RANK_TIER_ID_RE.test(id);
function defaultRankTiers() { return JSON.parse(JSON.stringify(DEFAULT_RANK_TIERS)); }
/* 保存済みランク設定の正規化：有効な保存値（2〜10段階・ID重複なし・名前1〜20文字・
   条件が整数で単調非減少）は名前・条件・アイコン・IDをそのまま保持する。
   欠落・不正な場合だけ初期値（5段階）に戻す。先頭の条件は0・0に固定し、
   アイコンは旧データ・不正値を ''（未設定＝アイコンなし表示）にする */
function normalizeRankTiers(input) {
  if (!Array.isArray(input) || input.length < RANK_TIER_MIN || input.length > RANK_TIER_MAX) return defaultRankTiers();
  const seen = new Set();
  const tiers = [];
  for (let i = 0; i < input.length; i++) {
    const t = input[i];
    if (!t || typeof t !== 'object' || !isValidRankTierId(t.id) || seen.has(t.id)) return defaultRankTiers();
    seen.add(t.id);
    const name = typeof t.name === 'string' ? t.name.trim() : '';
    if (!name || name.length > 20) return defaultRankTiers();
    if (!Number.isInteger(t.minCount) || t.minCount < 0 || t.minCount > RANK_MIN_COUNT_MAX) return defaultRankTiers();
    if (!Number.isInteger(t.minAmount) || t.minAmount < 0 || t.minAmount > RANK_MIN_AMOUNT_MAX) return defaultRankTiers();
    const icon = (typeof t.icon === 'string' && /^\/uploads\/[A-Za-z0-9._-]+$/.test(t.icon)) ? t.icon : '';
    // ランク別ポイント付与レート上書き：両方とも有効な整数のときだけ保持し、
    // 片方だけ・不正値は null（全体レートに従う）にする。旧データは null で補完される
    const pea = Number.isInteger(t.pointEarnAmount) && t.pointEarnAmount >= 1 && t.pointEarnAmount <= 1000000 ? t.pointEarnAmount : null;
    const pep = Number.isInteger(t.pointEarnPoints) && t.pointEarnPoints >= 1 && t.pointEarnPoints <= 10000 ? t.pointEarnPoints : null;
    tiers.push({ id: t.id, name, minCount: i === 0 ? 0 : t.minCount, minAmount: i === 0 ? 0 : t.minAmount, icon,
      pointEarnAmount: (pea && pep) ? pea : null, pointEarnPoints: (pea && pep) ? pep : null });
  }
  for (let i = 1; i < tiers.length; i++) {
    if (tiers[i].minCount < tiers[i - 1].minCount || tiers[i].minAmount < tiers[i - 1].minAmount) return defaultRankTiers();
  }
  return tiers;
}
/* 商品ごとの購入制限：
   maxQtyPerOrder  = 1回の注文での上限個数（0＝制限なし。ゲストにも適用）
   maxQtyPerMember = 会員1人あたりの累計上限個数（0＝制限なし。過去のキャンセル以外の
                     注文＋今回分で判定するため、設定された商品はログイン必須）
   minRank         = 購入に必要な最低ランク（''＝制限なし／'member'＝会員限定／
                     現在のランクID＝そのランク以上限定。ゲストは購入不可）
   smallDeliveryQtyThreshold = この商品をこの個数以上注文すると小型配送不可（0＝しきい値なし。
                     1＝常に小型配送不可で、従来の noSmallDelivery と同じ意味になる） */
/* minRank が有効か：''（制限なし）／'member'（会員限定）／現在のランクIDのいずれか。
   ランクは可変なので固定リストでは判定せず、現在の設定で判定する */
function isValidMinRank(v) {
  return v === '' || v === 'member' || normalizeRankTiers(db && db.rankTiers).some((t) => t.id === v);
}
/* 退会済み会員の匿名化表示名。退会した会員の個人情報はこの名前に置き換えて削除する */
const WITHDRAWN_NAME = '退会済みのお客様';
/* 会員番号：M + 6桁の連番（ゼロ埋め）+ チェックデジット1桁。例：連番1 → M0000019。
   チェックデジットは連番6桁に重み 3,1,3,1,3,1 を掛けた合計から (10 - 合計%10) %10 で求める
   （店頭での手入力ミスで別会員と取り違えるのを防ぐため。バーコード自体の Code 128
   チェックサムとは別物）。連番は settings.memberSeq で管理し、退会しても番号は再利用しない。
   会員番号は本人確認の手がかりであって認証情報ではない（番号でのログインは不可）。
   連番が999999を超えた場合は桁が増える（重みは左から 3,1 の繰り返し） */
function memberNumberCheckDigit(seqDigits) {
  let sum = 0;
  for (let i = 0; i < seqDigits.length; i++) sum += Number(seqDigits[i]) * (i % 2 === 0 ? 3 : 1);
  return String((10 - (sum % 10)) % 10);
}
function formatMemberNumber(seq) {
  const digits = String(seq).padStart(6, '0');
  return 'M' + digits + memberNumberCheckDigit(digits);
}
function isValidMemberNumber(v) {
  if (typeof v !== 'string' || !/^M\d{7,}$/.test(v)) return false;
  const digits = v.slice(1, -1);
  return v.slice(-1) === memberNumberCheckDigit(digits);
}
function memberNumberSeq(v) {
  return isValidMemberNumber(v) ? parseInt(v.slice(1, -1), 10) : 0;
}
/* 次の会員番号を発行する。カウンタは単調増加のみで、退会・削除で戻すことは決してしない */
function nextMemberNumber() {
  if (!Number.isInteger(db.settings.memberSeq) || db.settings.memberSeq < 0) db.settings.memberSeq = 0;
  let num;
  do {
    db.settings.memberSeq += 1;
    num = formatMemberNumber(db.settings.memberSeq);
  } while (db.members.some((m) => m.memberNumber === num));
  return num;
}
/* 会員番号検索用の正規化：空白・ハイフンを除き大文字化する（バーコード読取はそのまま、
   手入力の小文字・区切り入りも受け付ける） */
function normalizeMemberNumberQuery(q) {
  return String(q || '').replace(/[\s-]/g, '').toUpperCase();
}
/* 商品バーコード：P + 6桁の連番（ゼロ埋め）+ チェックデジット1桁。例：連番1 → P0000019。
   会員番号（M…）と先頭文字で区別できるため、統一スキャン欄で読み取ったコードを
   接頭辞で振り分けられる（P=商品／M=会員）。チェックデジットの計算は会員番号と共通。
   連番は settings.productBarcodeSeq で管理し、商品を削除しても番号は再利用しない。
   一度発行したバーコードは固定（商品編集では変更できず、再発行もしない）。
   商品バーコードは店舗管理専用で、公開API・お客様画面には出さない。
   連番が999999を超えた場合は桁が増える（会員番号と同じ扱い） */
function formatProductBarcode(seq) {
  const digits = String(seq).padStart(6, '0');
  return 'P' + digits + memberNumberCheckDigit(digits);
}
function isValidProductBarcode(v) {
  if (typeof v !== 'string' || !/^P\d{7,}$/.test(v)) return false;
  const digits = v.slice(1, -1);
  return v.slice(-1) === memberNumberCheckDigit(digits);
}
function productBarcodeSeqOf(v) {
  return isValidProductBarcode(v) ? parseInt(v.slice(1, -1), 10) : 0;
}
/* 次の商品バーコードを発行する。カウンタは単調増加のみで、削除で戻すことは決してしない */
function nextProductBarcode() {
  if (!Number.isInteger(db.settings.productBarcodeSeq) || db.settings.productBarcodeSeq < 0) db.settings.productBarcodeSeq = 0;
  let num;
  do {
    db.settings.productBarcodeSeq += 1;
    num = formatProductBarcode(db.settings.productBarcodeSeq);
  } while (db.products.some((p) => p.barcode === num
    || (Array.isArray(p.variants) && p.variants.some((v) => v && v.barcode === num))));
  return num;
}
/* スキャン入力の正規化（会員番号検索と同じ：空白・ハイフン除去＋大文字化） */
const normalizeScanCode = normalizeMemberNumberQuery;
/* 在庫がこの数以下なら「残りわずか」表示にする */
const LOW_STOCK = 3;

/* 届け先エリア（11区分）。全47都道府県をいずれかに割り当てる。送料はエリアごとに設定する */
const AREAS = [
  { name: '関西', prefs: ['滋賀県', '京都府', '大阪府', '兵庫県', '奈良県', '和歌山県'] },
  { name: '北陸', prefs: ['富山県', '石川県', '福井県'] },
  { name: '東海', prefs: ['岐阜県', '静岡県', '愛知県', '三重県'] },
  { name: '中国', prefs: ['鳥取県', '島根県', '岡山県', '広島県', '山口県'] },
  { name: '四国', prefs: ['徳島県', '香川県', '愛媛県', '高知県'] },
  { name: '関東', prefs: ['茨城県', '栃木県', '群馬県', '埼玉県', '千葉県', '東京都', '神奈川県', '山梨県'] },
  { name: '信越', prefs: ['新潟県', '長野県'] },
  { name: '東北', prefs: ['青森県', '岩手県', '宮城県', '秋田県', '山形県', '福島県'] },
  { name: '九州', prefs: ['福岡県', '佐賀県', '長崎県', '熊本県', '大分県', '宮崎県', '鹿児島県'] },
  { name: '北海道', prefs: ['北海道'] },
  { name: '沖縄', prefs: ['沖縄県'] },
];
/* 都道府県プルダウンの表示順（北から南の標準順、47都道府県）。
   送料エリアの定義順とは独立させる（エリア判定は AREAS 側の prefs で行う） */
const PREFECTURES = [
  '北海道', '青森県', '岩手県', '宮城県', '秋田県', '山形県', '福島県',
  '茨城県', '栃木県', '群馬県', '埼玉県', '千葉県', '東京都', '神奈川県',
  '新潟県', '富山県', '石川県', '福井県', '山梨県', '長野県',
  '岐阜県', '静岡県', '愛知県', '三重県',
  '滋賀県', '京都府', '大阪府', '兵庫県', '奈良県', '和歌山県',
  '鳥取県', '島根県', '岡山県', '広島県', '山口県',
  '徳島県', '香川県', '愛媛県', '高知県',
  '福岡県', '佐賀県', '長崎県', '熊本県', '大分県', '宮崎県', '鹿児島県',
  '沖縄県',
];
const AREA_NAMES = AREAS.map((a) => a.name);
function areaOfPref(pref) {
  const a = AREAS.find((x) => x.prefs.includes(pref));
  return a ? a.name : null;
}
/* 送料の初期値（発送元＝兵庫県＝関西）。ヤマト宅急便60サイズ・関西発・
   現金決済運賃（税込、2026-12-27に公式運賃一覧表で確認。店主が現金払いのため
   キャッシュレス運賃ではなく現金運賃を採用する）。
   東北は北東北運賃（南東北より高い安全側）、東海は公式の中部運賃。
   持込割引100円・同一都道府県内運賃・契約料金は未反映で、管理画面で変更できる */
const DEFAULT_SHIPPING_TABLE = {
  '関西': 940, '北陸': 940, '東海': 940, '中国': 940, '四国': 940,
  '関東': 1060, '信越': 1060, '東北': 1320, '九州': 1060, '北海道': 1920, '沖縄': 1460,
};
/* 旧初期値（キャッシュレス運賃）。既存DBの未編集表を現金運賃へ移行する判定にだけ使う */
const OLD_CASHLESS_SHIPPING_TABLE = {
  '関西': 935, '北陸': 935, '東海': 935, '中国': 935, '四国': 935,
  '関東': 1056, '信越': 1056, '東北': 1320, '九州': 1056, '北海道': 1914, '沖縄': 1452,
};
/* エリア間の隣接関係（送料初期値の段階計算用。中国⇔九州は海を挟むため距離2として扱う） */
const AREA_EDGES = [
  ['北海道', '東北', 1], ['東北', '信越', 1], ['東北', '関東', 1],
  ['信越', '関東', 1], ['信越', '北陸', 1], ['信越', '東海', 1],
  ['関東', '北陸', 1], ['関東', '東海', 1],
  ['北陸', '東海', 1], ['北陸', '関西', 1], ['東海', '関西', 1],
  ['関西', '中国', 1], ['関西', '四国', 1],
  ['中国', '四国', 1], ['中国', '九州', 2], ['四国', '九州', 1],
  ['九州', '沖縄', 1],
];
function areaDistance(from, to) {
  if (from === to) return 0;
  const dist = { [from]: 0 };
  const queue = [from];
  while (queue.length) {
    const cur = queue.shift();
    for (const [a, b, w] of AREA_EDGES) {
      const nxt = a === cur ? b : (b === cur ? a : null);
      if (!nxt) continue;
      const nd = dist[cur] + w;
      if (dist[nxt] === undefined || nd < dist[nxt]) { dist[nxt] = nd; queue.push(nxt); }
    }
  }
  return dist[to] === undefined ? 99 : dist[to];
}
/* 発送元エリアに応じた送料初期値（目安）：同一エリアが最安、距離が離れるほど段階的に高くし、
   北海道・沖縄が関係する遠距離はさらに高くする。発送元が関西の場合は DEFAULT_SHIPPING_TABLE と一致する */
function shippingDefaultsForOrigin(originArea) {
  if (originArea === '関西') return { ...DEFAULT_SHIPPING_TABLE }; // ヤマト60サイズ関西発の公式運賃
  const table = {};
  for (const name of AREA_NAMES) {
    const d = areaDistance(originArea, name);
    let fee = d === 0 ? 940 : d === 1 ? 940 : d === 2 ? 1060 : 1320;
    if ((name === '北海道' || originArea === '北海道') && d >= 2) fee = Math.max(fee, 1920);
    if ((name === '沖縄' || originArea === '沖縄') && d >= 2) fee = Math.max(fee, 1460);
    table[name] = fee;
  }
  return table;
}

/* 宅急便コンパクト運賃プリセット（関西発・現金決済・税込）。
   出典：ヤマト運輸公式「宅急便等運賃一覧表」（現金運賃、2026-12-19確認）。
   公式区分を当サイト11エリアへ対応付けた：
   東北＝北東北運賃（南東北より高い安全側）、東海＝中部運賃。
   専用資材（税込70円）は運賃に含まれないため、梱包料金100円（専用BOX代込み想定）
   として別途請求する初期値にした。持込割引・契約料金は未反映で管理画面で編集可 */
const YAMATO_KANSAI_COMPACT_TABLE = {
  '関西': 650, '北陸': 650, '東海': 650, '中国': 650, '四国': 650,
  '関東': 710, '信越': 710, '東北': 820, '九州': 710, '北海道': 1040, '沖縄': 870,
};
const yamatoKansaiCompactTable = () => ({ ...YAMATO_KANSAI_COMPACT_TABLE });
const COMPACT_DELIVERY_METHOD_ID = 'dm-takkyubin-compact';
const isCompactDeliveryMethod = (d) => !!(d && (d.compact === true || d.id === COMPACT_DELIVERY_METHOD_ID));
/* 定形外郵便は店主指定で全国一律250円（2026-12-19「250円で」）。
   梱包料金は小型配送の初期値50円（方法に固有設定があれば移行でも保持）。
   補償・追跡は付かないため説明文に明記する */
const TEIGAI_DELIVERY_METHOD_ID = 'dm-teigai';
const TEIGAI_FLAT_FEE = 250;
const TEIGAI_DESCRIPTION = '補償なし・追跡なし';
const isTeigaiDeliveryMethod = (d) => !!(d && typeof d === 'object'
  && (d.id === TEIGAI_DELIVERY_METHOD_ID || String(d.name || '').trim().includes('定形外')));
function defaultTeigaiDeliveryMethod() {
  return { id: TEIGAI_DELIVERY_METHOD_ID, name: '定形外郵便', type: 'flat',
    table: null, sizeTable: null, flatFee: TEIGAI_FLAT_FEE, small: true,
    active: true, packingFee: 50, description: TEIGAI_DESCRIPTION };
}
function defaultCompactDeliveryMethod() {
  return { id: COMPACT_DELIVERY_METHOD_ID, name: '宅急便コンパクト', type: 'regional',
    table: yamatoKansaiCompactTable(), sizeTable: null, flatFee: 0, small: true,
    compact: true, active: true, packingFee: 100,
    description: '専用BOX・手渡し・補償3万円まで・時間帯指定可' };
}
/* 配送方法の説明文（補償・手渡し／ポスト投函などの特徴。注文画面に小さく表示する）。
   管理画面で方法ごとに編集でき、空欄にすると表示されない。
   初期値は方法名（とID）から判定する。既存DBには移行時に一度だけ、
   説明が空の方法へ初期値を入れる（管理編集・意図的な空欄は上書きしない） */
function defaultDeliveryDescription(d) {
  if (!d || typeof d !== 'object') return '';
  const name = String(d.name || '').trim();
  if (isCompactDeliveryMethod(d) || name.includes('宅急便コンパクト')) return '専用BOX・手渡し・補償3万円まで・時間帯指定可';
  if (name.includes('ネコポス')) return 'ポスト投函・補償なし';
  if (name.includes('レターパックプラス')) return '手渡し・補償なし';
  if (name.includes('レターパックライト')) return 'ポスト投函・補償なし';
  if (name.includes('ゆうパケット')) return 'ポスト投函・補償なし';
  if (name.includes('ゆうパック')) return '手渡し・補償30万円まで・時間帯指定可';
  if (name.includes('クリックポスト')) return 'ポスト投函・補償なし';
  if (name.includes('定形外')) return TEIGAI_DESCRIPTION;
  if (name.includes('店頭受取') || d.type === 'free') return '補償対象外';
  if (/宅急便|宅配便/.test(name)) return '手渡し・補償30万円まで・時間帯指定可';
  return '';
}
const normalizeDeliveryDescription = (v) => (typeof v === 'string' ? v.trim().slice(0, 200) : '');

/* 配送方法の初期プリセット（金額は目安の初期値。すべて管理画面で変更・追加・削除できる）。
   type: regional=エリア別送料表 / flat=全国一律 / free=無料。
   small: 小型配送として扱う方法（「小型配送不可」の商品がある注文では選べない）。
   packingFee: 梱包料金（1注文につき1回。初期値は小型配送50円・宅急便コンパクト100円
   （専用BOX代込み想定）・大型配送160円・店頭受取0円）。
   description: 補償・手渡し／ポスト投函などの説明文（注文画面に表示、管理画面で編集可）。
   compact: 宅急便コンパクト専用フラグ。小型配送ルール（小型商品のみ・個数しきい値・
   合算サイズアップ時は不可）を適用しつつ、宅配便として配送希望時間帯を受け付ける */
function defaultDeliveryMethods() {
  const regionalTable = () => ({ ...DEFAULT_SHIPPING_TABLE });
  return [
    { id: 'dm-takkyubin', name: '宅配便', type: 'regional', table: regionalTable(), sizeTable: yamatoKansaiSizeTable(), flatFee: 0, small: false, active: true, packingFee: 160, description: '手渡し・補償30万円まで・時間帯指定可' },
    { id: 'dm-yupack', name: 'ゆうパック', type: 'regional', table: { ...yuPackHyogoSizeTable()['60'] }, sizeTable: yuPackHyogoSizeTable(), flatFee: 0, small: false, active: true, packingFee: 160, description: '手渡し・補償30万円まで・時間帯指定可' },
    defaultCompactDeliveryMethod(),
    { id: 'dm-nekopos', name: 'ネコポス', type: 'flat', table: null, sizeTable: null, flatFee: 385, small: true, active: true, packingFee: 50, description: 'ポスト投函・補償なし' },
    { id: 'dm-clickpost', name: 'クリックポスト', type: 'flat', table: null, sizeTable: null, flatFee: 240, small: true, active: true, packingFee: 50, description: 'ポスト投函・補償なし' },
    { id: 'dm-letterpack-plus', name: 'レターパックプラス', type: 'flat', table: null, sizeTable: null, flatFee: 600, small: false, active: false, packingFee: 160, description: '手渡し・補償なし' },
    { id: 'dm-letterpack-light', name: 'レターパックライト', type: 'flat', table: null, sizeTable: null, flatFee: 430, small: true, active: false, packingFee: 50, description: 'ポスト投函・補償なし' },
    defaultTeigaiDeliveryMethod(),
    { id: 'dm-pickup', name: '店頭受取', type: 'free', table: null, sizeTable: null, flatFee: 0, small: false, active: false, packingFee: 0, description: '補償対象外' },
  ];
}
const DELIVERY_TYPES = ['regional', 'flat', 'free'];
/* ---- 梱包料金 ----
   配送方法ごとに packingFee（1注文につき1回）を持つ。初期値は小型配送50円・
   大型配送160円・無料（店頭受取等）0円で、管理画面で方法ごとに変更できる。
   商品ごとに packingFeeMode / packingFee（1点ごと）も設定できる：
     ''     = 配送方法の設定に従う（初期値）
     'add'  = 配送方法の梱包料金に、この商品1点ごとの金額を追加する
     'only' = この商品分は指定金額だけ（配送方法の梱包料金には含めない）
     'none' = この商品分は梱包料金なし（配送方法の梱包料金にも含めない）
   注文全体の計算：配送方法の梱包料金は、「従う／追加する」の商品が1つでも
   含まれるときだけ1注文1回かかる（「この金額だけ／なし」の商品だけの注文では
   かからない）。これに「追加する／この金額だけ」の商品ごとの金額×数量を足す。
   送料無料の条件は送料だけに適用し、梱包料金は条件を満たしても請求する。
   消費税は送料と同じ扱い（全体設定が税別のときだけ課税対象に含める） */
const PRODUCT_PACKING_MODES = ['', 'add', 'only', 'none'];
const productPackingModeOf = (v) => (PRODUCT_PACKING_MODES.includes(v) ? v : '');
function defaultPackingFeeForMethod(d) {
  if (!d || d.type === 'free') return 0;
  if (isCompactDeliveryMethod(d)) return 100; // 専用BOX代込み想定（小型梱包材料金）
  return d.small ? 50 : 160;
}
function isValidPackingFee(v) {
  return Number.isInteger(v) && v >= 0 && v <= 999999;
}
/* 梱包料金の正規化：有効な整数ならそのまま、無効・未設定なら fallback */
function packingFeeOf(v, fallback) {
  return isValidPackingFee(v) ? v : fallback;
}
/* 注文の梱包料金を計算する。items は [{product, qty}]（合算済み明細）。
   内訳（breakdown）も返し、注文へスナップショットとして保存する */
function packingForOrder(method, items) {
  const methodFee = method ? packingFeeOf(method.packingFee, defaultPackingFeeForMethod(method)) : 0;
  const lines = (items || []).map(({ product: p, qty }) => {
    const mode = productPackingModeOf(p && p.packingFeeMode);
    const fee = packingFeeOf(p && p.packingFee, 0);
    const amount = (mode === 'add' || mode === 'only') ? fee * Math.max(0, parseInt(qty, 10) || 0) : 0;
    return { productId: p ? p.id : null, name: p ? p.name : '', mode, fee, qty: parseInt(qty, 10) || 0, amount };
  });
  const methodFeeApplied = lines.some((l) => l.mode === '' || l.mode === 'add') ? methodFee : 0;
  const packingFee = methodFeeApplied + lines.reduce((sum, l) => sum + l.amount, 0);
  return { packingFee, breakdown: { methodFee, methodFeeApplied, items: lines } };
}

/* ---- 荷物サイズ（宅急便60/80/100等） ----
   商品ごとに parcelSize を持つ：'small'（小型・ネコポス等）／'60'／'80'／'100'／
   '120'／'140'／'160'（3辺合計cm・重量目安は 60=2kg, 80=5kg, 100=10kg,
   120=15kg, 140=20kg, 160=25kg）。'small' 以外は小型配送不可で、
   従来の noSmallDelivery フラグと常に同期する（旧データ・旧クライアント互換）。
   注文の荷物サイズは、60サイズ以上の商品を体積単位で合算して決める
   （60=1単位、80=2、100=4、120=8、140=16、160=32。settings.sizeUpEnabled、
   初期値は有効。小型商品は60サイズ以上と一緒なら5個で1単位、
   小型のみなら3個で1単位として数える）。
   配送方法は sizeTable（サイズ×エリアの送料表）を持てる。null の方法は
   従来どおりエリア別／全国一律の料金を全サイズに適用する（後方互換）。
   サイズ別表を使う方法で小型商品だけの注文は、合算が1単位未満（1〜2個）なら
   最小の60サイズとして計算する */
const parcelYen = (n) => Number(n) || 0; // yen() は後方で定義されるため初期化時用に別名で持つ
const PARCEL_SIZES = ['small', '60', '80', '100', '120', '140', '160'];
const PARCEL_SIZE_TIERS = ['60', '80', '100', '120', '140', '160'];
const parcelSizeOf = (v) => (PARCEL_SIZES.includes(v) ? v : null);
const parcelSizeRank = (v) => { const i = PARCEL_SIZES.indexOf(v); return i < 0 ? 0 : i; };
function productParcelSize(p) {
  return parcelSizeOf(p && p.parcelSize) || (p && p.noSmallDelivery ? '60' : 'small');
}
const parcelSizeLabel = (v) => (v === 'small' ? '小型' : v + 'サイズ');
/* カート（合算済み明細 [{product, qty}]）の荷物サイズ＝最大の商品サイズ */
function cartParcelSize(items) {
  let best = 'small';
  for (const { product: p } of items || []) {
    const sz = productParcelSize(p);
    if (parcelSizeRank(sz) > parcelSizeRank(best)) best = sz;
  }
  return best;
}
/* 合算によるサイズアップ（体積単位）。
   60サイズ以上の商品は体積単位を持つ：60=1、80=2、100=4、120=8、140=16、160=32
   （1サイズ上がるごとに体積が約2倍になる前提）。数量分を合計した単位から実効サイズを決める：
   1単位=60、2〜3=80、4〜7=100、8〜15=120、16〜31=140、32以上=160（上限）。
   例：60が2個で80、80が2個で100、60が4個で100、60+80（1+2=3単位）で80。
   小型商品は、60サイズ以上の商品と一緒の場合は5個で1単位として数える
   （60＋小型5個＝2単位で80、60＋小型15個＝4単位で100）。
   小型のみの注文は3個で1単位として数える（1〜2個＝小型のまま、
   3〜5個＝1単位で60サイズ扱い、6〜11個＝2〜3単位で80、12〜23個＝4〜7単位で100。
   3個以上は小型配送も選べない）。
   設定 sizeUpEnabled（初期値は有効）を
   切ると、従来どおりカート内の最大サイズだけで決まる（小型のみもサイズアップしない） */
const PARCEL_SIZE_UNITS = { '60': 1, '80': 2, '100': 4, '120': 8, '140': 16, '160': 32 };
function sizeUpEnabled() {
  return !(db && db.settings) || db.settings.sizeUpEnabled !== false;
}
/* カート（合算済み明細 [{product, qty}]）の合算サイズ計算。
   baseSize＝カート内の最大サイズ、units＝体積単位合計（小型分を含む）、
   effectiveSize＝送料計算に使うサイズ（60〜160。小型1〜2個のみ・無効時は60基準）。
   sizedUp は実効サイズが基準サイズより上がった場合に true
   （小型のみ3個以上で60サイズ扱いになる場合も含む）。
   smallOnly＝小型商品だけのカート */
function cartSizeUp(items) {
  const baseSize = cartParcelSize(items);
  const totalQty = (items || []).reduce((sum, it) => sum + (parseInt(it && it.qty, 10) || 0), 0);
  let units = 0;
  let smallQty = 0;
  for (const it of items || []) {
    const sz = productParcelSize(it && it.product);
    if (PARCEL_SIZE_UNITS[sz]) units += PARCEL_SIZE_UNITS[sz] * (parseInt(it.qty, 10) || 0);
    else smallQty += parseInt(it && it.qty, 10) || 0;
  }
  const smallOnly = units === 0 && smallQty > 0;
  // 小型は60サイズ以上の商品と一緒なら5個で1単位、小型のみなら3個で1単位として合算する
  // （小型のみの合算は設定が有効な場合だけ。無効時は従来どおりサイズアップしない）
  const smallUnits = units > 0 ? Math.floor(smallQty / 5)
    : (smallOnly && sizeUpEnabled() ? Math.floor(smallQty / 3) : 0);
  units += smallUnits;
  const baseIdx = baseSize === 'small' ? 0 : Math.max(0, PARCEL_SIZE_TIERS.indexOf(baseSize));
  let effIdx = baseIdx;
  if (sizeUpEnabled() && units > 0) {
    effIdx = Math.min(PARCEL_SIZE_TIERS.length - 1, Math.floor(Math.log2(units)));
  }
  // 小型のみ3個以上は60サイズ扱い（実効サイズは基準と同じ60でも小型配送は選べない）
  const sizedUp = effIdx > baseIdx || (smallOnly && sizeUpEnabled() && smallQty >= 3);
  return { baseSize, totalQty, units, smallQty, smallUnits, smallOnly, effectiveSize: PARCEL_SIZE_TIERS[effIdx], sizedUp };
}
/* サイズ別送料表の正規化：欠けたサイズ・エリアは fallbackTable（現在のエリア別送料）で補う。
   オブジェクトでなければ null（サイズ別表なし＝従来料金） */
function normalizeSizeTable(input, fallbackTable) {
  if (!input || typeof input !== 'object' || Array.isArray(input)) return null;
  const fb = (fallbackTable && typeof fallbackTable === 'object') ? fallbackTable : DEFAULT_SHIPPING_TABLE;
  const out = {};
  for (const size of PARCEL_SIZE_TIERS) {
    const row = (input[size] && typeof input[size] === 'object') ? input[size] : {};
    out[size] = {};
    for (const name of AREA_NAMES) {
      const v = row[name];
      out[size][name] = (v !== undefined && v !== null && v !== '' && Number.isFinite(Number(v)))
        ? Math.max(0, parcelYen(v)) : Math.max(0, parcelYen(fb[name]));
    }
  }
  return out;
}
/* サイズ別表の初期値：現在のエリア別送料を全サイズにコピーする（要確認の目安。
   実際の宅急便料金に合わせて管理画面で変更してもらう前提） */
function initialSizeTable(table) {
  const fb = (table && typeof table === 'object') ? table : DEFAULT_SHIPPING_TABLE;
  const out = {};
  for (const size of PARCEL_SIZE_TIERS) {
    out[size] = {};
    for (const name of AREA_NAMES) out[size][name] = Math.max(0, parcelYen(fb[name]));
  }
  return out;
}
/* ヤマト宅急便サイズ別運賃プリセット（関西発・現金決済・税込）。
   出典：ヤマト運輸公式「宅急便運賃一覧表（現金決済）」
   （2026-12-27確認。店主が現金払いのためキャッシュレス運賃ではなく現金運賃）。
   公式の届け先区分 北海道/北東北/南東北/関東/信越/北陸/
   中部/関西/中国/四国/九州/沖縄 を当サイト11エリアへ対応付けた：
   東北＝北東北（南東北より高い安全側）、東海＝中部。
   持込割引（100円）・同一県内運賃は未反映。発送元が関西以外・契約料金の
   場合は管理画面で表を編集すること */
const YAMATO_KANSAI_SIZE_TABLE = {
  '60':  { '関西': 940,  '北陸': 940,  '東海': 940,  '中国': 940,  '四国': 940,  '関東': 1060, '信越': 1060, '東北': 1320, '九州': 1060, '北海道': 1920, '沖縄': 1460 },
  '80':  { '関西': 1230, '北陸': 1230, '東海': 1230, '中国': 1230, '四国': 1230, '関東': 1350, '信越': 1350, '東北': 1610, '九州': 1350, '北海道': 2200, '沖縄': 2070 },
  '100': { '関西': 1530, '北陸': 1530, '東海': 1530, '中国': 1530, '四国': 1530, '関東': 1650, '信越': 1650, '東北': 1920, '九州': 1650, '北海道': 2510, '沖縄': 2710 },
  '120': { '関西': 2040, '北陸': 2040, '東海': 2040, '中国': 2040, '四国': 2040, '関東': 2170, '信越': 2170, '東北': 2460, '九州': 2170, '北海道': 3120, '沖縄': 3360 },
  '140': { '関西': 2630, '北陸': 2630, '東海': 2630, '中国': 2630, '四国': 2630, '関東': 2780, '信越': 2780, '東北': 3100, '九州': 2780, '北海道': 3810, '沖縄': 4030 },
  '160': { '関西': 3020, '北陸': 3020, '東海': 3020, '中国': 3020, '四国': 3020, '関東': 3160, '信越': 3160, '東北': 3480, '九州': 3160, '北海道': 4180, '沖縄': 4680 },
};
/* 旧プリセット（キャッシュレス運賃）。既存DBの未編集表を現金運賃へ移行する判定にだけ使う */
const OLD_YAMATO_CASHLESS_SIZE_TABLE = {
  '60':  { '関西': 935,  '北陸': 935,  '東海': 935,  '中国': 935,  '四国': 935,  '関東': 1056, '信越': 1056, '東北': 1320, '九州': 1056, '北海道': 1914, '沖縄': 1452 },
  '80':  { '関西': 1221, '北陸': 1221, '東海': 1221, '中国': 1221, '四国': 1221, '関東': 1342, '信越': 1342, '東北': 1606, '九州': 1342, '北海道': 2200, '沖縄': 2068 },
  '100': { '関西': 1529, '北陸': 1529, '東海': 1529, '中国': 1529, '四国': 1529, '関東': 1650, '信越': 1650, '東北': 1914, '九州': 1650, '北海道': 2508, '沖縄': 2706 },
  '120': { '関西': 2035, '北陸': 2035, '東海': 2035, '中国': 2035, '四国': 2035, '関東': 2167, '信越': 2167, '東北': 2453, '九州': 2167, '北海道': 3113, '沖縄': 3355 },
  '140': { '関西': 2629, '北陸': 2629, '東海': 2629, '中国': 2629, '四国': 2629, '関東': 2772, '信越': 2772, '東北': 3091, '九州': 2772, '北海道': 3806, '沖縄': 4026 },
  '160': { '関西': 3014, '北陸': 3014, '東海': 3014, '中国': 3014, '四国': 3014, '関東': 3157, '信越': 3157, '東北': 3476, '九州': 3157, '北海道': 4180, '沖縄': 4675 },
};
const isOldCashlessSizeTable = (t) => !!t && JSON.stringify(normalizeSizeTable(t, OLD_CASHLESS_SHIPPING_TABLE)) === JSON.stringify(OLD_YAMATO_CASHLESS_SIZE_TABLE);
const isOldCashlessTable = (t) => !!t && typeof t === 'object' && AREA_NAMES.every((n) => Number(t[n]) === OLD_CASHLESS_SHIPPING_TABLE[n]);
const yamatoKansaiSizeTable = () => JSON.parse(JSON.stringify(YAMATO_KANSAI_SIZE_TABLE));
const isTakkyubinMethod = (d) => !!(d && d.type === 'regional' && !d.small && !isCompactDeliveryMethod(d) && /宅配便|宅急便/.test(String(d.name || '')));
/* ゆうパックサイズ別運賃プリセット（兵庫発・基本運賃・税込）。
   出典：日本郵便「ゆうパック基本運賃表（兵庫）」
   https://www.post.japanpost.jp/service/domestic/charge/list/yu-pack/28.html
   （2026-12-17確認）。公式の届け先区分を当サイト11エリアへ対応付けた：
   北陸・東海・中国・四国＝970円グループ、関東・信越・九州＝1090円グループ、
   東北・北海道・沖縄は各区分そのまま。関西エリアは兵庫県を含むため、
   兵庫宛のみの安い運賃（60サイズ840円〜）ではなく「近畿（兵庫除く）」の
   970円グループを使う（安全側。兵庫宛の割安分は未反映）。
   発送元が兵庫以外・契約料金の場合は管理画面で表を編集すること */
const YUPACK_HYOGO_SIZE_TABLE = {
  '60':  { '関西': 970,  '北陸': 970,  '東海': 970,  '中国': 970,  '四国': 970,  '関東': 1090, '信越': 1090, '東北': 1270, '九州': 1090, '北海道': 1910, '沖縄': 1600 },
  '80':  { '関西': 1320, '北陸': 1320, '東海': 1320, '中国': 1320, '四国': 1320, '関東': 1440, '信越': 1440, '東北': 1580, '九州': 1440, '北海道': 2240, '沖縄': 1990 },
  '100': { '関西': 1650, '北陸': 1650, '東海': 1650, '中国': 1650, '四国': 1650, '関東': 1780, '信越': 1780, '東北': 1960, '九州': 1780, '北海道': 2590, '沖縄': 2480 },
  '120': { '関西': 2010, '北陸': 2010, '東海': 2010, '中国': 2010, '四国': 2010, '関東': 2130, '信越': 2130, '東北': 2290, '九州': 2130, '北海道': 2920, '沖縄': 2860 },
  '140': { '関西': 2600, '北陸': 2600, '東海': 2600, '中国': 2600, '四国': 2600, '関東': 2760, '信越': 2760, '東北': 2930, '九州': 2760, '北海道': 3610, '沖縄': 3430 },
  '160': { '関西': 3000, '北陸': 3000, '東海': 3000, '中国': 3000, '四国': 3000, '関東': 3130, '信越': 3130, '東北': 3300, '九州': 3130, '北海道': 4000, '沖縄': 3820 },
};
const yuPackHyogoSizeTable = () => JSON.parse(JSON.stringify(YUPACK_HYOGO_SIZE_TABLE));
const isYuPackMethod = (d) => !!(d && d.type === 'regional' && !d.small && /ゆうパック/.test(String(d.name || '')));
/* サイズ別表が「現在のエリア別送料を全サイズにコピーした未編集の初期値」かどうか。
   未編集の場合だけ、移行時に公式運賃プリセット（宅配便＝ヤマト／ゆうパック＝日本郵便）へ自動で置き換える */
function isUntouchedCopiedSizeTable(d) {
  if (!d || !d.sizeTable || typeof d.sizeTable !== 'object') return false;
  const copied = initialSizeTable(d.table);
  const norm = normalizeSizeTable(d.sizeTable, d.table);
  return JSON.stringify(norm) === JSON.stringify(copied);
}
const methodSizeTable = (d) => (d && d.type === 'regional' ? normalizeSizeTable(d.sizeTable, d.table) : null);
/* サイズ別表を使う方法での実効サイズ（小型のみの注文は60サイズ扱い） */
const effectiveParcelSize = (method, parcelSize) =>
  (methodSizeTable(method) ? (parcelSize === 'small' || !parcelSize ? '60' : parcelSize) : (parcelSize || 'small'));

/* ---- 商品ごとの発送可能配送方法の制限 ----
   商品ごとに allowedDeliveryMethodIds を持てる：null／空＝全ての配送方法で発送可
   （初期値・旧商品）。IDの配列がある場合は、その配送方法でのみ発送できる
   （例：ネコポスのみ、宅急便のみ）。注文ではカート内全商品に共通して許可された
   配送方法だけが選べる（共通部分＝積集合）。荷物サイズ・小型配送のルールは
   許可された方法の中でも従来どおり適用される。配送方法を削除すると、そのIDは
   商品の制限からも取り除かれる（制限が空になれば全て可に戻る）。
   店頭レジ（POS）は発送を伴わないため制限の対象外 */
function normalizeAllowedDeliveryMethodIds(v) {
  if (!Array.isArray(v) || !v.length) return null;
  const valid = new Set(((db && db.settings && db.settings.deliveryMethods) || []).map((d) => d && d.id).filter(Boolean));
  const ids = [...new Set(v.filter((id) => typeof id === 'string' && valid.has(id)))];
  if (!ids.length) return null;
  // 現在の全配送方法が許可されている場合は制限なし（null）に正規化する
  if (valid.size && ids.length >= valid.size) return null;
  return ids;
}
function productAllowedMethodIds(p) {
  return normalizeAllowedDeliveryMethodIds(p && p.allowedDeliveryMethodIds);
}
/* この配送方法で発送できない商品があれば理由を返し、可能なら null。
   items は合算済み明細 [{product, qty}] */
function deliveryMethodRestrictionError(items, method) {
  if (!method) return null;
  for (const { product: p } of items || []) {
    const allowed = productAllowedMethodIds(p);
    if (allowed && !allowed.includes(method.id)) {
      return `「${p.name}」はこの配送方法では発送できません`;
    }
  }
  return null;
}

/* エーワン72295ラベル調整（上下・左右ずらしmm／印刷開始位置1〜95）。
   店舗管理専用設定。公開API・お客様画面には出さない */
function normalizeLabel72295(v) {
  const o = (v && typeof v === 'object') ? v : {};
  const off = (x) => { const n = Number(x); return Number.isFinite(n) ? Math.max(-10, Math.min(10, Math.round(n * 10) / 10)) : 0; };
  const st = parseInt(o.start, 10);
  return { offsetX: off(o.offsetX), offsetY: off(o.offsetY), start: Number.isInteger(st) ? Math.min(95, Math.max(1, st)) : 1 };
}
/* お礼メッセージ：領収書（A4／CloudPRNT）・注文完了画面・注文詳細・店頭レシートの
   下部に表示する店舗設定文。空文字ならどこにも表示しない。改行は保持する */
const DEFAULT_THANK_YOU_MESSAGE = 'ご購入ありがとうございました。またのご利用をお待ちしております。';
const THANK_YOU_MESSAGE_MAX = 500;
function normalizeThankYouMessage(v) {
  if (typeof v !== 'string') return DEFAULT_THANK_YOU_MESSAGE;
  return v.replace(/\r\n?/g, '\n').trim().slice(0, THANK_YOU_MESSAGE_MAX);
}
function thankYouMessage() {
  return normalizeThankYouMessage(db && db.settings ? db.settings.thankYouMessage : undefined);
}
/* 梱包についてのお知らせ：段ボールなどの梱包材を再利用する場合がある旨の店舗設定文。
   注文画面（注文ボタン前）・注文詳細・利用規約（第6条 配送）・商品詳細に表示する。
   空文字ならどこにも表示しない。改行は保持する */
const DEFAULT_PACKING_NOTICE = '梱包には、段ボールなどの梱包材を再利用する場合があります。あらかじめご了承ください。';
const PACKING_NOTICE_MAX = 500;
function normalizePackingNotice(v) {
  if (typeof v !== 'string') return DEFAULT_PACKING_NOTICE;
  return v.replace(/\r\n?/g, '\n').trim().slice(0, PACKING_NOTICE_MAX);
}
function packingNotice() {
  return normalizePackingNotice(db && db.settings ? db.settings.packingNotice : undefined);
}
/* §193 年末年始の配送案内：文面と終了日を管理画面で設定でき、終了日を
   過ぎたらお客様側には表示しない。初期文面は日本郵便の公式案内
   （2026-12-15発表）に基づく普通扱い郵便物の配達休止日 */
const DEFAULT_DELIVERY_NOTICE = '年末年始の配送について：定形外郵便など普通扱いの郵便物は、12月26日・27日・1月2日は配達が休止します。年末年始は到着が遅れる場合があります。ゆうパック等の荷物は毎日配達されます。';
const DEFAULT_DELIVERY_NOTICE_UNTIL = '2027-01-03';
function normalizeDeliveryNotice(v) {
  if (typeof v !== 'string') return DEFAULT_DELIVERY_NOTICE;
  return v.replace(/\r\n?/g, '\n').trim().slice(0, PACKING_NOTICE_MAX);
}
function normalizeDeliveryNoticeUntil(v) {
  return (typeof v === 'string' && /^\d{4}-\d{2}-\d{2}$/.test(v)) ? v : DEFAULT_DELIVERY_NOTICE_UNTIL;
}
function deliveryNoticeSettings() {
  const st = (db && db.settings) || {};
  return { text: normalizeDeliveryNotice(st.deliveryNotice), until: normalizeDeliveryNoticeUntil(st.deliveryNoticeUntil) };
}
function deliveryNoticePublic() {
  const n = deliveryNoticeSettings();
  if (!n.text) return '';
  const todayJst = new Date(Date.now() + 9 * 3600 * 1000).toISOString().slice(0, 10);
  return todayJst <= n.until ? n.text : '';
}
/* 領収書の店用控え：領収書（A4印刷・CloudPRNT）を1回でお客様用＋店用控えの2枚出す設定。
   初期値は有効（2枚）。店頭レジレシートは別設定で、初期値は無効（会計を止めないため1枚） */
function receiptStoreCopyEnabled() {
  return !(db && db.settings) || db.settings.receiptStoreCopyEnabled !== false;
}
function registerReceiptStoreCopyEnabled() {
  return !!(db && db.settings && db.settings.registerReceiptStoreCopyEnabled === true);
}
/* §211 店頭レシート上部の表示：通常（初期）はロゴだけ。設定で「ロゴ＋店名」
   「何も出さない（ロゴも店名も消える）」も選べる。ロゴ未設定の店では
   「ロゴだけ」「ロゴ＋店名」のとき店名を出す（「何も出さない」は何も出さない） */
function registerReceiptDisplay() {
  const v = db && db.settings && db.settings.registerReceiptDisplay;
  return ['logo', 'logoName', 'none'].includes(v) ? v : 'logo';
}
/* §218 店頭レジの担当は店員バーコード必須（初期値）。設定で切れる。
   必須の間は、店員バーコード（オーナー含む）を読み取って担当が決まっていないと
   現金・カード端末とも会計できない（サーバーでも拒否）。切った場合は§217どおり
   未読取ならログイン中の人が担当として記録される */
function registerHandlerBarcodeRequired() {
  return !(db && db.settings) || db.settings.registerHandlerBarcodeRequired !== false;
}
/* §218 担当表示は苗字だけ（役職ではない）。名前は苗字・名前を分けて持ち、
   記録にはフルネームを残す。オーナーは苗字・名前を設定でき、未設定なら「オーナー」 */
function splitPersonName(raw) {
  const parts = String(raw || '').trim().split(/[\s　]+/).filter(Boolean);
  if (!parts.length) return { surname: '', givenName: '' };
  return { surname: parts[0], givenName: parts.slice(1).join('') };
}
function personFullName(surname, givenName, fallback) {
  const full = String(surname || '').trim() + String(givenName || '').trim();
  return full || fallback || '';
}
function ownerSurname() {
  const s = db && db.settings ? db.settings : {};
  if (typeof s.ownerSurname === 'string' && s.ownerSurname.trim()) return s.ownerSurname.trim();
  return splitPersonName(s.ownerDisplayName).surname;
}
function ownerGivenName() {
  const s = db && db.settings ? db.settings : {};
  if (typeof s.ownerGivenName === 'string' && s.ownerGivenName.trim()) return s.ownerGivenName.trim();
  if (typeof s.ownerSurname === 'string' && s.ownerSurname.trim()) return '';
  return splitPersonName(s.ownerDisplayName).givenName;
}
function ownerDisplayName() { return personFullName(ownerSurname(), ownerGivenName(), 'オーナー'); }
function ownerActor() {
  return { role: 'owner', id: 'owner', name: ownerDisplayName(),
    surname: ownerSurname() || 'オーナー', givenName: ownerGivenName() };
}
function staffSurnameOf(st) {
  if (!st) return '';
  if (typeof st.surname === 'string' && st.surname.trim()) return st.surname.trim();
  return splitPersonName(st.name).surname;
}
function staffGivenNameOf(st) {
  if (!st) return '';
  if (typeof st.givenName === 'string' && st.givenName.trim()) return st.givenName.trim();
  if (typeof st.surname === 'string' && st.surname.trim()) return '';
  return splitPersonName(st.name).givenName;
}
function staffActorOf(st) {
  return { role: 'staff', id: st.id, name: st.name,
    surname: staffSurnameOf(st) || st.name, givenName: staffGivenNameOf(st),
    permissions: staffPermissionsOf(st) };
}
function handlerSurname(handler) {
  if (!handler) return '';
  if (handler.surname) return handler.surname;
  return splitPersonName(handler.name).surname || handler.name || '';
}
function defaultDB() {
  return {
    settings: {
      shopName: 'カードショップ', shopIcon: '', shopIconSquare: '', shopIconSquareAdmin: '', headerDisplay: 'logo', /* ヘッダー表示 logo/logoName/name、初期値ロゴのみ */ taxMode: 'incl', address: '', hours: '',
      phone: '',           // 電話番号（領収書の発行者情報に使う。任意）
      invoiceNumber: '',   // インボイス登録番号（適格請求書発行事業者・任意。§182 設定時のみレシート・領収書に表示）
      legal: '',           // 特定商取引法に基づく表示に使う情報（販売業者名・責任者・連絡先など）
      shipFrom: '兵庫県',   // 発送元住所（初期値は発送元都道府県のみ）
      originPrefecture: '兵庫県', // 発送元都道府県（送料初期値の計算と表示に使う）
      deliveryMethods: defaultDeliveryMethods(), // 配送方法（地域別／全国一律／無料、管理画面で編集可能）
      compactDeliveryMethodMigrated: false, // 宅急便コンパクト追加の移行済みフラグ（旧データ補完用。新規作成時はtrueで保存。削除後は復活させない）
      deliveryDescriptionMigrated: false, // 配送方法の説明文（補償等）初期値の移行済みフラグ（空の方法へ一度だけ初期値を入れる。管理編集・意図的な空欄は上書きしない）
      teigai250Migrated: false, // 定形外郵便250円移行の旧フラグ（V2移行時にtrueへ揃える）
      teigai250MigratedV2: false,
      yamatoCashRatesMigrated: false, // 宅急便を現金運賃へ移行済みフラグ（未編集のキャッシュレス表だけ現金表へ置換。新規作成時はtrueで保存）
      clickpost240Migrated: false, // クリックポスト240円（2026-10-01改定）移行済みフラグ（旧185円のままの場合だけ置換。新規作成時はtrueで保存） // 定形外郵便を全国一律250円・有効にする移行済みフラグV2。本番で旧フラグだけ立って方法が無い状態（移行直後の削除等）でも一度だけ再適用するため新設。新規作成時はtrueで保存。V2移行後の管理編集・削除は上書き／復活させない
      freeShippingThreshold: 0, // 送料無料になる購入金額（0=送料無料設定なし・全配送方法共通）
      smallDeliveryTotalQtyThreshold: 0, // 注文の合計点数がこの数以上で小型配送不可（0=しきい値なし）
      sizeUpEnabled: true, // 合算サイズアップ（60=1単位・80=2・100=4…の体積合算。初期値は有効）
      unpaidOrderExpiryHours: 48, // 未払い注文の支払い期限（時間）。過ぎたら強制キャンセル（在庫は未払いの間確保しない）
      stripeFeeRatePercent: 3.6, // 純売上集計でStripe実手数料が取れないときの概算手数料率（%）
      stockRuleV2Migrated: false, // 未払い注文が在庫を抑えていた旧方式からの移行済みフラグ（移行時に一度だけ在庫を戻す）
      autoCancelThreadsCompletedMigrated: false, // 既存の強制キャンセル注文に紐づくメッセージを完了にした移行済みフラグ（移行時に一度だけ）
      thankYouMessage: DEFAULT_THANK_YOU_MESSAGE, // お礼メッセージ（領収書・注文完了・注文詳細・店頭レシートの下部。空=表示しない）
      packingNotice: DEFAULT_PACKING_NOTICE, // 梱包についてのお知らせ（注文画面・注文詳細・利用規約・商品詳細。空=表示しない）
      deliveryNotice: DEFAULT_DELIVERY_NOTICE, // §193 年末年始の配送案内（商品ページ・購入手続き。空=表示しない）
      deliveryNoticeUntil: DEFAULT_DELIVERY_NOTICE_UNTIL, // §193 配送案内の表示終了日（過ぎたら自動で消える）
      receiptStoreCopyEnabled: true, // 領収書は店用控えも印刷する（A4／CloudPRNTで1回に2枚。初期値は有効）
      registerReceiptStoreCopyEnabled: false, // 店頭レジレシートも店用控えを印刷する（初期値は無効＝1枚）
      registerReceiptDisplay: 'logo', // §211 店頭レシート上部の表示 logo=ロゴだけ（初期値）/logoName=ロゴ＋店名/none=何も出さない
      registerHandlerBarcodeRequired: true, // §218 店頭レジ会計は店員バーコードで担当を決めないと会計できない（初期値は必須。設定で切れる）
      ownerDisplayName: '', // §218 旧・オーナーの表示名（苗字・名前が無い旧データ用）
      ownerSurname: '', ownerGivenName: '', // §218 オーナーの苗字・名前（上部・レシートは苗字だけ、記録はフルネーム。空なら「オーナー」）
      stripeSecretKey: '',  // 管理画面で保存した Stripe シークレットキー（サーバー側のみ保持）
      stripePaymentsEnabled: true, // 管理画面で切り替える Stripe決済の有効／無効
      stripeTerminalEnabled: false, // Stripe Terminal（店頭カード決済・S700等）の有効／無効
      stripeTerminalReaderId: '',  // 登録済みリーダーのID（tmr_…。サーバー側のみ保持）
      stripeTerminalLocationId: '', // リーダーの所在地ID（tml_…）
      paymentProvider: 'stripe', // §186 決済方法の選択（'stripe' | 'square'。オンライン・店頭レジ共通）
      squareAccessToken: '',     // Square アクセストークン（サーバー側のみ保持）
      squareLocationId: '',      // Square 店舗（ロケーション）ID
      squareEnvironment: 'production', // 'production'（本番）| 'sandbox'（テスト）
      squarePaymentsEnabled: true, // Square決済の有効／無効
      squareTerminalEnabled: false, // Square Terminal（店頭カード決済）の有効／無効
      squareTerminalDeviceId: '',   // ペアリング済み Square Terminal のデバイスID
      adminPassHash: null, orderSeq: 0, memberSeq: 0, // 会員番号の連番カウンタ（退会しても戻さない）
      productBarcodeSeq: 0, // 商品バーコードの連番カウンタ（商品を削除しても戻さない）
      couponBarcodeSeq: 0, // クーポンバーコード（K…）の連番カウンタ（削除しても戻さない・§163）
      shelfBarcodeSeq: 0, caseBarcodeSeq: 0, // §198 棚（SHELF-…）・ケース（CASE-…）バーコードの連番（削除しても戻さない）
      /* ポイント：店頭（会員証バーコード）でもオンライン注文でも付与・使用できる。
         付与モデルは「対象額 pointEarnAmount 円ごとに pointEarnPoints ポイント」（端数切り捨て）。
         初期値は有効・300円=1ポイント。オンライン付与・オンライン利用はそれぞれ初期値有効。
         オンライン利用は1ポイント=1円で、最低利用ポイントと商品小計に対する上限%を設定できる。
         有効期限は無し */
      pointsEnabled: true, pointEarnAmount: 300, pointEarnPoints: 1,
      pointEarnRate300Migrated: false, // 付与レート初期値を100円→300円へ変えた移行済みフラグ（旧データ補完用。新規作成時はtrueで保存）
      onlinePointsEarnEnabled: true, onlinePointsRedeemEnabled: true,
      pointRedeemMin: 1, pointRedeemMaxPercent: 100,
      /* Star CloudPRNT（mC-Print3＝レシート／mC-Label3＝ラベル）：プリンターが
         /cloudprnt/:role/:token をポーリングして印刷ジョブを取りに来る方式。
         token はURLに含まれる秘密で、公開API・お客様画面には決して出さない。
         初期値は両方とも無効・トークン未発行（有効化したときに発行する） */
      cloudPrnt: {
        drawerKickOnCashSale: true, // 現金店頭販売でレジ（ドロア）を開く（初期値ON・§131）
        receipt: { enabled: false, token: '', lastPollAt: null, mac: '', model: '', statusCode: '' },
        label: { enabled: false, token: '', lastPollAt: null, mac: '', model: '', statusCode: '' },
      },
      cashRegister: { denominationPromptOnCashSale: false }, // 現金店頭販売後に金種入力画面を出すか（初期値OFF・§131）
      printJobSeq: 0, // 印刷ジョブの連番カウンタ
      link: { peerUrl: '', secret: '', inventoryEnabled: false, memberEnabled: false, markupPercent: 130, buybackPointsEnabled: false, buybackPointEarnAmount: 100, buybackPointEarnPoints: 1, lastSyncAt: null, lastError: '', peerName: '' }, // 買取サイト連携（初期値は無効・未設定）
       label72295: { offsetX: 0, offsetY: 0, start: 1}, inquirySeq: 0, additionalChargeSeq: 0,
 email: null, // メール通知（Resend）設定。normalizeEmailSettings で補完する（APIキーはサーバー側のみ）
 emailVerifyOnRegister: true, // 会員登録時のメール認証（初期値ON。Resend未設定・無効の間は自動バイパス）
 rankingEnabled: true, // ランキングページの表示（初期値ON。OFFでメニュー・ページ・APIを隠す）
      deliveryTimeSlotEnabled: true, // 配送希望時間帯の受付（初期値ON。宅配便等の地域別配送のみ。希望日は受け付けない） // 追加請求番号（AC-000001…）の連番 // お問い合わせ受付番号（TO-000001…）の連番 // エーワン72295ラベル調整（ずらしmm・開始位置）
    },
    rankTiers: defaultRankTiers(), // 会員ランク設定（管理画面で変更可。譲渡用リセットで初期値に戻る）
    products: [], orders: [], members: [], sessions: [], auctions: [], lotteries: [], notices: [], pointLedger: [], printJobs: [], cashEntries: [], // レジ現金の記録（店頭現金販売・補充・引き出しの金種。店舗管理のみ・§131）
    purchaseReceipts: [], inquiries: [], additionalCharges: [], // 追加請求（注文への追加分請求。公開APIには出さない） // お問い合わせ・店舗からのメッセージ（サイト内完結・メール送信なし。公開APIには出さない） // レシート保管（仕入／備品。店舗管理のみ。公開API・お客様画面には出さない）
    inventoryRecords: [], // §195 棚卸し記録（年ごとの期首・期末在庫額・仕入合計・内訳。オーナーのみ・公開APIに出さない）
    tradeSales: [], // §196 取引先販売記録（横流し先の店名・許可番号・品目・数量・金額。オーナーのみ・公開APIに出さない）
    tradeShops: [], // §196改良 取引先の店の登録（店名・許可番号・備考。オーナーのみ・公開APIに出さない）
    shelves: [], // §198 保管場所の登録（棚・ケースとそのバーコード＋専用区分category・メモnote。管理のみ・公開APIに出さない）
    payroll: { rates: {}, shifts: [], paidMonths: {}, roles: [], staffRoles: {}, holidays: { added: [], removed: [] }, nightPremium: { enabled: false, percent: 25 }, payday: { closingDay: 0, payDay: 25, payMonthOffset: 1 }, bankAccounts: {}, bonuses: [] }, // スタッフ給料管理＋打刻（役職×平日/土日/祝日時給・深夜割増。オーナーのみ。公開API・overviewに出さない）
    shiftSchedule: [], // シフト予定（ログイン済み全員が閲覧可・給料額は含めない。公開APIに出さない）
    coupons: [], couponUsages: [], // クーポン（バーコードK…）と使用履歴（§163。公開APIには出さない）
    lotteryCampaigns: [], lotteryDraws: [], lotteryTickets: [], // 店頭抽選キャンペーン・応募履歴・ランダム発行番号（§164・§165）
    labelHistory: [], // ラベル印刷記録の変更履歴（「一つ戻る」用・直近20件。店舗管理のみ）
 emailLog: [], // メール通知の送信ログ（直近20件。店舗管理のみ）
 pendingRegistrations: [], // 会員登録の仮登録（認証コード待ち。パスワードはハッシュのみ・30分で失効）
    markdownHistory: [], // 一括値下げ・セール解除の変更前スナップショット（直近の取り消し用・直近20件。店舗管理のみ）
    linkOutbox: [], linkInboxIds: [], linkSentIds: [], linkActivity: [], linkStockMirror: [], linkSsoTokens: [],
  };
}
let db;
function loadDB() {
  // DBファイルが壊れていても初期化で上書きしない。まずバックアップ（db.json.bak）からの
  // 復旧を試み、それも駄目なら壊れたファイルを退避してから初期状態で起動する。
  // 以前は読み込み失敗時に defaultDB をそのまま保存していたため、ファイル破損が
  // 全データ（会員・セッション・商品・管理パスワード）の消失につながっていた。
  let loaded = null;
  try { loaded = JSON.parse(fs.readFileSync(DB_FILE, 'utf8')); }
  catch (e) {
    console.error('DB読み込みに失敗しました。バックアップからの復旧を試みます:', e.message);
    try { loaded = JSON.parse(fs.readFileSync(DB_FILE + '.bak', 'utf8')); console.error('バックアップからDBを復旧しました'); }
    catch { loaded = null; }
    if (!loaded) {
      try { if (fs.existsSync(DB_FILE)) fs.renameSync(DB_FILE, DB_FILE + '.corrupt-' + Date.now()); } catch {}
    }
  }
  if (!loaded) { db = defaultDB(); db.settings.pointEarnRate300Migrated = true; db.settings.compactDeliveryMethodMigrated = true; db.settings.deliveryDescriptionMigrated = true; db.settings.teigai250Migrated = true; db.settings.teigai250MigratedV2 = true; db.settings.yamatoCashRatesMigrated = true; db.settings.clickpost240Migrated = true; saveDB(); return; } // 新規は初期値300円・宅急便コンパクト／定形外郵便250円・宅急便現金運賃・クリックポスト240円入りプリセットのため移行不要
  db = loaded;
  try {
    db.settings = Object.assign(defaultDB().settings, db.settings);
    // 店舗アイコンは後から追加した項目。旧データには無いので空文字（未設定＝店名のみ表示）で補完する
    if (typeof db.settings.shopIcon !== 'string' || (db.settings.shopIcon && !/^\/uploads\/[A-Za-z0-9._-]+$/.test(db.settings.shopIcon))) db.settings.shopIcon = '';
    if (typeof db.settings.shopIconSquare !== 'string' || (db.settings.shopIconSquare && !/^\/uploads\/[A-Za-z0-9._-]+$/.test(db.settings.shopIconSquare))) db.settings.shopIconSquare = '';
    if (typeof db.settings.shopIconSquareAdmin !== 'string' || (db.settings.shopIconSquareAdmin && !/^\/uploads\/[A-Za-z0-9._-]+$/.test(db.settings.shopIconSquareAdmin))) db.settings.shopIconSquareAdmin = '';
    // 価格表示（消費税込み／別）は後から追加した項目。旧データ・不正値はデフォルトの税込みにする
    if (!['incl', 'excl'].includes(db.settings.taxMode)) db.settings.taxMode = 'incl';
    db.settings.label72295 = normalizeLabel72295(db.settings.label72295);
    if (!Array.isArray(db.products)) db.products = [];
    if (!Array.isArray(db.orders)) db.orders = [];
    if (!Array.isArray(db.members)) db.members = [];
    if (!Array.isArray(db.sessions)) db.sessions = [];
    if (!Array.isArray(db.auctions)) db.auctions = [];
    if (!Array.isArray(db.lotteries)) db.lotteries = [];
    if (!Array.isArray(db.notices)) db.notices = [];
    // お問い合わせ・メッセージは後から追加した項目。旧データは空で補完し、
    // 不正なスレッド・メッセージは正規化する。受付番号の連番は既存の最大値より
    // 小さくならないように合わせ、番号が重複しないようにする
    if (!Array.isArray(db.inquiries)) db.inquiries = [];
    if (!Number.isInteger(db.settings.inquirySeq) || db.settings.inquirySeq < 0) db.settings.inquirySeq = 0;
    db.inquiries = db.inquiries.filter((t) => t && typeof t === 'object' && typeof t.id === 'string').map((t) => {
      const createdAt = typeof t.createdAt === 'string' ? t.createdAt : new Date(0).toISOString();
      const messages = (Array.isArray(t.messages) ? t.messages : [])
        .filter((mm) => mm && typeof mm === 'object' && typeof mm.body === 'string')
        .map((mm) => ({ from: mm.from === 'admin' ? 'admin' : 'customer', body: mm.body, at: typeof mm.at === 'string' ? mm.at : createdAt }));
      const number = (typeof t.number === 'string' && /^TO-\d{6,}$/.test(t.number)) ? t.number : null;
      // 統合で消えたスレッドの受付番号（照会の別名として残す）。連番もここまで進める
      const mergedNumbers = [...new Set((Array.isArray(t.mergedNumbers) ? t.mergedNumbers : [])
        .filter((n) => typeof n === 'string' && /^TO-\d{6,}$/.test(n) && n !== number))];
      for (const n of [number, ...mergedNumbers]) {
        if (!n) continue;
        const seq = parseInt(n.slice(3), 10);
        if (Number.isInteger(seq) && seq > db.settings.inquirySeq) db.settings.inquirySeq = seq;
      }
      return {
        id: t.id, number,
        kind: t.kind === 'shop' ? 'shop' : 'inquiry',
        memberId: typeof t.memberId === 'string' && t.memberId ? t.memberId : null,
        orderId: typeof t.orderId === 'string' && t.orderId ? t.orderId : null,
        orderNumber: typeof t.orderNumber === 'string' ? t.orderNumber : '',
        name: typeof t.name === 'string' ? t.name : '',
        email: typeof t.email === 'string' ? t.email : '',
        phone: typeof t.phone === 'string' ? t.phone : '',
        subject: typeof t.subject === 'string' ? t.subject : '',
        status: INQUIRY_STATUSES.includes(t.status) ? t.status : '未対応',
        messages,
        adminUnread: typeof t.adminUnread === 'boolean' ? t.adminUnread : t.status === '未対応',
        customerUnread: typeof t.customerUnread === 'boolean' ? t.customerUnread : false,
        withdrawn: t.withdrawn === true,
        mergedNumbers,
        createdAt,
        updatedAt: typeof t.updatedAt === 'string' ? t.updatedAt : createdAt,
      };
    });
    // 追加請求は後から追加した項目。旧データは空で補完し、不正な記録は正規化する。
    // 番号の連番は既存の最大値より小さくならないように合わせる
    if (!Array.isArray(db.additionalCharges)) db.additionalCharges = [];
    if (!Number.isInteger(db.settings.additionalChargeSeq) || db.settings.additionalChargeSeq < 0) db.settings.additionalChargeSeq = 0;
    db.additionalCharges = db.additionalCharges.filter((c) => c && typeof c === 'object' && typeof c.id === 'string' && typeof c.orderId === 'string').map((c) => {
      const number = (typeof c.number === 'string' && /^AC-\d{6,}$/.test(c.number)) ? c.number : '';
      if (number) {
        const seq = parseInt(number.slice(3), 10);
        if (Number.isInteger(seq) && seq > db.settings.additionalChargeSeq) db.settings.additionalChargeSeq = seq;
      }
      const status = ['unpaid', 'paid', 'cancelled'].includes(c.status) ? c.status : 'unpaid';
      return {
        id: c.id, number, orderId: c.orderId,
        orderNumber: typeof c.orderNumber === 'string' ? c.orderNumber : '',
        memberId: typeof c.memberId === 'string' && c.memberId ? c.memberId : null,
        amount: Number.isInteger(c.amount) && c.amount >= 0 ? c.amount : 0,
        reason: typeof c.reason === 'string' ? c.reason : '',
        status,
        createdAt: typeof c.createdAt === 'string' ? c.createdAt : new Date(0).toISOString(),
        paidAt: status === 'paid' && typeof c.paidAt === 'string' ? c.paidAt : null,
        cancelledAt: status === 'cancelled' && typeof c.cancelledAt === 'string' ? c.cancelledAt : null,
        payMethod: status === 'paid' && ['stripe', 'square', 'manual'].includes(c.payMethod) ? c.payMethod : null,
        payProvider: ['stripe', 'square'].includes(c.payProvider) ? c.payProvider : null,
        stripeSessionId: typeof c.stripeSessionId === 'string' && c.stripeSessionId ? c.stripeSessionId : null,
        stripePaymentIntentId: typeof c.stripePaymentIntentId === 'string' && c.stripePaymentIntentId ? c.stripePaymentIntentId : null,
        squarePaymentLinkId: typeof c.squarePaymentLinkId === 'string' && c.squarePaymentLinkId ? c.squarePaymentLinkId : null,
        squareOrderId: typeof c.squareOrderId === 'string' && c.squareOrderId ? c.squareOrderId : null,
        squarePaymentId: typeof c.squarePaymentId === 'string' && c.squarePaymentId ? c.squarePaymentId : null,
        squarePaymentLinkUrl: typeof c.squarePaymentLinkUrl === 'string' && c.squarePaymentLinkUrl ? c.squarePaymentLinkUrl : null,
        messageThreadId: typeof c.messageThreadId === 'string' && c.messageThreadId ? c.messageThreadId : null,
        // オンライン追加請求のポイント付与記録（旧請求は対象外として補完する）
        onlinePointsEligible: c.onlinePointsEligible === true,
        pointsGranted: Number.isInteger(c.pointsGranted) && c.pointsGranted >= 0 ? c.pointsGranted : 0,
        pointEntryId: typeof c.pointEntryId === 'string' && c.pointEntryId ? c.pointEntryId : null,
        pointsGrantRevokedAt: typeof c.pointsGrantRevokedAt === 'string' ? c.pointsGrantRevokedAt : null,
        pointsEarnSnapshot: (c.pointsEarnSnapshot && typeof c.pointsEarnSnapshot === 'object') ? c.pointsEarnSnapshot : null,
      };
    });
    if (!Array.isArray(db.pointLedger)) db.pointLedger = [];
    // レシート保管は後から追加した項目。旧データは空で補完し、不正な記録・
    // 存在しない商品への紐付け・パスを含む画像ファイル名は取り除く。
    // 区分（category）が無い旧レシートは仕入として移行し、備品・送料は商品に紐付けない
    if (!Array.isArray(db.purchaseReceipts)) db.purchaseReceipts = [];
    {
      const productIds = new Set(db.products.map((p) => p.id));
      const orderIds = new Set(db.orders.filter((o) => o.channel !== 'store').map((o) => o.id));
      db.purchaseReceipts = db.purchaseReceipts.filter((r) => r && typeof r === 'object' && typeof r.id === 'string').map((r) => ({
        id: r.id,
        category: ['supplies','shipping'].includes(r.category) ? r.category : 'purchase',
        expenseAccount: typeof r.expenseAccount === 'string' ? r.expenseAccount.slice(0, 20) : '', /* §206 経費科目（空欄は自動振り分け。科目名の検証は expenseAccountOf 側） */
        item: typeof r.item === 'string' ? r.item : '',
        number: typeof r.number === 'string' ? r.number : '',
        store: typeof r.store === 'string' ? r.store : '',
        date: typeof r.date === 'string' ? r.date : '',
        amount: Number.isInteger(r.amount) && r.amount >= 0 ? r.amount : 0,
        memo: typeof r.memo === 'string' ? r.memo : '',
        // 画像は複数枚（imageFiles配列）。旧形式の単一 imageFile は配列の先頭へ移行する
        imageFiles: [...new Set([
          ...(Array.isArray(r.imageFiles) ? r.imageFiles : []),
          ...(typeof r.imageFile === 'string' && r.imageFile ? [r.imageFile] : []),
        ].filter((f) => typeof f === 'string' && /^[A-Za-z0-9._-]+$/.test(f)))].slice(0, RECEIPT_IMAGE_MAX),
        productIds: ['supplies','shipping'].includes(r.category) ? [] : (Array.isArray(r.productIds) ? [...new Set(r.productIds.filter((id) => productIds.has(id)))] : []),
        // 送料レシートだけ注文に紐付けられる（存在しない注文・店頭販売への紐付けは取り除く）
        orderIds: r.category === 'shipping' && Array.isArray(r.orderIds) ? [...new Set(r.orderIds.filter((id) => orderIds.has(id)))] : [],
        recordPrintedAt: typeof r.recordPrintedAt === 'string' ? r.recordPrintedAt : null, // §178 仕入記録の印刷済み管理
        createdAt: typeof r.createdAt === 'string' ? r.createdAt : new Date(0).toISOString(),
        updatedAt: typeof r.updatedAt === 'string' ? r.updatedAt : (typeof r.createdAt === 'string' ? r.createdAt : new Date(0).toISOString()),
      }));
    }
    // CloudPRNT 設定・印刷ジョブは後から追加した項目。旧データは無効・空で補完する
    ensureCloudPrnt();
    ensureLink();
    // ポイント設定は後から追加した項目。旧データ・不正値は初期値（有効・300円=1ポイント）にする
    if (typeof db.settings.pointsEnabled !== 'boolean') db.settings.pointsEnabled = true;
    if (!Number.isInteger(db.settings.pointEarnAmount) || db.settings.pointEarnAmount < 1) db.settings.pointEarnAmount = 300;
    if (!Number.isInteger(db.settings.pointEarnPoints) || db.settings.pointEarnPoints < 1) db.settings.pointEarnPoints = 1;
    // オンライン注文のポイント付与・利用は後から追加した項目。旧データは初期値（どちらも有効・最低1pt・上限100%）にする。
    // 既存会員の残高・履歴（pointLedger）はそのまま保持する
    if (typeof db.settings.onlinePointsEarnEnabled !== 'boolean') db.settings.onlinePointsEarnEnabled = true;
    if (typeof db.settings.onlinePointsRedeemEnabled !== 'boolean') db.settings.onlinePointsRedeemEnabled = true;
    if (!Number.isInteger(db.settings.pointRedeemMin) || db.settings.pointRedeemMin < 1 || db.settings.pointRedeemMin > 1000000) db.settings.pointRedeemMin = 1;
    if (!Number.isInteger(db.settings.pointRedeemMaxPercent) || db.settings.pointRedeemMaxPercent < 1 || db.settings.pointRedeemMaxPercent > 100) db.settings.pointRedeemMaxPercent = 100;
    // 合計点数による小型配送不可のしきい値は後から追加した項目。旧データ・不正値は0（なし）にする
    if (!Number.isInteger(db.settings.smallDeliveryTotalQtyThreshold) || db.settings.smallDeliveryTotalQtyThreshold < 0) db.settings.smallDeliveryTotalQtyThreshold = 0;
    // 合算サイズアップは後から追加した項目。旧データ・不正値は初期値（有効）にする
    if (typeof db.settings.sizeUpEnabled !== 'boolean') db.settings.sizeUpEnabled = true;
    // 未払い注文の支払い期限は後から追加した項目。旧データ・不正値は初期値48時間にする
    if (!Number.isInteger(db.settings.unpaidOrderExpiryHours)
      || db.settings.unpaidOrderExpiryHours < 1 || db.settings.unpaidOrderExpiryHours > 720) {
      db.settings.unpaidOrderExpiryHours = 48;
    }
    // 純売上集計の概算手数料率は後から追加した項目。旧データ・不正値は初期値3.6%にする
    if (typeof db.settings.stripeFeeRatePercent !== 'number' || !Number.isFinite(db.settings.stripeFeeRatePercent)
      || db.settings.stripeFeeRatePercent < 0 || db.settings.stripeFeeRatePercent > 20) {
      db.settings.stripeFeeRatePercent = 3.6;
    }
    // お礼メッセージは後から追加した項目。旧データ・不正値は初期文、長すぎる値は500文字で切り詰める（空文字は「表示しない」として保持）
    db.settings.thankYouMessage = normalizeThankYouMessage(db.settings.thankYouMessage);
    // 梱包についてのお知らせも後から追加した項目。旧データ・不正値は初期文、長すぎる値は500文字で切り詰める（空文字は「表示しない」として保持）
    db.settings.packingNotice = normalizePackingNotice(db.settings.packingNotice);
    db.settings.deliveryNotice = normalizeDeliveryNotice(db.settings.deliveryNotice);
    db.settings.deliveryNoticeUntil = normalizeDeliveryNoticeUntil(db.settings.deliveryNoticeUntil);
    // 領収書・店頭レシートの店用控えは後から追加した項目。旧データ・不正値は初期値（領収書=有効／レシート=無効）にする
    if (typeof db.settings.receiptStoreCopyEnabled !== 'boolean') db.settings.receiptStoreCopyEnabled = true;
    if (typeof db.settings.registerReceiptStoreCopyEnabled !== 'boolean') db.settings.registerReceiptStoreCopyEnabled = false;
    if (!['logo', 'logoName', 'none'].includes(db.settings.registerReceiptDisplay)) db.settings.registerReceiptDisplay = 'logo'; // §211 旧データ・不正値は初期値（ロゴだけ）。旧§211の店名有無設定は使わない
    if (typeof db.settings.registerHandlerBarcodeRequired !== 'boolean') db.settings.registerHandlerBarcodeRequired = true; // §218 旧データ・不正値は初期値（店員バーコード必須）
    if (typeof db.settings.ownerDisplayName !== 'string') db.settings.ownerDisplayName = '';
    else db.settings.ownerDisplayName = db.settings.ownerDisplayName.trim().slice(0, 30);
    for (const k of ['ownerSurname', 'ownerGivenName']) {
      if (typeof db.settings[k] !== 'string') db.settings[k] = '';
      else db.settings[k] = db.settings[k].trim().slice(0, 15);
    }
    // 会員登録時のメール認証は後から追加した項目。旧データ・不正値は初期値（有効）にする。
    // Resend未設定・無効の間は自動バイパスされるため、既存サイトの登録は止まらない
    if (typeof db.settings.emailVerifyOnRegister !== 'boolean') db.settings.emailVerifyOnRegister = true;
    // ランキング表示は後から追加した項目。旧データ・不正値は初期値（有効）にする
    if (typeof db.settings.rankingEnabled !== 'boolean') db.settings.rankingEnabled = true;
    // ヘッダー表示は後から追加した項目。旧データ・不正値は初期値（ロゴのみ）にする
    if (!['logo', 'logoName', 'name'].includes(db.settings.headerDisplay)) db.settings.headerDisplay = 'logo';
    // 配送希望時間帯の受付も後から追加した項目。旧データ・不正値は初期値（有効）にする
    if (typeof db.settings.deliveryTimeSlotEnabled !== 'boolean') db.settings.deliveryTimeSlotEnabled = true;
    ensurePendingRegistrations(); // 仮登録（認証コード待ち）の正規化・期限切れ破棄
    for (const m of db.members) if (typeof m.emailVerifiedAt !== 'string') m.emailVerifiedAt = null; // 既存会員は未認証表示（遡って認証は求めない）
    for (const m of db.members) if (typeof m.rankingHidden !== 'boolean') m.rankingHidden = false; // ランキング非表示設定は後から追加。旧会員は表示（初期値）
    // いいね（お気に入り）は後から追加した項目。旧会員は空で補完し、不正・重複は除く
    for (const m of db.members) {
      const fav = Array.isArray(m.favoriteProductIds)
        ? [...new Set(m.favoriteProductIds.filter((id) => typeof id === 'string' && id))] : [];
      if (JSON.stringify(fav) !== JSON.stringify(m.favoriteProductIds)) { m.favoriteProductIds = fav; migrated = true; }
    }
    // ランク繰越（複製用リセットの会員引き継ぎで保存）は後から追加した項目。旧会員・不正値は0（繰越なし）にする
    for (const m of db.members) {
      if (!Number.isInteger(m.rankCarryCount) || m.rankCarryCount < 0) m.rankCarryCount = 0;
      if (!Number.isInteger(m.rankCarryAmount) || m.rankCarryAmount < 0) m.rankCarryAmount = 0;
    }
    // Stripe Terminal 設定は後から追加した項目。旧データ・不正値は無効・未登録にする
    if (typeof db.settings.stripeTerminalEnabled !== 'boolean') db.settings.stripeTerminalEnabled = false;
    if (typeof db.settings.stripeTerminalReaderId !== 'string' || (db.settings.stripeTerminalReaderId && !/^tmr_[A-Za-z0-9]+$/.test(db.settings.stripeTerminalReaderId))) db.settings.stripeTerminalReaderId = '';
    if (typeof db.settings.stripeTerminalLocationId !== 'string' || (db.settings.stripeTerminalLocationId && !/^tml_[A-Za-z0-9]+$/.test(db.settings.stripeTerminalLocationId))) db.settings.stripeTerminalLocationId = '';
    // §186 Square 設定は後から追加した項目。旧データ・不正値は未設定・Stripe選択にする
    if (!['stripe', 'square'].includes(db.settings.paymentProvider)) db.settings.paymentProvider = 'stripe';
    if (typeof db.settings.squareAccessToken !== 'string') db.settings.squareAccessToken = '';
    if (typeof db.settings.squareLocationId !== 'string') db.settings.squareLocationId = '';
    if (!['production', 'sandbox'].includes(db.settings.squareEnvironment)) db.settings.squareEnvironment = 'production';
    if (typeof db.settings.squarePaymentsEnabled !== 'boolean') db.settings.squarePaymentsEnabled = true;
    if (typeof db.settings.squareTerminalEnabled !== 'boolean') db.settings.squareTerminalEnabled = false;
    if (typeof db.settings.squareTerminalDeviceId !== 'string') db.settings.squareTerminalDeviceId = '';
    let migrated = false;
    // セッション有効期限（30日）：期限が無い旧セッションは作成時刻＋30日で補完し、期限切れは破棄する
    const nowMs = Date.now();
    for (const s of db.sessions) if (!s.expiresAt) { s.expiresAt = (s.createdAt || nowMs) + SESSION_TTL_MS; migrated = true; }
    const sessLenBefore = db.sessions.length;
    db.sessions = db.sessions.filter((s) => s.expiresAt > nowMs);
    if (db.sessions.length !== sessLenBefore) migrated = true;
    // 会員ランク設定は後から追加した項目。旧データ（欠落・不正）は初期値5段階で補完し、有効な保存値はそのまま保持する
    {
      const before = JSON.stringify(db.rankTiers);
      db.rankTiers = normalizeRankTiers(db.rankTiers);
      if (JSON.stringify(db.rankTiers) !== before) migrated = true;
    }
    for (const p of db.products) {
      if (p.salePrice === undefined) { p.salePrice = null; migrated = true; }
      if (p.newBadge === undefined) { p.newBadge = false; migrated = true; }
      // ポイント限定商品は後から追加した項目。旧商品は通常商品（false・0）で補完する
      if (typeof p.pointsOnly !== 'boolean') { p.pointsOnly = false; migrated = true; }
      if (!Number.isInteger(p.requiredPoints) || p.requiredPoints < 0) { p.requiredPoints = 0; migrated = true; }
      if (typeof p.stock !== 'number') { p.stock = 0; migrated = true; }
      if (p.condition === undefined) { p.condition = ''; migrated = true; }
      // レアリティ・商品コード・シリーズは後から追加した任意項目。旧商品は空で補完する
      if (typeof p.rarity !== 'string') { p.rarity = ''; migrated = true; }
      if (typeof p.productCode !== 'string') { p.productCode = ''; migrated = true; }
      if (typeof p.series !== 'string') { p.series = ''; migrated = true; }
      if (p.description === undefined) { p.description = ''; migrated = true; }
      if (p.image === undefined) { p.image = ''; migrated = true; }
      if (p.noSmallDelivery === undefined) { p.noSmallDelivery = false; migrated = true; }
      // 荷物サイズは後から追加した項目。旧商品は小型配送不可→60／可→小型で移行し、従来動作を保つ
      if (!parcelSizeOf(p.parcelSize)) { p.parcelSize = p.noSmallDelivery ? '60' : 'small'; migrated = true; }
      if (p.noSmallDelivery !== (p.parcelSize !== 'small')) { p.noSmallDelivery = p.parcelSize !== 'small'; migrated = true; }
      // 商品ごとの消費税区分は後から追加した項目。旧データ・不正値は ''（全体設定に従う）にする
      if (!['', 'incl', 'excl'].includes(p.taxMode)) { p.taxMode = ''; migrated = true; }
      // 個数制限・ランク制限は後から追加した項目。旧データ・不正値は制限なし（0／''）にする
      if (!Number.isInteger(p.maxQtyPerOrder) || p.maxQtyPerOrder < 0) { p.maxQtyPerOrder = 0; migrated = true; }
      if (!Number.isInteger(p.maxQtyPerMember) || p.maxQtyPerMember < 0) { p.maxQtyPerMember = 0; migrated = true; }
      if (!isValidMinRank(p.minRank)) { p.minRank = ''; migrated = true; }
      // 個数による小型配送不可のしきい値は後から追加した項目。旧データ・不正値は0（なし）にする
      if (!Number.isInteger(p.smallDeliveryQtyThreshold) || p.smallDeliveryQtyThreshold < 0) { p.smallDeliveryQtyThreshold = 0; migrated = true; }
      // 商品ごとの梱包料金は後から追加した項目。旧データ・不正値は「配送方法の設定に従う」・0円にする
      if (!PRODUCT_PACKING_MODES.includes(p.packingFeeMode)) { p.packingFeeMode = ''; migrated = true; }
      if (!isValidPackingFee(p.packingFee)) { p.packingFee = 0; migrated = true; }
      // 発送できる配送方法の制限は後から追加した項目。旧データ・不正値は null（全て可）にする。
      // 存在しない配送方法IDの除去は、配送方法の移行が済んだ後段で行う
      if (p.allowedDeliveryMethodIds !== null) {
        const ids = Array.isArray(p.allowedDeliveryMethodIds)
          ? [...new Set(p.allowedDeliveryMethodIds.filter((id) => typeof id === 'string' && id))] : [];
        const norm = ids.length ? ids : null;
        if (JSON.stringify(norm) !== JSON.stringify(p.allowedDeliveryMethodIds)) { p.allowedDeliveryMethodIds = norm; migrated = true; }
      }
      if (p.createdAt === undefined) { p.createdAt = new Date(0).toISOString(); migrated = true; }
      if (typeof p.linkKey !== 'string') { p.linkKey = ''; migrated = true; }
      if (p.linkDraft === undefined) { p.linkDraft = false; migrated = true; }
      if (p.priceSet === undefined) { p.priceSet = !p.linkKey; migrated = true; }
      if (typeof p.costPrice !== 'number') { p.costPrice = 0; migrated = true; }
      if (typeof p.storageLocation !== 'string') { p.storageLocation = ''; migrated = true; } /* §197 保管場所（棚） */
      if (typeof p.storageCase !== 'string') { p.storageCase = ''; migrated = true; } /* §198 保管場所（ケース） */
      if (typeof p.storageShelfId !== 'string') { p.storageShelfId = ''; migrated = true; }
      if (typeof p.storageCaseId !== 'string') { p.storageCaseId = ''; migrated = true; }
      if (typeof p.amountOnly !== 'boolean') { p.amountOnly = false; migrated = true; } /* §202 金額バーコード（金額だけ・在庫なし） */
      if (typeof p.suggestedPrice !== 'number') { p.suggestedPrice = 0; migrated = true; }
      // ラベル印刷記録は後から追加した項目。旧商品は印刷履歴不明のため「未印刷」(null)で補完する
      if (p.labelPrintedAt !== null && typeof p.labelPrintedAt !== 'string') { p.labelPrintedAt = null; migrated = true; }
      if (p.labelPrintedPrice !== null && !(Number.isInteger(p.labelPrintedPrice) && p.labelPrintedPrice >= 0)) { p.labelPrintedPrice = null; migrated = true; }
      // 最終価格変更メモは後から追加した項目。旧商品・不正値は null（記録なし）にする
      if (p.lastPriceChange !== null && !(p.lastPriceChange && typeof p.lastPriceChange === 'object'
        && typeof p.lastPriceChange.at === 'string' && typeof p.lastPriceChange.note === 'string')) { p.lastPriceChange = null; migrated = true; }
    }
    // ラベル印刷記録の履歴（「一つ戻る」用）は後から追加した項目。旧データ・不正値は空にする
    if (!Array.isArray(db.labelHistory)) { db.labelHistory = []; migrated = true; }
    db.labelHistory = db.labelHistory.filter((h) => h && ['print', 'reset'].includes(h.type) && Array.isArray(h.items)).slice(-20);
    // 一括値下げの取り消し用履歴は後から追加した項目。旧データ・不正値は空にする
    if (!Array.isArray(db.markdownHistory)) { db.markdownHistory = []; migrated = true; }
    db.markdownHistory = db.markdownHistory.filter((h) => h && typeof h === 'object' && Array.isArray(h.items)).slice(-20);
    // 配送方法が壊れていたらプリセットに戻す
    if (!Array.isArray(db.settings.deliveryMethods)) { db.settings.deliveryMethods = defaultDeliveryMethods(); migrated = true; }
    // 宅急便コンパクトは後から追加した配送方法。既存DBには一度だけ追加する
    // （同名の方法を手動追加済みの場合は重複させず、その設定を上書きしない。
    // 管理画面で削除した後はフラグにより再追加しない）
    if (db.settings.compactDeliveryMethodMigrated !== true) {
      const hasCompact = db.settings.deliveryMethods.some((d) => d && typeof d === 'object'
        && (d.id === COMPACT_DELIVERY_METHOD_ID || String(d.name || '').trim() === '宅急便コンパクト'));
      if (!hasCompact) {
        const insertAt = db.settings.deliveryMethods.findIndex((d) => d && d.id === 'dm-yupack');
        if (insertAt >= 0) db.settings.deliveryMethods.splice(insertAt + 1, 0, defaultCompactDeliveryMethod());
        else db.settings.deliveryMethods.unshift(defaultCompactDeliveryMethod());
      }
      db.settings.compactDeliveryMethodMigrated = true;
      migrated = true;
    }
    // 定形外郵便は店主指定（2026-12-19「250円で」）で全国一律250円・有効にする。
    // 既存DBには一度だけ適用し、既存の定形外方法（IDまたは名前に「定形外」）が
    // あれば地域別／サイズ別表を外して一律250円へ上書きする（店主の明示指示のため
    // 既存料金は保持しない）。梱包料金は方法固有の有効値があれば保持し、
    // 無効・未設定なら小型配送の初期値50円にする。説明文は空または旧初期値
    // 「補償なし」のときだけ「補償なし・追跡なし」へ揃え、カスタム説明は保持する。
    // 方法が無ければ有効なプリセットを追加する。移行後の管理編集・削除は
    // V2フラグにより再上書き／復活させない（旧フラグだけ立って方法が無い本番状態の救済を兼ねる）
    if (db.settings.teigai250MigratedV2 !== true) {
      const teigai = db.settings.deliveryMethods.find((d) => isTeigaiDeliveryMethod(d));
      if (teigai) {
        teigai.type = 'flat';
        teigai.table = null;
        teigai.sizeTable = null;
        teigai.flatFee = TEIGAI_FLAT_FEE;
        teigai.small = true;
        teigai.active = true;
        if (!isValidPackingFee(teigai.packingFee)) teigai.packingFee = 50;
        const desc = normalizeDeliveryDescription(teigai.description);
        if (!desc || desc === '補償なし') teigai.description = TEIGAI_DESCRIPTION;
      } else {
        const insertAt = db.settings.deliveryMethods.findIndex((d) => d && d.id === 'dm-pickup');
        if (insertAt >= 0) db.settings.deliveryMethods.splice(insertAt, 0, defaultTeigaiDeliveryMethod());
        else db.settings.deliveryMethods.push(defaultTeigaiDeliveryMethod());
      }
      db.settings.teigai250Migrated = true;
      db.settings.teigai250MigratedV2 = true;
      migrated = true;
    }
    // 配送方法の説明文（補償・手渡し／ポスト投函等）は後から追加した項目。
    // 既存DBには一度だけ、説明が空の方法へ方法名から判定した初期値を入れる
    // （既に説明がある方法は上書きしない。移行後に管理画面で空欄にした場合は
    // フラグにより再投入しない）。不正値（文字列以外）は空文字に正規化する
    if (db.settings.deliveryDescriptionMigrated !== true) {
      for (const d of db.settings.deliveryMethods) {
        if (d && typeof d === 'object' && !normalizeDeliveryDescription(d.description)) {
          const desc = defaultDeliveryDescription(d);
          if (desc) { d.description = desc; migrated = true; }
        }
      }
      db.settings.deliveryDescriptionMigrated = true;
      migrated = true;
    }
    for (const d of db.settings.deliveryMethods) {
      if (d && typeof d === 'object' && d.description !== normalizeDeliveryDescription(d.description)) {
        d.description = normalizeDeliveryDescription(d.description);
        migrated = true;
      }
    }
    // 宅急便は店主が現金払いのため、未編集のキャッシュレス運賃表（旧プリセットと完全一致）
    // だけを現金運賃表へ一度だけ置き換える。1セルでも編集済みの表・エリア別表は上書きしない。
    // ゆうパックのエリア別表が旧初期値（宅急便60サイズ相当）のままなら、ゆうパック60サイズ行へ揃える
    // （サイズ別表を無効化したときに宅急便の料金で請求しないため）。
    // クリックポストは2026-10-01改定で185円→240円。旧185円のままの場合だけ一度だけ置き換える
    if (db.settings.yamatoCashRatesMigrated !== true) {
      for (const d of db.settings.deliveryMethods) {
        if (!d || typeof d !== 'object') continue;
        if (isTakkyubinMethod(d)) {
          if (isOldCashlessSizeTable(d.sizeTable)) { d.sizeTable = yamatoKansaiSizeTable(); migrated = true; }
          if (isOldCashlessTable(d.table)) { d.table = { ...DEFAULT_SHIPPING_TABLE }; migrated = true; }
        } else if (isYuPackMethod(d) && isOldCashlessTable(d.table)) {
          d.table = { ...yuPackHyogoSizeTable()['60'] }; migrated = true;
        }
      }
      db.settings.yamatoCashRatesMigrated = true;
      migrated = true;
    }
    if (db.settings.clickpost240Migrated !== true) {
      for (const d of db.settings.deliveryMethods) {
        if (d && typeof d === 'object' && (d.id === 'dm-clickpost' || String(d.name || '').trim() === 'クリックポスト')
          && d.type === 'flat' && Number(d.flatFee) === 185) { d.flatFee = 240; migrated = true; }
      }
      db.settings.clickpost240Migrated = true;
      migrated = true;
    }
    // 配送方法ごとの梱包料金は後から追加した項目。旧データ・不正値は
    // 小型配送50円・大型配送160円・無料（店頭受取等）0円の初期値で補完する
    // （明示的に設定された0円は有効値としてそのまま保持する）
    for (const d of db.settings.deliveryMethods) {
      if (d && typeof d === 'object' && !isValidPackingFee(d.packingFee)) { d.packingFee = defaultPackingFeeForMethod(d); migrated = true; }
      // サイズ別送料表は後から追加した項目。旧データ（未設定）の宅配便・ゆうパック等の
      // 地域別方法は、現在のエリア別送料を全サイズにコピーして有効化する（料金は変わらない。
      // 実際のサイズ別料金に合わせて管理画面で変更してもらう）。明示的に無効化した null は保持する
      if (d && typeof d === 'object' && d.sizeTable === undefined) {
        // 宅配便・宅急便はヤマト公式運賃（関西発）、ゆうパックは日本郵便公式運賃（兵庫発）プリセット
        d.sizeTable = isTakkyubinMethod(d) ? yamatoKansaiSizeTable()
          : isYuPackMethod(d) ? yuPackHyogoSizeTable() : null;
        migrated = true;
      } else if (d && typeof d === 'object' && d.sizeTable !== null) {
        if ((isTakkyubinMethod(d) || isYuPackMethod(d)) && isUntouchedCopiedSizeTable(d)) {
          // 未編集のコピー初期値のままなら、公式運賃プリセット（宅配便＝ヤマト関西発・
          // 現金税込／ゆうパック＝日本郵便兵庫発・基本運賃）へ自動で置き換える。
          // 店舗が1セルでも編集済みの表は絶対に上書きしない。
          // 明示的に無効化した null も保持する（この分岐には来ない）
          d.sizeTable = isTakkyubinMethod(d) ? yamatoKansaiSizeTable() : yuPackHyogoSizeTable();
          migrated = true;
        } else {
          const norm = normalizeSizeTable(d.sizeTable, d.table);
          if (JSON.stringify(norm) !== JSON.stringify(d.sizeTable)) { d.sizeTable = norm; migrated = true; }
        }
      }
    }
    // 商品の発送可能配送方法の制限から、存在しない配送方法IDを取り除く
    // （空になれば null＝全て可に戻る）
    for (const p of db.products) {
      if (p.allowedDeliveryMethodIds !== null) {
        const norm = normalizeAllowedDeliveryMethodIds(p.allowedDeliveryMethodIds);
        if (JSON.stringify(norm) !== JSON.stringify(p.allowedDeliveryMethodIds)) { p.allowedDeliveryMethodIds = norm; migrated = true; }
      }
    }
    delete db.settings.shippingTable; // 旧方式（単一の送料表）は配送方法方式へ移行済み
    delete db.settings.shippingFee;
    for (const o of db.orders) {
      if (o.paid === undefined) { o.paid = o.status === '支払い済み' || o.status === '発送済み' || o.status === '完了'; migrated = true; }
      if (o.stockDeducted === undefined) { o.stockDeducted = o.status !== 'キャンセル'; migrated = true; }
      if (o.shipMemo === undefined) { o.shipMemo = ''; migrated = true; }
      if (o.trackingNumber === undefined) { o.trackingNumber = ''; migrated = true; }
      if (o.trackingCarrier === undefined) { o.trackingCarrier = ''; migrated = true; }
      // 消費税の記録は後から追加した項目。旧注文は税込み・税額0として扱い、金額は変えない
      if (o.taxMode === undefined) { o.taxMode = 'incl'; migrated = true; }
      if (o.taxAmount === undefined) { o.taxAmount = 0; migrated = true; }
      if (o.stripeSessionId === undefined) { o.stripeSessionId = null; migrated = true; }
      if (o.stripePaymentIntentId === undefined) { o.stripePaymentIntentId = null; migrated = true; }
      if (o.stripeRefundId === undefined) { o.stripeRefundId = null; migrated = true; }
      // §186 Square の記録は後から追加した項目。旧注文は未記録で補完する
      if (o.squarePaymentLinkId === undefined) { o.squarePaymentLinkId = null; migrated = true; }
      if (o.squareOrderId === undefined) { o.squareOrderId = null; migrated = true; }
      if (o.squarePaymentId === undefined) { o.squarePaymentId = null; migrated = true; }
      if (o.squarePaymentLinkUrl === undefined) { o.squarePaymentLinkUrl = null; migrated = true; }
      if (o.squareRefundId === undefined) { o.squareRefundId = null; migrated = true; }
      if (o.paidAt === undefined) { o.paidAt = null; migrated = true; }
      if (o.deliveryMethodId === undefined) { o.deliveryMethodId = null; migrated = true; }
      if (o.deliveryMethodName === undefined) { o.deliveryMethodName = ''; migrated = true; }
      // 梱包料金の記録は後から追加した項目。旧注文は0円として扱い、金額は変えない
      if (!isValidPackingFee(o.packingFee)) { o.packingFee = 0; migrated = true; }
      if (o.packingBreakdown === undefined) { o.packingBreakdown = null; migrated = true; }
      // 荷物サイズの記録は後から追加した項目。旧注文は未記録（''）として扱い、金額は変えない
      if (typeof o.parcelSize !== 'string') { o.parcelSize = ''; migrated = true; }
      if (typeof o.shippingSize !== 'string') { o.shippingSize = ''; migrated = true; }
      // サイズアップの記録は後から追加した項目。旧注文は未記録（合計0点・単位0）として扱い、金額は変えない
      if (!Number.isInteger(o.parcelTotalQty) || o.parcelTotalQty < 0) { o.parcelTotalQty = 0; migrated = true; }
      if (!Number.isInteger(o.parcelSizeUnits) || o.parcelSizeUnits < 0) { o.parcelSizeUnits = 0; migrated = true; }
      if (!Number.isInteger(o.parcelSmallQty) || o.parcelSmallQty < 0) { o.parcelSmallQty = 0; migrated = true; }
      if (!Number.isInteger(o.parcelSmallUnits) || o.parcelSmallUnits < 0) { o.parcelSmallUnits = 0; migrated = true; }
      if (typeof o.effectiveParcelSize !== 'string') { o.effectiveParcelSize = ''; migrated = true; }
      if (!o.customer) o.customer = {};
      if (typeof o.customer.prefecture !== 'string') { o.customer.prefecture = ''; migrated = true; }
      // 自動キャンセル・返金の記録は後から追加した項目。旧注文は未記録で補完する
      if (typeof o.cancelReason !== 'string') { o.cancelReason = ''; migrated = true; }
      if (o.cancelledAt === undefined) { o.cancelledAt = null; migrated = true; }
      if (typeof o.autoCancelled !== 'boolean') { o.autoCancelled = false; migrated = true; }
      if (typeof o.refundRequired !== 'boolean') { o.refundRequired = false; migrated = true; }
      if (typeof o.refundError !== 'string') { o.refundError = ''; migrated = true; }
      if (o.refundedAt === undefined) { o.refundedAt = null; migrated = true; }
      // 梱包済み（管理画面だけの作業メモ。お客様には一切出さない）は後から追加した項目
      if (o.packedAt !== null && typeof o.packedAt !== 'string') { o.packedAt = null; migrated = true; }
      // オンライン注文のポイント利用・付与記録は後から追加した項目。
      // 既存注文は利用0・付与対象外として補完し、金額・残高は変えない（遡って付与しない）
      if (!Number.isInteger(o.pointsUsed) || o.pointsUsed < 0) { o.pointsUsed = 0; migrated = true; }
      if (!Number.isInteger(o.pointsOnlyPoints) || o.pointsOnlyPoints < 0) { o.pointsOnlyPoints = 0; migrated = true; }
      if (!Number.isInteger(o.pointsDiscount) || o.pointsDiscount < 0) { o.pointsDiscount = o.pointsUsed; migrated = true; }
      if (typeof o.onlinePointsEligible !== 'boolean') { o.onlinePointsEligible = false; migrated = true; }
      if (!Number.isInteger(o.pointsEarnBase) || o.pointsEarnBase < 0) { o.pointsEarnBase = 0; migrated = true; }
      if (!Number.isInteger(o.pointsGranted) || o.pointsGranted < 0) { o.pointsGranted = 0; migrated = true; }
      if (o.pointEntryId === undefined) { o.pointEntryId = null; migrated = true; }
      if (o.pointsUsedEntryId === undefined) { o.pointsUsedEntryId = null; migrated = true; }
      if (o.pointsUsedRestoredAt === undefined) { o.pointsUsedRestoredAt = null; migrated = true; }
      if (o.pointsGrantRevokedAt === undefined) { o.pointsGrantRevokedAt = null; migrated = true; }
      if (o.pointsEarnSnapshot === undefined) { o.pointsEarnSnapshot = null; migrated = true; }
    }
    /* 在庫ルール移行（未払い注文は在庫を抑えない方式へ）：
       旧方式では注文のみモードの未払い注文が注文確定時点で在庫を減らしていたため、
       未払い・キャンセル以外で在庫を減らしたままの注文は、一度だけ在庫を戻して
       「未払いの間は在庫を確保しない」状態に合わせる。支払い済み注文の在庫は
       減らしたまま（実際に売れた分）。オークション落札分は落札者専用の在庫のため
       戻さない（専用商品の在庫1点を落札者のために保持する）。
       フラグで一度だけ実行し、再起動のたびに戻すことはしない */
    if (db.settings.stockRuleV2Migrated !== true) {
      for (const o of db.orders) {
        if (o.channel === 'store' || o.paid || o.status === 'キャンセル' || !o.stockDeducted) continue;
        if (isAuctionOrder(o)) continue;
        restoreStock(o);
      }
      db.settings.stockRuleV2Migrated = true;
      migrated = true;
    }
    /* 注文番号ごとのメッセージ統合：同じ注文に紐づくスレッド（お問い合わせ・店舗発信・
       追加請求／強制キャンセルの自動メッセージ）が複数あれば1つにまとめ、会員宛ての
       一般メッセージ（注文紐付けなし・店舗発信）も会員ごとに1つにまとめる。
       起動のたびに実行しても結果が変わらない（冪等）形にしてある */
    if (mergeDuplicateThreads() > 0) migrated = true;
    /* 強制キャンセル済み注文のメッセージ移行：
       強制キャンセル（売り切れ・支払い期限切れ・返金キャンセル）では、注文に
       紐づくメッセージスレッドのステータスを「対応中」ではなく「完了」にする。
       既に強制キャンセルされている注文の分も、移行時に一度だけ完了へ揃える。
       お客様未読はそのまま残し（キャンセル通知を読んでもらうため）、完了後に
       お客様から返信が来たら従来どおり対応中へ再オープンする。
       フラグで一度だけ実行し、再オープンしたスレッドを再起動のたびに完了へ戻さない */
    if (db.settings.autoCancelThreadsCompletedMigrated !== true) {
      const autoCancelledOrderIds = new Set(
        db.orders.filter((o) => o.status === 'キャンセル' && o.autoCancelled === true).map((o) => o.id));
      for (const t of db.inquiries) {
        if (t.orderId && autoCancelledOrderIds.has(t.orderId) && t.status !== '完了') t.status = '完了';
      }
      db.settings.autoCancelThreadsCompletedMigrated = true;
      migrated = true;
    }
    /* ポイント付与レートの初期値変更（100円=1pt → 300円=1pt）：
       旧初期値のまま（100円ごとに1pt）の既存設定だけを一度だけ300円ごとに1ptへ移行する。
       管理者が変更済みのレート（200円等）は触らない。フラグを立てるため、
       移行後に手動で100円へ戻しても再起動で上書きされない */
    if (db.settings.pointEarnRate300Migrated !== true) {
      if (db.settings.pointEarnAmount === 100 && db.settings.pointEarnPoints === 1) {
        db.settings.pointEarnAmount = 300;
      }
      db.settings.pointEarnRate300Migrated = true;
      migrated = true;
    }
    for (const a of db.auctions) {
      if (!Array.isArray(a.bids)) { a.bids = []; migrated = true; }
      if (a.buyNowPrice === undefined) { a.buyNowPrice = 0; migrated = true; }
      if (!a.increment) { a.increment = 100; migrated = true; }
      if (a.winnerId === undefined) { a.winnerId = null; migrated = true; }
      if (a.prizeProductId === undefined) { a.prizeProductId = null; migrated = true; }
      if (a.orderId === undefined) { a.orderId = null; migrated = true; }
      if (a.finalizedAt === undefined) { a.finalizedAt = null; migrated = true; }
      if (a.image === undefined) { a.image = ''; migrated = true; }
      if (a.description === undefined) { a.description = ''; migrated = true; }
    }
    for (const n of db.notices) {
      if (n.published === undefined) { n.published = false; migrated = true; }
      if (n.title === undefined) { n.title = ''; migrated = true; }
      if (n.body === undefined) { n.body = ''; migrated = true; }
    }
    for (const m of db.members) {
      if (typeof m.postal !== 'string') { m.postal = ''; migrated = true; }
      if (typeof m.address !== 'string') { m.address = ''; migrated = true; }
      if (typeof m.prefecture !== 'string') { m.prefecture = ''; migrated = true; }
      if (m.withdrawn === undefined) { m.withdrawn = false; migrated = true; }
      if (m.withdrawnAt === undefined) { m.withdrawnAt = null; migrated = true; }
    }
    /* 会員番号の補完（後から追加した項目）：既存会員（退会済み含む）に番号が無ければ、
       登録順（createdAt順）に連番を割り当てる。既に有効な番号がある会員はそのまま保持し
       （再起動で変わらない）、不正・重複の番号だけ付け替える。カウンタは既存の最大連番と
       保存済みカウンタの大きい方に合わせ、退会済みの番号も再利用されないようにする */
    if (!Number.isInteger(db.settings.memberSeq) || db.settings.memberSeq < 0) { db.settings.memberSeq = 0; migrated = true; }
    {
      const seen = new Set();
      const needNumber = [];
      for (const m of db.members) {
        if (isValidMemberNumber(m.memberNumber) && !seen.has(m.memberNumber)) {
          seen.add(m.memberNumber);
          if (memberNumberSeq(m.memberNumber) > db.settings.memberSeq) { db.settings.memberSeq = memberNumberSeq(m.memberNumber); migrated = true; }
        } else needNumber.push(m);
      }
      const order = new Map(db.members.map((m, i) => [m, i]));
      needNumber.sort((a, b) => String(a.createdAt || '').localeCompare(String(b.createdAt || '')) || order.get(a) - order.get(b));
      for (const m of needNumber) { m.memberNumber = nextMemberNumber(); migrated = true; }
    }
    /* 商品バーコードの補完（後から追加した項目）：既存商品（オークション落札分の非公開商品含む）に
       バーコードが無ければ、登録順（createdAt順）に連番を割り当てる。既に有効なバーコードがある
       商品はそのまま保持し（再起動で変わらない）、不正・重複のものだけ付け替える。カウンタは
       既存の最大連番と保存済みカウンタの大きい方に合わせ、削除済み商品の番号も再利用されない */
    if (!Number.isInteger(db.settings.productBarcodeSeq) || db.settings.productBarcodeSeq < 0) { db.settings.productBarcodeSeq = 0; migrated = true; }
    {
      const seen = new Set();
      const needBarcode = [];
      for (const p of db.products) {
        if (isValidProductBarcode(p.barcode) && !seen.has(p.barcode)) {
          seen.add(p.barcode);
          if (productBarcodeSeqOf(p.barcode) > db.settings.productBarcodeSeq) { db.settings.productBarcodeSeq = productBarcodeSeqOf(p.barcode); migrated = true; }
        } else needBarcode.push(p);
      }
      const order = new Map(db.products.map((p, i) => [p, i]));
      needBarcode.sort((a, b) => String(a.createdAt || '').localeCompare(String(b.createdAt || '')) || order.get(a) - order.get(b));
      for (const p of needBarcode) { p.barcode = nextProductBarcode(); migrated = true; }
    }
    // 状態バリアント移行：既存商品は現在の価格・在庫・状態・バーコード・ラベル印刷記録を
    // 1状態として実体化する（バーコード確定後に行い、既存ラベル・POS読取をそのまま使える）。
    // 既にvariantsがある商品は正規化と集計値同期だけ行い、価格・在庫は変えない
    for (const p of db.products) {
      const before = JSON.stringify([p.variants, p.price, p.salePrice, p.stock, p.condition, p.barcode]);
      ensureProductVariants(p);
      if (JSON.stringify([p.variants, p.price, p.salePrice, p.stock, p.condition, p.barcode]) !== before) migrated = true;
    }
    if (migrated) saveDB();
  } catch (e) {
    // マイグレーションで失敗しても、読み込めたデータ自体は保持して起動する（初期化しない）
    console.error('DBマイグレーションでエラーが発生しました（データは保持します）:', e);
  }
}
/* セッションの有効期限：ログイン状態は30日間維持される */
const SESSION_TTL_MS = 30 * 24 * 60 * 60 * 1000;
let saveTimer = null;
/* DBの書き込みは必ず「一時ファイル→リネーム」の原子的書き込みで行い、
   直近の正常な内容を db.json.bak にも残す（書き込み中断でファイルが壊れても復旧できるように）。
   以前の saveNow は DB_FILE へ直接書いていたため、デプロイ停止と重なるとファイルが
   途中で切れ、次回起動時の読み込み失敗→全データ初期化につながるおそれがあった */
function writeDBFile() {
  const tmp = DB_FILE + '.tmp';
  fs.writeFileSync(tmp, JSON.stringify(db, null, 1));
  fs.renameSync(tmp, DB_FILE);
  try { fs.copyFileSync(DB_FILE, DB_FILE + '.bak'); } catch {}
}
function saveDB() {
  clearTimeout(saveTimer);
  saveTimer = setTimeout(() => { try { writeDBFile(); } catch (e) { console.error('DB保存に失敗しました:', e); } }, 30);
}
function saveNow() { clearTimeout(saveTimer); saveTimer = null; writeDBFile(); }
loadDB();

const sha256 = (s) => crypto.createHash('sha256').update(String(s)).digest('hex');
function hashPassword(pw) {
  const salt = crypto.randomBytes(16).toString('hex');
  return salt + ':' + crypto.scryptSync(String(pw), salt, 64).toString('hex');
}
function verifyPassword(pw, stored) {
  if (!stored || typeof stored !== 'string') return false;
  const [salt, h] = stored.split(':');
  if (!salt || !/^[0-9a-f]{128}$/i.test(h || '')) return false;
  const calc = crypto.scryptSync(String(pw), salt, 64).toString('hex');
  return crypto.timingSafeEqual(Buffer.from(h, 'hex'), Buffer.from(calc, 'hex'));
}
/* 会員が存在しない場合も同じ計算量で照合し、応答時間から登録有無を推測させない */
const DUMMY_PASS_HASH = hashPassword(crypto.randomBytes(24).toString('hex'));
const newToken = () => crypto.randomBytes(32).toString('hex');
const uid = () => crypto.randomBytes(8).toString('hex');
/* ---- 認証失敗のレート制限（セキュリティ点検・買取側と同水準） ----
   管理・会員ログイン、注文番号＋電話番号／受付番号＋電話番号の照会、
   クーポン番号の事前確認は総当たりされると個人情報・管理権限に直結するため、
   失敗回数で止める。識別子ごとに10分で20回、IPごとに10分で100回。
   成功したら識別子側の記録は消す。IPはプロキシ（Render）が末尾に付ける
   X-Forwarded-For の最後の値を優先する（先頭は偽装できるため使わない） */
function clientIpOf(req) {
  const fwd = String((req && req.headers && req.headers['x-forwarded-for']) || '')
    .split(',').map((x) => x.trim()).filter(Boolean);
  if (fwd.length) return fwd[fwd.length - 1];
  return String((req && req.socket && req.socket.remoteAddress) || 'unknown');
}
const AUTH_FAIL_WINDOW_MS = 10 * 60 * 1000;
const authFailLog = new Map();
function authFailKeys(req, scope, identifier) {
  return ['id:' + scope + ':' + String(identifier || '').slice(0, 200),
    'ip:' + scope + ':' + clientIpOf(req)];
}
function authRateLimited(req, res, scope, identifier) {
  const now = Date.now();
  const [idKey, ipKey] = authFailKeys(req, scope, identifier);
  const count = (k) => (authFailLog.get(k) || []).filter((t) => now - t < AUTH_FAIL_WINDOW_MS).length;
  if (count(idKey) >= 20 || count(ipKey) >= 100) {
    send(res, 429, { ok: false, error: '試行回数が上限に達しました。10分ほど待ってから再度お試しください' });
    return true;
  }
  return false;
}
function authFailRecord(req, scope, identifier) {
  const now = Date.now();
  for (const k of authFailKeys(req, scope, identifier)) {
    const arr = (authFailLog.get(k) || []).filter((t) => now - t < AUTH_FAIL_WINDOW_MS);
    arr.push(now);
    authFailLog.set(k, arr);
  }
  if (authFailLog.size > 10000) {
    for (const [k, v] of authFailLog) {
      if (!v.some((t) => now - t < AUTH_FAIL_WINDOW_MS)) authFailLog.delete(k);
    }
  }
}
function authFailClear(req, scope, identifier) {
  authFailLog.delete(authFailKeys(req, scope, identifier)[0]);
}

function createSession(kind, ownerId) {
  const token = newToken();
  const now = Date.now();
  db.sessions.push({ tokenHash: sha256(token), kind, ownerId, createdAt: now, expiresAt: now + SESSION_TTL_MS });
  saveDB();
  return token;
}
function getSession(req, kind) {
  const auth = req.headers.authorization || '';
  const token = auth.startsWith('Bearer ') ? auth.slice(7) : null;
  if (!token) return null;
  const s = db.sessions.find((x) => x.tokenHash === sha256(token) && x.kind === kind) || null;
  if (!s) return null;
  // 有効期限（30日）を過ぎたセッションは無効。期限が無い旧セッションは作成時刻＋30日で判定する
  const exp = s.expiresAt || ((s.createdAt || 0) + SESSION_TTL_MS);
  if (exp <= Date.now()) return null;
  return s;
}

/* ---- スタッフ管理ログイン（§140） ----
   オーナーは従来の管理パスワード（settings.adminPassHash）のまま。
   スタッフは名前＋パスワード（ハッシュのみ保存）で、設定変更・キー・データ削除は不可。
   セッション ownerId は 'owner'（旧 'admin' も互換）かスタッフID。無効化したスタッフの
   セッションは即座に無効になる。操作ログは管理APIの変更系（POST/PUT/DELETE）と
   ログイン・拒否を、本文（パスワード・キー等）を残さずに記録する（直近500件、超えた分は古いものから消える） */
function ensureStaffAccounts(){
  if(!Array.isArray(db.staffAccounts)) db.staffAccounts=[];
  if(!Array.isArray(db.adminOperationLog)) db.adminOperationLog=[];
  return db.staffAccounts;
}
const STAFF_PERMISSIONS=[
  {key:'orders',label:'注文対応・追加請求'},
  {key:'products',label:'商品登録・編集・在庫変更'},
  {key:'price',label:'価格変更・値下げ'},
  {key:'register',label:'店頭レジ・現金'},
  {key:'messages',label:'メッセージ・問い合わせ対応'},
  {key:'auctions',label:'オークション・抽選'},
  {key:'receipts',label:'仕入レシート保管'},
  {key:'records',label:'売上記録・履歴印刷'},
  {key:'points',label:'会員ポイント付与・調整'},
  {key:'print',label:'ラベル・プリンター印刷'},
  {key:'notices',label:'お知らせ編集'},
  {key:'analytics',label:'売上集計の閲覧'},
  {key:'linkPublish',label:'連携商品の公開・非公開'},
  {key:'coupons',label:'クーポン管理'},
  {key:'storeLottery',label:'店頭抽選管理'},
];
/* 既存スタッフ（permissions未設定）は今までの日常業務どおり全部可 */
const STAFF_DEFAULT_PERMISSIONS=STAFF_PERMISSIONS.map(p=>p.key);
function staffPermissionsOf(st){
  if(!st||!Array.isArray(st.permissions)) return STAFF_DEFAULT_PERMISSIONS.slice();
  const valid=new Set(STAFF_PERMISSIONS.map(p=>p.key));
  return st.permissions.filter(k=>valid.has(k));
}
function actorHasPerm(actor,key){
  if(!actor) return false;
  if(actor.role==='owner') return true;
  return Array.isArray(actor.permissions)&&actor.permissions.includes(key);
}
/* 管理API→必要な権限。nullは権限チェックなし（閲覧系・共通操作）。
   設定変更・キー・削除等のオーナー専用は staffForbidden 側で従来どおり止める */
function permissionForAdminApi(method,path){
  if(/^\/api\/admin\/shelves(\/|$)/.test(path)) return 'products'; /* §198 棚・ケース一覧は在庫（商品）権限 */
  if(method==='GET'){
    if(/^\/api\/admin\/analytics(\/|$)/.test(path)) return 'analytics';
    if(/^\/api\/admin\/purchase-receipts(\/|$)/.test(path)) return 'receipts';
    /* 商品・注文に紐付いたレシート一覧もレシート保管権限（§201の境界を迂回させない） */
    if(/^\/api\/admin\/(products|orders)\/[^/]+\/(purchase-receipts|shipping-receipts)$/.test(path)) return 'receipts';
    if(/^\/api\/admin\/lottery(-campaigns)?(\/|$)/.test(path)) return 'storeLottery'; /* §181 レシート照会も店頭抽選権限 */
    /* 閲覧系も権限に合わせる（セキュリティ点検・買取側と同水準）：
       画面で隠れている一覧・個人情報・クーポンバーコードがAPI直接で読めないようにする。
       overview は管理画面の土台のため対象外（中身は overview 側で権限別に絞る）。
       会員検索・ポイント詳細は注文／レジ／ポイントのいずれかで使うため handler 側で判定する */
    if(/^\/api\/admin\/(inquiries|messages)(\/|$)/.test(path)) return 'messages';
    if(/^\/api\/admin\/(auctions|lotteries)(\/|$)/.test(path)) return 'auctions';
    if(/^\/api\/admin\/coupons(\/|$)/.test(path)) return 'coupons';
    if(/^\/api\/admin\/notices(\/|$)/.test(path)) return 'notices';
    if(/^\/api\/admin\/register(\/|$)/.test(path)) return 'register';
    return null;
  }
  if(/^\/api\/admin\/link\/products\/[^/]+\/(publish|unpublish)$/.test(path)) return 'linkPublish';
  if(/^\/api\/admin\/products\/[^/]+\/price$/.test(path)) return 'price';
  if(/^\/api\/admin\/products\/markdown(\/undo)?$/.test(path)) return 'price';
  if(/^\/api\/admin\/products(\/|$)/.test(path)) return 'products';
  if(/^\/api\/admin\/orders\/sales-record-printed$/.test(path)) return 'records';
  if(/^\/api\/admin\/orders\/[^/]+\/(status|packed|shipping-receipts)$/.test(path)) return 'orders';
  /* §215 領収書の宛名保存は注文対応・店頭レジ・印刷のいずれかで可（handler側で判定） */
  if(/^\/api\/admin\/orders\/[^/]+\/additional-charges$/.test(path)) return 'orders';
  if(/^\/api\/admin\/additional-charges\/[^/]+\/(cancel|mark-paid)$/.test(path)) return 'orders';
  if(/^\/api\/admin\/register(\/|$)/.test(path)) return 'register';
  if(/^\/api\/admin\/cash-register\/(entries|payout|sale)$/.test(path)) return 'register';
  if(/^\/api\/admin\/cloudprnt\/open-drawer$/.test(path)) return 'register';
  if(/^\/api\/admin\/(inquiries|messages)(\/|$)/.test(path)) return 'messages';
  if(/^\/api\/admin\/(auctions|lotteries)(\/|$)/.test(path)) return 'auctions';
  if(/^\/api\/admin\/purchase-receipts(\/|$)/.test(path)) return 'receipts';
  if(/^\/api\/admin\/members\/[^/]+\/points$/.test(path)) return 'points';
  if(/^\/api\/admin\/notices(\/|$)/.test(path)) return 'notices';
  if(/^\/api\/admin\/coupons(\/|$)/.test(path)) return 'coupons';
  if(/^\/api\/admin\/lottery(-campaigns)?(\/|$)/.test(path)) return 'storeLottery';
  if(/^\/api\/admin\/cloudprnt\/(print-[a-z-]+|jobs\/[^/]+\/(cancel|reprint))$/.test(path)) return 'print';
  if(/^\/api\/admin\/labels\/(mark-printed|undo)$/.test(path)) return 'print';
  return null;
}
/* §237 退職対応：退職日（この日からログイン・打刻・バーコード切替不可。
   給料は退職日の前日まで。記録・名前・操作ログは消さない。退職日を消せば復帰） */
function staffTodayJst(){return new Intl.DateTimeFormat('en-CA',{timeZone:'Asia/Tokyo',year:'numeric',month:'2-digit',day:'2-digit'}).format(new Date());}
function staffValidDateKey(v){if(!/^\d{4}-\d{2}-\d{2}$/.test(String(v||'')))return false;const dt=new Date(String(v)+'T00:00:00Z');return !Number.isNaN(dt.getTime())&&dt.toISOString().slice(0,10)===v;}
function staffRetirementDate(st){return st&&staffValidDateKey(st.retirementDate)?st.retirementDate:null;}
function staffRetired(st,date){const r=staffRetirementDate(st);return !!r&&(date||staffTodayJst())>=r;}
function staffRetirementPayTiming(st){if(st&&st.retirementPayTiming==='normal')return 'normal';if(st&&(st.retirementPayTiming==='nextDay'||st.retirementPayTiming==='retirementMonth'||staffRetirementDate(st)))return 'nextDay';return 'normal';}
function staffRetirementDateOf(staffId){const st=ensureStaffAccounts().find(x=>x.id===staffId);return staffRetirementDate(st);}
function payrollShiftAfterRetirement(sh){const r=staffRetirementDateOf(sh&&sh.staffId);return !!r&&String((sh&&sh.date)||'')>=r;}
/* 月給の日割り：期間のうち退職日の前日までの日数分（退職が期間外なら満額/0） */
function payrollMonthlyProrated(staffId,amount,periodStart,periodEnd){
  const r=staffRetirementDateOf(staffId); amount=Math.max(0,Math.floor(Number(amount)||0));
  if(!r||r>periodEnd)return amount;
  if(r<=periodStart)return 0;
  const totalDays=Math.round((Date.parse(periodEnd+'T00:00:00Z')-Date.parse(periodStart+'T00:00:00Z'))/86400000)+1;
  const workedDays=Math.round((Date.parse(r+'T00:00:00Z')-Date.parse(periodStart+'T00:00:00Z'))/86400000);
  return Math.round(amount*Math.max(0,workedDays)/Math.max(1,totalDays));
}
function staffView(s){return {id:s.id,name:s.name,surname:staffSurnameOf(s),givenName:staffGivenNameOf(s),enabled:s.enabled!==false,createdAt:s.createdAt||'',lastLoginAt:s.lastLoginAt||null,permissions:staffPermissionsOf(s),retirementDate:staffRetirementDate(s),retired:staffRetired(s),retirementPayTiming:staffRetirementPayTiming(s),barcodeIssued:!!s.barcodeCode,barcodeCode:s.barcodeCode||null,barcodeIssuedAt:s.barcodeIssuedAt||null};}
function adminActorOf(req){
  const s=getSession(req,'admin'); if(!s) return null;
  if(!s.ownerId||s.ownerId==='admin'||s.ownerId==='owner') return ownerActor(); /* §218 役職ではなく名前 */
  const st=ensureStaffAccounts().find(x=>x.id===s.ownerId);
  if(!st||st.enabled===false||staffRetired(st)) return null;
  return staffActorOf(st);
}
/* ---- 店員バーコード（§204） ----
   スタッフ・オーナーごとに推測困難なバーコード（STF-XXXX-XXXX-XXXX-XXXX）を発行し、
   管理ログイン済みの端末で読み取ると、その人の権限へ切り替わる。バーコードだけでは
   新規ログインできない（写真を撮られても管理画面には入れない）。コードは名札・ラベルを
   再印刷できるよう保存するが、APIではオーナーにだけ返す（スタッフ・公開APIには出さない）。切り替え時にパスワード入力を
   必須にする設定も選べる（初期はバーコードのみ）。無効化・削除したスタッフの
   バーコードは使えない。譲渡・複製リセットではオーナーのバーコードも消す */
const STAFF_BARCODE_ALPHABET = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789'; /* 紛らわしい I・O・0・1 を除く32文字 */
function normalizeStaffBarcode(raw) {
  const s = String(raw == null ? '' : raw).trim().toUpperCase().replace(/[\s-]/g, '');
  return /^STF[ABCDEFGHJKLMNPQRSTUVWXYZ23456789]{16}$/.test(s) ? s : null;
}
function newStaffBarcode() {
  for (;;) {
    const bytes = crypto.randomBytes(16);
    let body = '';
    for (let i = 0; i < 16; i++) body += STAFF_BARCODE_ALPHABET[bytes[i] % 32];
    const code = 'STF' + body;
    const taken = (db.settings && normalizeStaffBarcode(db.settings.ownerBarcodeCode) === code)
      || ensureStaffAccounts().some((x) => normalizeStaffBarcode(x.barcodeCode) === code);
    if (!taken) return 'STF-' + body.slice(0, 4) + '-' + body.slice(4, 8) + '-' + body.slice(8, 12) + '-' + body.slice(12, 16);
  }
}
function staffBarcodePasswordRequired() {
  return !!(db.settings && db.settings.staffBarcodePasswordRequired === true);
}
function staffBarcodeStateView() {
  return {
    ownerBarcodeIssued: !!(db.settings && db.settings.ownerBarcodeCode),
    ownerBarcodeCode: (db.settings && db.settings.ownerBarcodeCode) || null,
    ownerBarcodeIssuedAt: (db.settings && db.settings.ownerBarcodeIssuedAt) || null,
    staffBarcodePasswordRequired: staffBarcodePasswordRequired(),
    ownerDisplayName: (db.settings && db.settings.ownerDisplayName) || '',
    ownerSurname: ownerSurname(), ownerGivenName: ownerGivenName(),
    ownerName: ownerDisplayName(),
    registerHandlerBarcodeRequired: registerHandlerBarcodeRequired(),
  };
}
function findStaffBarcodeTarget(code) {
  if (db.settings && db.settings.ownerBarcodeCode && normalizeStaffBarcode(db.settings.ownerBarcodeCode) === code) {
    return { role: 'owner', id: 'owner', name: ownerDisplayName(), surname: ownerSurname() || 'オーナー', givenName: ownerGivenName(), passHash: db.settings.adminPassHash || null, staff: null };
  }
  const st = ensureStaffAccounts().find((x) => x.barcodeCode && normalizeStaffBarcode(x.barcodeCode) === code);
  if (!st) return null;
  return { role: 'staff', id: st.id, name: st.name, surname: staffSurnameOf(st) || st.name, givenName: staffGivenNameOf(st), passHash: st.passHash || null, staff: st };
}
/* レジ担当の確認トークン：店員バーコードを読み取った端末・その人だけが、
   その後の会計1回分を「担当」として記録できる。名前はクライアントから受け取らず、
   サーバーが認証済みの担当者から決める。§218 必須設定（初期値）の間は
   トークンなしの会計をサーバーでも拒否する。担当確認は会計1回分で使い切り、
   次の会計は改めて読み取る。メモリ上のみ・60分で失効 */
const staffBarcodeHandlerTokens = new Map();
function issueStaffBarcodeHandlerToken(actor, sessionTokenHash) {
  const now = Date.now();
  for (const [k, v] of staffBarcodeHandlerTokens) if (v.expiresAt <= now) staffBarcodeHandlerTokens.delete(k);
  const token = newToken();
  staffBarcodeHandlerTokens.set(sha256('staff-handler:' + token), {
    role: actor.role, id: actor.id, name: actor.name, surname: handlerSurname(actor), givenName: actor.givenName || '',
    sessionTokenHash: sessionTokenHash || '', issuedAt: new Date(now).toISOString(),
    expiresAt: now + 60 * 60 * 1000,
  });
  return token;
}
function staffBarcodeHandlerFromToken(raw, actor, req) {
  const token = String(raw || '').trim();
  if (!token || !actor) return null;
  const key = sha256('staff-handler:' + token);
  const rec = staffBarcodeHandlerTokens.get(key);
  if (!rec || rec.expiresAt <= Date.now()) { staffBarcodeHandlerTokens.delete(key); return null; }
  const session = getSession(req, 'admin');
  if (!session || session.tokenHash !== rec.sessionTokenHash) return null;
  if (rec.role !== actor.role || rec.id !== actor.id) return null;
  return { role: rec.role, id: rec.id, name: rec.name, surname: rec.surname || handlerSurname(rec), givenName: rec.givenName || '', confirmedAt: rec.issuedAt, _tokenKey: key };
}
function consumeStaffBarcodeHandler(handler) {
  if (handler && handler._tokenKey) staffBarcodeHandlerTokens.delete(handler._tokenKey);
}

function logAdminOperation(actor,method,path,status,note){
  try{
    ensureStaffAccounts();
    db.adminOperationLog.unshift({id:uid(),at:new Date().toISOString(),
      actorRole:actor?actor.role:'unknown',actorId:actor?actor.id:'',actorName:actor?actor.name:'',
      method:String(method||''),path:String(path||'').slice(0,200),status:Number(status)||0,note:String(note||'').slice(0,100)});
    if(db.adminOperationLog.length>500) db.adminOperationLog.length=500; /* 上限500件、超えた分は古いものから消える（重くしないため増やさない。§150） */
    saveDB();
  }catch{}
}

/* ---- 新しい端末での管理ログイン通知（§151） ----
   端末判定はブラウザの localStorage に保存する端末ID（ログイン時に送信）で行い、
   サーバーにはハッシュだけを保存する。オーナーの初回端末は基準として記録するだけ
   （通知なし）。スタッフの初回端末と、それ以外の新しい端末は未確認通知として残し、
   管理画面上部のバナーでオーナーが気づけるようにする（確認したら消える）。
   メールは店舗宛て通知先＋Resend設定がある場合だけ補助で送る。重くしないため
   記録済み端末は1アカウント20件、未確認通知は直近50件まで */
function ensureAdminDevices(){
  if(!Array.isArray(db.adminKnownDevices)) db.adminKnownDevices=[];
  if(!Array.isArray(db.adminDeviceAlerts)) db.adminDeviceAlerts=[];
}
function adminUaSummary(ua){
  const s=String(ua||'');
  if(!s) return '端末情報なし';
  const os=/iPhone/.test(s)?'iPhone':/iPad/.test(s)?'iPad':/Android/.test(s)?'Android':/Macintosh|Mac OS/.test(s)?'Mac':/Windows/.test(s)?'Windows':/Linux/.test(s)?'Linux':'その他';
  const br=/Edg\//.test(s)?'Edge':/CriOS|Chrome\//.test(s)?'Chrome':/FxiOS|Firefox\//.test(s)?'Firefox':/Safari\//.test(s)?'Safari':'ブラウザ不明';
  return os+' / '+br;
}
function deviceNotifyStatus(){
  try{
    const s=normalizeEmailSettings();
    return {destinationSet:!!s.adminEmail, emailEnabled:!!(s.enabled&&s.apiKey&&s.fromAddress),
      ready:!!(s.enabled&&s.apiKey&&s.fromAddress&&s.adminEmail)};
  }catch{ return {destinationSet:false,emailEnabled:false,ready:false}; }
}
/* ログイン成功時に呼ぶ。戻り値 note は操作ログに残す文言 */
function checkAdminDeviceLogin(req,actor,deviceIdRaw){
  try{
    ensureAdminDevices();
    const actorKey=actor.role==='owner'?'owner':actor.id;
    const ua=String((req.headers&&req.headers['user-agent'])||'').slice(0,300);
    const now=new Date().toISOString();
    const raw=typeof deviceIdRaw==='string'?deviceIdRaw.trim():'';
    const valid=/^[A-Za-z0-9_-]{16,80}$/.test(raw);
    const mine=db.adminKnownDevices.filter(d=>d.actorKey===actorKey);
    if(valid){
      const hash=sha256('admin-device:'+raw);
      const known=mine.find(d=>d.deviceHash===hash);
      if(known){ known.lastSeenAt=now; known.ua=ua; known.actorName=actor.name; saveDB(); return {note:'ログイン'}; }
      db.adminKnownDevices.push({id:uid(),actorKey,actorRole:actor.role,actorName:actor.name,deviceHash:hash,ua,firstSeenAt:now,lastSeenAt:now});
      const over=db.adminKnownDevices.filter(d=>d.actorKey===actorKey)
        .sort((a,b)=>String(a.lastSeenAt).localeCompare(String(b.lastSeenAt)));
      while(over.length>20){ const old=over.shift(); db.adminKnownDevices=db.adminKnownDevices.filter(d=>d.id!==old.id); }
      if(actor.role==='owner'&&mine.length===0){ saveDB(); return {note:'ログイン（初回端末を基準として記録）'}; }
    }else if(actor.role==='owner'&&mine.length===0){
      return {note:'ログイン（端末IDなし・基準未記録）'};
    }
    /* 新しい端末（または端末IDなし）→ 未確認通知＋補助メール */
    const alert={id:uid(),at:now,actorRole:actor.role,actorId:actor.id,actorName:actor.name,
      ua,uaSummary:adminUaSummary(ua),deviceIdMissing:!valid,readAt:null,emailed:false};
    db.adminDeviceAlerts.unshift(alert);
    if(db.adminDeviceAlerts.length>50) db.adminDeviceAlerts.length=50;
    saveDB();
    try{
      const st=deviceNotifyStatus();
      if(st.ready){
        const s=normalizeEmailSettings();
        const when=new Date(now).toLocaleString('ja-JP',{timeZone:'Asia/Tokyo'});
        alert.emailed=queueEmail({event:'adminNewDeviceLogin',to:s.adminEmail,
          subject:'【'+'販売サイト'+'】新しい端末で管理ログインがありました',
          text:'新しい端末で管理ログインがありました。心当たりがない場合は、管理パスワードの変更とスタッフの無効化を検討してください。\n\n'
            +'誰：'+actor.name+'（'+(actor.role==='owner'?'オーナー':'スタッフ')+'）\n'
            +'いつ：'+when+'\nサイト：'+'販売サイト'+'（'+((db.settings&&db.settings.shopName)||'')+'）\n'
            +'端末：'+alert.uaSummary+(valid?'':'（端末IDなし）')+'\n'
            +'詳細（User-Agent）：'+(ua||'なし')+'\n\n'
            +'管理画面を開くと上部に未確認通知が表示されます。確認したら「確認しました」で消えます。'});
        if(alert.emailed) saveDB();
      }
    }catch{}
    return {note:'ログイン（新しい端末・オーナーへ通知）'};
  }catch{ return {note:'ログイン'}; }
}
function adminDeviceAlertsView(){
  ensureAdminDevices();
  return db.adminDeviceAlerts.slice(0,50).map(a=>({id:a.id,at:a.at,actorRole:a.actorRole,actorName:a.actorName,
    uaSummary:a.uaSummary||adminUaSummary(a.ua),deviceIdMissing:!!a.deviceIdMissing,readAt:a.readAt||null,emailed:!!a.emailed}));
}
function adminKnownDevicesView(){
  ensureAdminDevices();
  return db.adminKnownDevices.slice().sort((a,b)=>String(b.lastSeenAt).localeCompare(String(a.lastSeenAt)))
    .map(d=>({actorRole:d.actorRole,actorName:d.actorName,uaSummary:adminUaSummary(d.ua),firstSeenAt:d.firstSeenAt,lastSeenAt:d.lastSeenAt}));
}
/* スタッフに禁止する操作：設定変更・キー・データ削除・スタッフ管理・リセット類 */
function staffForbidden(method,path,actor){
  if(method==='DELETE') return true;
  if(/^\/api\/admin\/(owner-barcode|staff-barcode\/settings)$/.test(path)) return true; /* §204 発行・設定はオーナーのみ（切替だけ全員可） */ /* 削除系はすべてオーナーのみ */
  if(/^\/api\/admin\/(staff|change-password|transfer-reset|duplicate-reset|clone-reset|selective-delete|maintenance|security|inventory|trade-sales|sales-copy|tax-summary)(\/|$)/.test(path)) return true; /* §195 棚卸し・§196 取引先販売・§200 売上コピー・§206 確定申告用まとめはオーナーのみ */
  /* 給料管理はオーナーのみ（本人にも見せない）。打刻・その場取消だけはログイン済みスタッフも可 */
  if(/^\/api\/admin\/payroll(\/|$)/.test(path)) return !/^\/api\/admin\/payroll\/punch(\/undo)?$/.test(path);
  if(/^\/(api\/admin)\/(settings|rank-tiers|shop-icon)(\/|$)/.test(path)&&method!=='GET') return true;
  if(/^\/api\/admin\/(email|link|stripe|square|payment|cloudprnt|cash-register)(\/|$)/.test(path)){
    /* 日常業務（印刷・レジ開く・金種記録・連携在庫の公開切替）は可、設定・キーは不可 */
    if(method==='GET'){
      if(/^\/api\/admin\/cash-register(\/|$)/.test(path)) return !actorHasPerm(actor,'register');
      /* §240 連携商品一覧は在庫欄へ移動。商品／連携公開の権限があれば一覧だけ見られる
         （連携設定・トークン等の取得は従来通りオーナーのみ） */
      if(path==='/api/admin/link/products') return !(actorHasPerm(actor,'products')||actorHasPerm(actor,'linkPublish'));
      return /^\/api\/admin\/(email|link|stripe|square|payment)(\/|$)/.test(path);
    }
    /* §170 バグ点検：日常業務でもスタッフ権限（印刷／レジ）が無ければ止める。
       以前はここで無条件に通していたため、権限を外したスタッフでも
       API直接で印刷・ドロワー開放・金種記録ができてしまった */
    if(/^\/api\/admin\/cloudprnt\/open-drawer$/.test(path)) return !actorHasPerm(actor,'register');
    if(/^\/api\/admin\/cloudprnt\/print-[a-z-]+$/.test(path)) return !actorHasPerm(actor,'print');
    if(/^\/api\/admin\/cash-register\/(entries|payout|sale)$/.test(path)) return !actorHasPerm(actor,'register');
    if(/^\/api\/admin\/link\/products\/[^/]+\/(publish|unpublish)$/.test(path)) return !actorHasPerm(actor,'linkPublish');
    return true;
  }
  if(/^\/api\/admin\/(delivery-methods)(\/|$)/.test(path)&&method!=='GET') return true;
  if(/bulk-delete$/.test(path)) return true;
  if(/^\/api\/admin\/labels\/reset$/.test(path)) return true;
  /* スタッフごとの権限（§160）：必要な権限が無ければ止める */
  const needPerm=permissionForAdminApi(method,path);
  if(needPerm&&!actorHasPerm(actor,needPerm)) return true;
  return false;
}
function needOwner(req,res){
  const a=adminActorOf(req);
  if(!a){send(res,401,{ok:false,error:'管理ログインが必要です'});return null;}
  if(a.role!=='owner'){send(res,403,{ok:false,error:'この操作はオーナーのみできます'});return null;}
  req.adminActor=a; return a;
}
/* ---- メンテナンス停止（§162）：オーナーがすぐサイトを止められる ----
   止めている間：お客様画面はメンテナンス中表示、申込・注文・登録等の
   書き込みは503で止める。管理画面はオーナーだけ入れて解除できる
   （スタッフはログインも管理APIも不可）。データは消えない */
/* §274 海斗「メンテナンス以外に緊急のなんかがあったときは？」「自分で文かけないじゃん」：
   見出しも本文もオーナーが自分で書ける形にする（メンテナンス中とは限らない）。
   停止したまま文言だけ更新もできる（since は最初の停止時刻のまま） */
function maintenanceState(){
  const m=(db.settings&&db.settings.maintenance)||{};
  return {enabled:m.enabled===true,
    title:String(m.title||'メンテナンス中').trim().slice(0,60)||'メンテナンス中',
    message:String(m.message||'ただいまメンテナンス中です。しばらくお待ちください。').slice(0,1000),
    since:m.since||null};
}
function setMaintenance(enabled,message,title){
  const cur=maintenanceState();
  db.settings.maintenance={enabled:!!enabled,
    title:String(title||cur.title||'メンテナンス中').trim().slice(0,60)||'メンテナンス中',
    message:String(message||'ただいまメンテナンス中です。しばらくお待ちください。').slice(0,1000),
    since:enabled?(cur.enabled&&cur.since?cur.since:new Date().toISOString()):null};
  saveDB();
  return maintenanceState();
}


/* ---- HTTP helpers ---- */
/* 速度改善（両サイト共通方針・DESIGN.md §42）：HTMLとJSON APIは
   Accept-Encoding: gzip のときだけ gzip 圧縮する（1KB未満は圧縮しない）。
   画像等のバイナリ（/uploads/*・レシート画像・CloudPRNT）は圧縮しない。
   APIレスポンスは会員・管理データを含みうるため常に private, no-store とし、
   公開キャッシュには絶対に載せない。Vary: Accept-Encoding で圧縮有無の
   取り違えを防ぐ。二重圧縮は Content-Encoding 既設チェックで防ぐ */
const GZIP_MIN_BYTES = 1024;
function acceptsGzip(header) {
  if (!header) return false;
  let starQ = null;
  for (const part of String(header).split(',')) {
    const [tokenRaw, ...params] = part.split(';');
    const token = tokenRaw.trim().toLowerCase();
    let q = 1;
    for (const p of params) {
      const m = /^\s*q\s*=\s*([0-9.]+)\s*$/.exec(p);
      if (m) q = Number(m[1]);
    }
    if (token === 'gzip') return q > 0;
    if (token === '*') starQ = q;
  }
  return starQ != null && starQ > 0;
}
/* If-None-Match が現在の ETag に一致するか（弱いETag・複数値・* に対応） */
function ifNoneMatchHits(header, etag) {
  if (!header || !etag) return false;
  const strip = (v) => v.trim().replace(/^W\//, '');
  return String(header).split(',').some((v) => {
    const t = v.trim();
    return t === '*' || strip(t) === strip(etag);
  });
}
function send(res, code, obj) {
  const body = Buffer.from(JSON.stringify(obj));
  const headers = {
    'Content-Type': 'application/json; charset=utf-8',
    'Cache-Control': 'private, no-store',
    'Vary': 'Accept-Encoding',
  };
  const canGzip = body.length >= GZIP_MIN_BYTES
    && acceptsGzip(res._acceptEncoding)
    && !res.getHeader('Content-Encoding');
  if (!canGzip) {
    headers['Content-Length'] = body.length;
    res.writeHead(code, headers);
    res.end(body);
    return;
  }
  // 大きなJSONでイベントループを止めないよう非同期圧縮。失敗時は無圧縮で返す
  zlib.gzip(body, { level: 6 }, (err, gz) => {
    if (res.writableEnded || res.destroyed) return;
    if (err || !gz || gz.length >= body.length) {
      headers['Content-Length'] = body.length;
      res.writeHead(code, headers);
      res.end(body);
      return;
    }
    headers['Content-Encoding'] = 'gzip';
    headers['Content-Length'] = gz.length;
    res.writeHead(code, headers);
    res.end(gz);
  });
}
function readBody(req) {
  return new Promise((resolve, reject) => {
    let size = 0; const chunks = []; let tooLarge = false;
    // 上限超過時はソケットを切断せず、受信を捨てながら最後まで読み、413 で理由を返す
    req.on('data', (c) => {
      size += c.length;
      if (size > 20 * 1024 * 1024) { tooLarge = true; chunks.length = 0; }
      else if (!tooLarge) chunks.push(c);
    });
    req.on('end', () => {
      if (tooLarge) return reject(Object.assign(new Error('送信データが大きすぎます。写真の枚数を減らして再度お試しください'), { status: 413 }));
      if (!chunks.length) return resolve({});
      try { resolve(JSON.parse(Buffer.concat(chunks).toString('utf8'))); } catch { reject(new Error('リクエスト形式が不正です')); }
    });
    req.on('error', reject);
  });
}
const yen = (n) => Number(n) || 0;
/* 価格表示（消費税）：全体設定は 'incl'=消費税込み（デフォルト・従来どおり）／'excl'=消費税別。
   商品ごとに ''=全体設定に従う（デフォルト）／'incl'=税込み／'excl'=税別 を選べる。
   有効区分が税別の商品は登録価格を税抜として扱い、その明細合計に消費税10%を加える。
   送料と梱包料金は全体設定が税別のときだけ課税対象に含める（商品ごとの設定は影響しない）。
   税額は課税対象額の合計に対して1回だけ floor(対象額/10) で計算する（明細ごとに丸めない） */
const TAX_MODES = ['incl', 'excl'];
const PRODUCT_TAX_MODES = ['', 'incl', 'excl'];
const taxModeOf = (v) => (v === 'excl' ? 'excl' : 'incl');
const productTaxModeOf = (v) => (PRODUCT_TAX_MODES.includes(v) ? v : '');
/* 商品の有効な消費税区分：商品設定があればそれ、無ければ全体設定 */
const effectiveTaxMode = (product, siteMode) => productTaxModeOf(product && product.taxMode) || taxModeOf(siteMode);
/* 注文の消費税計算。items は有効区分（taxMode: 'incl'|'excl'）を確定済みの明細。
   課税対象額 = 税別明細の合計 + （全体設定が税別なら送料＋梱包料金）。
   注文全体の区分サマリー：課税される要素（税別明細／税別送料・梱包料金）と
   課税されない要素（税込明細／税込送料・梱包料金。0円は要素に数えない）の
   有無で incl / excl / mixed を決める */
function orderTaxCalc(items, shippingFee, siteMode, packingFee) {
  const site = taxModeOf(siteMode);
  const fees = Math.max(0, yen(shippingFee)) + Math.max(0, yen(packingFee));
  const exclBase = items.reduce((sum, it) => sum + (it.taxMode === 'excl' ? yen(it.unitPrice) * yen(it.qty) : 0), 0);
  const taxableBase = exclBase + (site === 'excl' ? fees : 0);
  const taxAmount = Math.floor(Math.max(0, taxableBase) / 10);
  const hasExclItem = items.some((it) => it.taxMode === 'excl');
  const hasInclItem = items.some((it) => it.taxMode !== 'excl');
  const taxed = hasExclItem || (site === 'excl' && fees > 0);
  const untaxed = hasInclItem || (site === 'incl' && fees > 0);
  const taxMode = !taxed ? 'incl' : (!untaxed ? 'excl' : 'mixed');
  return { taxMode, taxableBase, taxAmount };
}
/* 任意価格の解釈：未指定・null・空欄は null（未設定） */
const optPriceOrNull = (v) => (v === undefined || v === null || v === '') ? null : yen(v);
/* アップロード済み画像URLだけを許可（それ以外は空文字）。
   引用符等を含む値を許すと画面の src 属性を破ってスクリプトを注入できるため、
   ファイル名の文字種まで厳密に絞る（セキュリティ点検・買取側と同水準） */
const imageUrlOrEmpty = (v) => (typeof v === 'string' && /^\/uploads\/[A-Za-z0-9._-]+$/.test(v)) ? v : '';
/* 画像の実体判定：宣言された種類と先頭バイト（マジックバイト）が一致するか */
function imageMagicOk(buf, ext) {
  if (!buf || !buf.length) return false;
  if (ext === 'png') return buf.length > 8 && buf[0] === 0x89 && buf[1] === 0x50 && buf[2] === 0x4e && buf[3] === 0x47
    && buf[4] === 0x0d && buf[5] === 0x0a && buf[6] === 0x1a && buf[7] === 0x0a;
  if (ext === 'jpg') return buf.length > 3 && buf[0] === 0xff && buf[1] === 0xd8 && buf[2] === 0xff;
  if (ext === 'webp') return buf.length > 12 && buf.toString('ascii', 0, 4) === 'RIFF' && buf.toString('ascii', 8, 12) === 'WEBP';
  return false;
}
/* dataURL画像の検証（セキュリティ点検）：宣言された種類（JPEG/PNG/WebP）と
   実際の先頭バイトが一致するものだけを受け付け、サイズ上限もかける。
   以前は中身がHTMLでも .png として保存され、認証なしURLで配信されていた */
function parseImageData(data, maxBytes, allowWebp) {
  const m = (allowWebp
    ? /^data:image\/(jpeg|png|webp);base64,([A-Za-z0-9+/=\s]+)$/
    : /^data:image\/(jpeg|png);base64,([A-Za-z0-9+/=\s]+)$/).exec(String(data || ''));
  if (!m) return null;
  let buf;
  try { buf = Buffer.from(m[2], 'base64'); } catch { return null; }
  if (!buf.length || buf.length > maxBytes) return null;
  const ext = m[1] === 'jpeg' ? 'jpg' : m[1];
  if (!imageMagicOk(buf, ext)) return null;
  return { buf, ext };
}
/* 画像URL取得のSSRF対策（セキュリティ点検）：localhost・プライベートIP・
   ループバック・リンクローカル・メタデータIP等、サーバー自身や内部
   ネットワークへの取得を止める。ホスト名だけでなくDNS解決結果のIPも
   判定し、接続時にも同じ判定を通すlookupを使うため、公開ホスト名が
   内部IPへ解決される場合（DNSリバインディング含む）も接続前に止まる */
function isPrivateIp(ip) {
  const h = String(ip || '').toLowerCase().replace(/^\[|\]$/g, '').split('%')[0];
  if (net.isIPv4(h)) {
    const [a, b] = h.split('.').map(Number);
    return a === 0 || a === 10 || a === 127 || (a === 100 && b >= 64 && b <= 127)
      || (a === 169 && b === 254) || (a === 172 && b >= 16 && b <= 31)
      || (a === 192 && (b === 0 || b === 88 || b === 168))
      || (a === 198 && (b === 18 || b === 19 || b === 51))
      || (a === 203 && b === 0) || a >= 224;
  }
  if (net.isIPv6(h)) {
    if (h === '::' || h === '::1') return true;
    const mapped = /^::ffff:(\d+\.\d+\.\d+\.\d+)$/.exec(h);
    if (mapped) return isPrivateIp(mapped[1]);
    const head = h.split(':')[0];
    const first = parseInt(head || '0', 16);
    if ((first & 0xfe00) === 0xfc00) return true; /* fc00::/7 ユニークローカル */
    if ((first & 0xffc0) === 0xfe80) return true; /* fe80::/10 リンクローカル */
    if ((first & 0xff00) === 0xff00) return true; /* ff00::/8 マルチキャスト */
    if (h.startsWith('2001:db8:') || h.startsWith('64:ff9b:')) return true;
    return false;
  }
  return true; /* IPとして解釈できない解決結果は通さない */
}
function isPrivateHost(hostname) {
  const h = String(hostname || '').toLowerCase().replace(/^\[|\]$/g, '').replace(/\.$/, '');
  if (!h || h === 'localhost' || h.endsWith('.localhost') || h.endsWith('.local') || h.endsWith('.internal')) return true;
  if (net.isIP(h)) return isPrivateIp(h);
  return false;
}
/* 接続用lookup：解決結果に1つでも内部IPがあれば接続自体を失敗させる */
function publicOnlyLookup(hostname, options, callback) {
  if (typeof options === 'function') { callback = options; options = {}; }
  const done = (err, address, family) => {
    if (err) return callback(err);
    if (options && options.all) return callback(null, address);
    return callback(null, address[0].address, address[0].family);
  };
  if (net.isIP(hostname)) {
    if (isPrivateIp(hostname)) return callback(new Error('その画像URLは取得できません'));
    return done(null, [{ address: hostname, family: net.isIPv6(hostname) ? 6 : 4 }]);
  }
  dns.lookup(hostname, { all: true, verbatim: true }, (err, addresses) => {
    if (err || !addresses || !addresses.length) return callback(err || new Error('画像の取得に失敗しました'));
    if (addresses.some((a) => isPrivateIp(a.address))) return callback(new Error('その画像URLは取得できません'));
    return done(null, addresses);
  });
}
function deleteUploadFile(url) {
  if (!url || typeof url !== 'string' || !url.startsWith('/uploads/')) return;
  try { fs.unlinkSync(path.join(UPLOAD_DIR, path.basename(url))); } catch {}
}
/* 画像URLから画像を取得して uploads に保存し、そのURL（/uploads/...）を返す。
   安全策：http/httpsのみ、内部IPへの接続禁止（リダイレクト先も毎回判定）、
   タイムアウト10秒、リダイレクトは3回まで、Content-Type と中身（マジックバイト）が
   JPEG/PNG/WebP で一致するものだけ、サイズは10MBまで。失敗時は理由つきで throw する */
function fetchImageToUploads(rawUrl, prefix, redirects = 0) {
  return new Promise((resolve, reject) => {
    let url;
    try { url = new URL(String(rawUrl || '').trim()); } catch { return reject(new Error('画像URLの形式が不正です')); }
    if (url.protocol !== 'http:' && url.protocol !== 'https:') return reject(new Error('画像URLは http/https のみ対応しています'));
    if (url.username || url.password) return reject(new Error('その画像URLは取得できません'));
    if (isPrivateHost(url.hostname)) return reject(new Error('その画像URLは取得できません'));
    const lib = url.protocol === 'https:' ? https : http;
    const req = lib.get(url, { headers: { 'User-Agent': 'Mozilla/5.0 (compatible; ec-site/1.0)' }, timeout: 10000, lookup: publicOnlyLookup }, (resp) => {
      if ([301, 302, 303, 307, 308].includes(resp.statusCode)) {
        resp.resume();
        if (redirects >= 3) return reject(new Error('画像URLのリダイレクトが多すぎます'));
        if (!resp.headers.location) return reject(new Error('画像を取得できませんでした'));
        try { return resolve(fetchImageToUploads(new URL(resp.headers.location, url).toString(), prefix, redirects + 1)); }
        catch { return reject(new Error('画像URLのリダイレクト先が不正です')); }
      }
      if (resp.statusCode !== 200) { resp.resume(); return reject(new Error(`画像を取得できませんでした（HTTP ${resp.statusCode}）`)); }
      const ct = String(resp.headers['content-type'] || '').split(';')[0].trim().toLowerCase();
      const ext = { 'image/jpeg': 'jpg', 'image/png': 'png', 'image/webp': 'webp' }[ct];
      if (!ext) { resp.resume(); return reject(new Error('画像ではないURLです（JPEG/PNG/WebPのみ対応）')); }
      const chunks = []; let size = 0; let settled = false;
      resp.on('data', (c) => {
        if (settled) return;
        size += c.length;
        if (size > 10 * 1024 * 1024) { settled = true; req.destroy(); reject(new Error('画像サイズが大きすぎます（10MBまで）')); return; }
        chunks.push(c);
      });
      resp.on('end', () => {
        if (settled) return;
        settled = true;
        const bufAll = Buffer.concat(chunks);
        if (!imageMagicOk(bufAll, ext)) return reject(new Error('画像ではないURLです（JPEG/PNG/WebPのみ対応）'));
        const safePrefix = String(prefix || 'image').replace(/[^A-Za-z0-9_-]/g, '-');
        const fname = `${safePrefix}-${Date.now()}-${crypto.randomBytes(8).toString('hex')}.${ext}`;
        try { fs.writeFileSync(path.join(UPLOAD_DIR, fname), bufAll); } catch { return reject(new Error('画像の保存に失敗しました')); }
        resolve('/uploads/' + fname);
      });
      resp.on('error', () => { if (!settled) { settled = true; reject(new Error('画像の取得に失敗しました')); } });
    });
    req.on('timeout', () => { req.destroy(); reject(new Error('画像の取得がタイムアウトしました（10秒）')); });
    req.on('error', (e) => reject(new Error(e && e.message === 'その画像URLは取得できません' ? e.message : '画像の取得に失敗しました')));
  });
}
function reqOrigin(req) {
  const proto = req.headers['x-forwarded-proto'] || 'http';
  return proto + '://' + (req.headers.host || 'localhost');
}

/* ---- 商品・在庫・送料 ---- */
/* 販売価格：セール価格が設定されていればそちらを優先する */
function effectivePrice(p) { return p.salePrice != null ? yen(p.salePrice) : yen(p.price); }
/* ---- 状態バリアント（状態別価格・在庫） ----
   商品は variants: [{id,name,price,salePrice,stock,barcode,labelPrintedAt,labelPrintedPrice}]
   を持つ。状態ごとに価格・在庫・バーコード・ラベル印刷記録が分かれる。
   商品本体の price/salePrice/stock/barcode/labelPrinted* は集計値（最安状態の価格・
   在庫合計・先頭状態のバーコードと印刷記録）として常に同期し、既存の一覧・売り切れ判定・
   選択削除・連携在庫などの読み取り側は従来どおり動く。注文・POS・ラベルは状態単位で処理する。
   既存商品は現在の価格・在庫・状態(condition)・バーコード・印刷記録を1状態として移行する。
   落札分・当選分などの内部生成商品は単一状態のまま（variants未設定でも合成して扱う） */
function variantEffectivePrice(v) { return v && v.salePrice != null ? yen(v.salePrice) : yen(v && v.price); }
function variantsOf(p) {
  if (p && Array.isArray(p.variants) && p.variants.length) return p.variants;
  return [{ id: '', name: (p && p.condition) || '', price: yen(p && p.price),
    salePrice: p && p.salePrice != null ? yen(p.salePrice) : null,
    stock: Math.max(0, parseInt(p && p.stock, 10) || 0), barcode: (p && p.barcode) || '',
    labelPrintedAt: (p && p.labelPrintedAt) || null,
    labelPrintedPrice: p && Number.isInteger(p.labelPrintedPrice) ? p.labelPrintedPrice : null }];
}
function cheapestVariant(p) {
  // 一覧の最安価格は在庫のある状態から出す（全状態売り切れなら全体の最安）
  const vs = variantsOf(p);
  const inStock = vs.filter((v) => Number(v.stock || 0) > 0);
  return [...(inStock.length ? inStock : vs)].sort((a, b) => variantEffectivePrice(a) - variantEffectivePrice(b))[0];
}
function defaultVariant(p) {
  const vs = variantsOf(p);
  const inStock = vs.filter((v) => Number(v.stock || 0) > 0);
  if (!inStock.length) return vs[0];
  return [...inStock].sort((a, b) => variantEffectivePrice(a) - variantEffectivePrice(b))[0];
}
/* variantId 指定ありで見つからなければ null（不正指定）。指定なしは既定状態（在庫ありの最安） */
function findVariant(p, variantId) {
  if (variantId) return variantsOf(p).find((v) => v.id === variantId) || null;
  return defaultVariant(p);
}
function productStockTotal(p) { return variantsOf(p).reduce((sum, v) => sum + Math.max(0, parseInt(v.stock, 10) || 0), 0); }
function syncProductAggregates(p) {
  if (!p || !Array.isArray(p.variants) || !p.variants.length) return p;
  p.stock = productStockTotal(p);
  const cheap = cheapestVariant(p);
  p.price = yen(cheap.price);
  p.salePrice = cheap.salePrice != null ? yen(cheap.salePrice) : null;
  p.condition = p.variants.length === 1 ? (p.variants[0].name || '') : '';
  if (isValidProductBarcode(p.variants[0].barcode)) p.barcode = p.variants[0].barcode;
  p.labelPrintedAt = p.variants[0].labelPrintedAt || null;
  p.labelPrintedPrice = Number.isInteger(p.variants[0].labelPrintedPrice) ? p.variants[0].labelPrintedPrice : null;
  return p;
}
/* variants を正規化して実体化する（ID・バーコードの発行、集計値の同期）。
   既存状態のバーコード・ラベル印刷記録は保持し、不正・重複のバーコードだけ付け替える */
function ensureProductVariants(p) {
  if (!Array.isArray(p.variants) || !p.variants.length) {
    p.variants = variantsOf(p).map((v) => ({ ...v }));
  }
  const used = new Set();
  for (const other of db.products) {
    if (other === p) continue;
    if (other.barcode) used.add(other.barcode);
    if (Array.isArray(other.variants)) for (const v of other.variants) if (v && v.barcode) used.add(v.barcode);
  }
  const seenIds = new Set();
  for (const v of p.variants) {
    if (!v.id || typeof v.id !== 'string' || seenIds.has(v.id)) v.id = uid();
    seenIds.add(v.id);
    v.name = String(v.name || '').trim().slice(0, 50);
    v.price = yen(v.price);
    v.salePrice = v.salePrice != null ? yen(v.salePrice) : null;
    v.stock = Math.max(0, parseInt(v.stock, 10) || 0);
    if (!isValidProductBarcode(v.barcode) || used.has(v.barcode)) v.barcode = nextProductBarcode();
    used.add(v.barcode);
    if (v.labelPrintedAt !== null && typeof v.labelPrintedAt !== 'string') v.labelPrintedAt = null;
    if (v.labelPrintedPrice !== null && !(Number.isInteger(v.labelPrintedPrice) && v.labelPrintedPrice >= 0)) v.labelPrintedPrice = null;
  }
  syncProductAggregates(p);
  return p.variants;
}
/* 状態指定の在庫増減。状態が消えていれば先頭状態へ寄せる（注文キャンセルの復元を失わない）。
   variants未実体化の内部生成商品は本体stockを直接増減する従来動作 */
function adjustVariantStock(p, variantId, delta) {
  if (!p) return;
  if (!Array.isArray(p.variants) || !p.variants.length) {
    p.stock = Math.max(0, (parseInt(p.stock, 10) || 0) + delta);
    return;
  }
  const v = (variantId && p.variants.find((x) => x.id === variantId))
    || (delta < 0 ? defaultVariant(p) : p.variants[0]);
  v.stock = Math.max(0, (parseInt(v.stock, 10) || 0) + delta);
  syncProductAggregates(p);
}
/* 管理画面からの状態入力の検証・正規化。既存状態IDが一致する行はバーコード・
   ラベル印刷記録を引き継ぐ（入力側のバーコードは信用しない）。エラー時は {error} */
function parseVariantsInput(list, base) {
  if (!Array.isArray(list) || !list.length || list.length > 20) {
    return { error: '状態は1〜20件で入力してください' };
  }
  const existing = new Map(variantsOf(base || {}).filter((v) => v.id).map((v) => [v.id, v]));
  const names = new Set();
  const variants = [];
  for (const raw of list) {
    const r = raw && typeof raw === 'object' ? raw : {};
    const name = String(r.name || '').trim().slice(0, 50);
    if (list.length > 1 && !name) return { error: '状態が複数ある場合は、すべての状態名を入力してください' };
    if (name && names.has(name)) return { error: `状態名「${name}」が重複しています` };
    if (name) names.add(name);
    const price = Number(r.price);
    if (!Number.isInteger(price) || price < 0 || price > 99999999) {
      return { error: '状態ごとの価格は0〜99,999,999円の整数で入力してください' };
    }
    let salePrice = null;
    if (r.salePrice !== undefined && r.salePrice !== null && r.salePrice !== '') {
      salePrice = Number(r.salePrice);
      if (!Number.isInteger(salePrice) || salePrice < 1 || salePrice > 99999999) {
        return { error: '状態ごとのセール価格は1〜99,999,999円の整数で入力してください（空欄＝セールなし）' };
      }
      if (price > 0 && salePrice >= price) return { error: 'セール価格は通常価格より安くしてください' };
    }
    const stock = Number(r.stock);
    if (!Number.isInteger(stock) || stock < 0 || stock > 999999) {
      return { error: '状態ごとの在庫数は0〜999,999の整数で入力してください' };
    }
    const prev = r.id ? existing.get(r.id) : null;
    variants.push({ id: prev ? prev.id : uid(), name, price, salePrice, stock,
      barcode: prev ? prev.barcode : '', labelPrintedAt: prev ? prev.labelPrintedAt : null,
      labelPrintedPrice: prev ? prev.labelPrintedPrice : null });
  }
  return { variants };
}
/* 注文明細の表示名（状態名があれば併記する。単一・無名状態は従来どおり商品名だけ） */
function orderItemName(p, v) {
  return v && v.name ? `${p.name}（${v.name}）` : p.name;
}
/* いいね（お気に入り）数。会員ごとの favoriteProductIds から数える */
function likeCountsMap() {
  const map = new Map();
  for (const m of db.members) {
    if (m.withdrawn || !Array.isArray(m.favoriteProductIds)) continue;
    for (const id of new Set(m.favoriteProductIds)) map.set(id, (map.get(id) || 0) + 1);
  }
  return map;
}
function likeCountOf(productId, map) {
  if (map) return map.get(productId) || 0;
  let n = 0;
  for (const m of db.members) {
    if (!m.withdrawn && Array.isArray(m.favoriteProductIds) && m.favoriteProductIds.includes(productId)) n++;
  }
  return n;
}
/* ラベルに印字される価格（セール価格優先）。販売価格未設定の下書きは null（価格未設定） */
function labelPriceOf(p, v) { if (p.pointsOnly) return Number.isInteger(p.requiredPoints) && p.requiredPoints > 0 ? p.requiredPoints : null; return p.priceSet === false ? null : (v ? variantEffectivePrice(v) : effectivePrice(p)); }
/* ラベル印刷済みとして記録する（印刷日時＋その時点のラベル価格スナップショット）。
   priceOverride は編集画面で未保存の価格で印刷した場合の印字価格。保存は呼び出し側で行う */
function markLabelPrinted(prod, priceOverride, variant) {
  const at = new Date().toISOString();
  const price = priceOverride !== undefined ? priceOverride : labelPriceOf(prod, variant);
  if (variant && Array.isArray(prod.variants) && prod.variants.includes(variant)) {
    variant.labelPrintedAt = at;
    variant.labelPrintedPrice = price;
    syncProductAggregates(prod);
  } else {
    prod.labelPrintedAt = at;
    prod.labelPrintedPrice = price;
  }
}
/* ラベル印刷記録の変更履歴（「一つ戻る」用）。変更前の状態を直近20件までサーバーに保持する。
   type: 'print'（印刷済み記録）／'reset'（リセット）。items: [{id, at, price}]（変更前） */
function labelSnapshotOf(prod, variant) {
  const src = variant || prod;
  return { id: prod.id, variantId: variant ? variant.id : null,
    at: src.labelPrintedAt || null, price: Number.isInteger(src.labelPrintedPrice) ? src.labelPrintedPrice : null };
}
function pushLabelHistory(type, beforeItems) {
  if (!beforeItems.length) return;
  if (!Array.isArray(db.labelHistory)) db.labelHistory = [];
  db.labelHistory.push({ type, at: new Date().toISOString(), items: beforeItems });
  if (db.labelHistory.length > 20) db.labelHistory = db.labelHistory.slice(-20);
}
function labelUndoView() {
  const h = Array.isArray(db.labelHistory) && db.labelHistory.length ? db.labelHistory[db.labelHistory.length - 1] : null;
  if (!h) return { canUndo: false, label: '' };
  return { canUndo: true, label: (h.type === 'reset' ? '直前のリセット' : '直前の印刷記録') + h.items.length + '件' };
}
/* ---- 一括値下げ・価格変更メモ ---- */
/* 商品ごとの最終価格変更（管理画面だけに表示。公開APIには出さない） */
function recordPriceChange(prod, note, fromPrice, toPrice) {
  prod.lastPriceChange = { at: new Date().toISOString(), note: String(note || '価格を変更'),
    from: Number.isInteger(fromPrice) ? fromPrice : null, to: Number.isInteger(toPrice) ? toPrice : null };
}
/* 値下げ後の価格の丸め：yen=1円単位（切り捨て）／10=10円単位（切り捨て）／99=99円終わり（以下で最大） */
function markdownRound(v, rounding) {
  if (!Number.isFinite(v)) return null;
  if (rounding === '10') return Math.floor(v / 10) * 10;
  if (rounding === '99') return v < 99 ? Math.floor(v) : Math.floor((v - 99) / 100) * 100 + 99;
  return Math.floor(v);
}
/* 一括値下げの目標セール価格。percent/amount は現在の販売価格（セール価格優先）から引く */
function markdownTargetPrice(prod, mode, value, rounding) {
  const cur = effectivePrice(prod);
  let raw;
  if (mode === 'percent') raw = cur * (100 - value) / 100;
  else if (mode === 'amount') raw = cur - value;
  else if (mode === 'fixed') raw = value;
  else return null;
  return markdownRound(raw, rounding);
}
function markdownUndoView() {
  const h = Array.isArray(db.markdownHistory) && db.markdownHistory.length ? db.markdownHistory[db.markdownHistory.length - 1] : null;
  if (!h) return { canUndo: false, label: '', at: null, count: 0 };
  return { canUndo: true, label: h.label || '直前の一括値下げ', at: h.at || null, count: h.items.length };
}
/* お客様向けの商品表現。商品バーコードは店舗管理専用のため、公開APIには決して含めない */
/* 新着バッジは付けた日時（newBadgeAt）から3日で自動的に消える。
   旧データ（newBadgeAt なし）は商品登録日時（createdAt）を起点にし、それも無ければ期限切れ扱い */
const NEW_BADGE_TTL_MS = 3 * 24 * 60 * 60 * 1000;
function newBadgeStartMs(p) {
  const t = Date.parse(p.newBadgeAt || p.createdAt || '');
  return Number.isFinite(t) && t > 0 ? t : null;
}
function newBadgeEffective(p, nowMs = Date.now()) {
  if (!p.newBadge) return false;
  const start = newBadgeStartMs(p);
  return start !== null && nowMs < start + NEW_BADGE_TTL_MS;
}
function newBadgeExpiresAt(p) {
  const start = newBadgeStartMs(p);
  return p.newBadge && start !== null ? new Date(start + NEW_BADGE_TTL_MS).toISOString() : null;
}

/* ---- オリパ・福袋 ---- */
const PRODUCT_TYPES=['','oripa','fukubukuro'];
function parsePackContents(list){
  if(list===undefined)return {contents:undefined};
  if(!Array.isArray(list)||list.length>50)return {error:'中身は50件までで入力してください'};
  const contents=[];
  for(const raw of list){
    const r=raw&&typeof raw==='object'?raw:{};
    const name=String(r.name||'').trim().slice(0,120);
    if(!name)continue;
    const count=Number(r.count==null?1:r.count), value=Number(r.value||0);
    if(!Number.isInteger(count)||count<1||count>999999)return {error:'中身の本数は1以上の整数で入力してください'};
    if(!Number.isInteger(value)||value<0||value>99999999)return {error:'中身の金額は0以上の整数で入力してください'};
    contents.push({name,count,value,isHit:!!r.isHit,image:imageUrlOrEmpty(r.image),productId:String(r.productId||'').slice(0,80),source:['sale','buyback'].includes(r.source)?r.source:''});
  }
  return {contents};
}
function parseLastOnePrize(v){
  if(v===undefined)return {prize:undefined};
  if(!v)return {prize:null};
  const r=typeof v==='string'?{name:v}:(typeof v==='object'?v:{});
  const name=String(r.name||'').trim().slice(0,120);
  if(!name)return {prize:null};
  const value=Number(r.value||0);
  if(!Number.isInteger(value)||value<0||value>99999999)return {error:'ラストワンの金額は0以上の整数で入力してください'};
  return {prize:{name,value,image:imageUrlOrEmpty(r.image),productId:String(r.productId||'').slice(0,80)}};
}

function packTierRemaining(p,t,i){
  const rem=Array.isArray(p&&p.packContentsRemaining)?p.packContentsRemaining[i]:undefined;
  return Math.max(0,Math.min(t.count,Number.isInteger(rem)?rem:t.count));
}
function ensurePackRemaining(p){
  const c=parsePackContents(Array.isArray(p.packContents)?p.packContents:[]).contents||[];
  if(!Array.isArray(p.packContentsRemaining)||p.packContentsRemaining.length!==c.length)
    p.packContentsRemaining=c.map((t,i)=>packTierRemaining(p,t,i));
  return c;
}
function assignPackContents(p,qty){
  if(!p||p.productType!=='oripa')return []; // 福袋は中身固定・ランダム割当なし
  const contents=ensurePackRemaining(p); const out=[];
  for(let n=0;n<qty;n++){
    const remainingBefore=productStockTotal(p)-n; // deductStock内で在庫減算前に呼ぶ前提の残り口数
    const pool=[];
    contents.forEach((t,i)=>{for(let k=0;k<p.packContentsRemaining[i];k++)pool.push(i);});
    const filler=Math.max(0,remainingBefore-pool.length);
    for(let k=0;k<filler;k++)pool.push(-1);
    let pick=-1;
    if(pool.length){const idx=require('crypto').randomInt(pool.length);pick=pool[idx];}
    let a;
    if(pick>=0){p.packContentsRemaining[pick]--;const t=contents[pick];a={name:t.name,value:t.value,isHit:!!t.isHit,image:imageUrlOrEmpty(t.image),productId:t.productId||''};}
    else a={name:yen(p.packMinGuarantee)>0?'最低保証':'通常',value:yen(p.packMinGuarantee),isHit:false,image:'',productId:''};
    if(remainingBefore===1&&p.lastOnePrize&&p.lastOnePrize.name)a.lastOnePrize={...p.lastOnePrize,image:imageUrlOrEmpty(p.lastOnePrize.image)};
    out.push(a);
  }
  return out;
}
function returnPackContents(p,assignments){
  if(!p||p.productType!=='oripa'||!Array.isArray(assignments))return;
  const contents=ensurePackRemaining(p);
  for(const a of assignments){const i=contents.findIndex(t=>t.name===a.name&&(t.productId||'')===(a.productId||''));if(i>=0)p.packContentsRemaining[i]=Math.min(contents[i].count,p.packContentsRemaining[i]+1);}
}
function packInfoOf(p){
  const type=PRODUCT_TYPES.includes(p&&p.productType)?p.productType:'';
  if(!type)return {productType:'',packTotal:0,packRemaining:productStockTotal(p||{}),packSold:0,packContents:[],packMinGuarantee:0,packContentsValue:0,packHitRemaining:0,lastOnePrize:null};
  const remaining=productStockTotal(p);
  const total=Math.max(remaining,parseInt(p.packTotal,10)||0);
  const c=parsePackContents(Array.isArray(p.packContents)?p.packContents:[]);
  const l=parseLastOnePrize(p.lastOnePrize||null);
  const isFuku=type==='fukubukuro';
  // 福袋：中身は1袋に全部入る固定内容（count=1袋あたり個数）。当たり・最低保証・ラストワンは無い
  const contents=(c.contents||[]).map((t,i)=>isFuku?{...t,isHit:false,remainingCount:t.count}:{...t,remainingCount:packTierRemaining(p,t,i)});
  return {productType:type,packTotal:total,packRemaining:remaining,packSold:Math.max(0,total-remaining),
    packContents:contents,packMinGuarantee:isFuku?0:yen(p.packMinGuarantee),
    packContentsValue:contents.reduce((a,t)=>a+t.value*t.count,0),
    packHitRemaining:isFuku?0:contents.filter(t=>t.isHit).reduce((a,t)=>a+t.remainingCount,0),
    lastOnePrize:isFuku?null:(l.prize||null)};
}

/* §138 注文明細とは別に出す福袋・オリパの中身明細。
   注文時点の中身を明細へスナップショットし、後で商品を編集・削除しても
   注文の中身明細・還元率が変わらないようにする。旧注文（スナップショットなし）は
   現在の商品から補って表示する。還元率は店側だけ（お客様向けには出さない） */
function packSnapshotOf(p){
  const pi=packInfoOf(p);
  if(!pi.productType)return null;
  return {productType:pi.productType,packTotal:pi.packTotal,packMinGuarantee:pi.packMinGuarantee,
    packContents:pi.packContents.map(t=>({name:t.name,count:t.count,value:t.value,isHit:!!t.isHit,image:imageUrlOrEmpty(t.image),productId:t.productId||'',source:t.source||''})),
    lastOnePrize:pi.lastOnePrize?{...pi.lastOnePrize,image:imageUrlOrEmpty(pi.lastOnePrize.image)}:null};
}
function packRate(numer,denom){return denom>0?Math.round(numer/denom*1000)/10:null;}
function packOrderDetailOf(it,admin){
  if(!it)return null;
  let snap=(it.packSnapshot&&typeof it.packSnapshot==='object')?it.packSnapshot:null;
  if(!snap){
    const prod=db&&Array.isArray(db.products)?db.products.find(x=>x.id===it.productId):null;
    if(prod)snap=packSnapshotOf(prod);
  }
  if(!snap||!PRODUCT_TYPES.includes(snap.productType)||!snap.productType)return null;
  const qty=Math.max(0,parseInt(it.qty,10)||0);
  const unitPrice=yen(it.unitPrice);
  const contents=(Array.isArray(snap.packContents)?snap.packContents:[]).map(t=>({
    name:String(t.name||''),count:Math.max(0,parseInt(t.count,10)||0),value:yen(t.value),
    isHit:!!t.isHit,image:imageUrlOrEmpty(t.image),productId:t.productId||'',source:t.source||''}));
  if(snap.productType==='fukubukuro'){
    const perBagValue=contents.reduce((a,t)=>a+t.value*t.count,0);
    const d={productType:'fukubukuro',label:'福袋',qty,unitPrice,contents,
      contentsValuePerBag:perBagValue,contentsValueTotal:perBagValue*qty,paidTotal:unitPrice*qty};
    if(admin)d.returnRate=packRate(perBagValue,unitPrice);
    return d;
  }
  // オリパ：割当中身は店側だけ。お客様向けには中身一覧（当たり一覧）だけ出し、割当・還元率は出さない
  const assignments=Array.isArray(it.packAssignments)?it.packAssignments:[];
  const assignedValue=assignments.reduce((a,x)=>a+yen(x&&x.value)+yen(x&&x.lastOnePrize&&x.lastOnePrize.value),0);
  const packTotal=Math.max(0,parseInt(snap.packTotal,10)||0);
  const contentsCount=contents.reduce((a,t)=>a+t.count,0);
  const overallNumer=contents.reduce((a,t)=>a+t.value*t.count,0)
    +(snap.lastOnePrize?yen(snap.lastOnePrize.value):0)
    +Math.max(0,packTotal-contentsCount)*yen(snap.packMinGuarantee);
  const d={productType:'oripa',label:'オリパ',qty,unitPrice,packTotal,
    packMinGuarantee:yen(snap.packMinGuarantee),contents,
    lastOnePrize:snap.lastOnePrize?{...snap.lastOnePrize,image:imageUrlOrEmpty(snap.lastOnePrize.image)}:null,
    contentsValueTotal:contents.reduce((a,t)=>a+t.value*t.count,0),paidTotal:unitPrice*qty};
  if(admin){
    d.assignments=assignments.map((x)=>x&&typeof x==='object'?{...x,image:imageUrlOrEmpty(x.image),...(x.lastOnePrize?{lastOnePrize:{...x.lastOnePrize,image:imageUrlOrEmpty(x.lastOnePrize.image)}}:{})}:x);
    d.assignedValueTotal=assignedValue;
    d.returnRate=assignments.length?packRate(assignedValue,unitPrice*qty):null; // この注文の還元率
    d.packReturnRate=packRate(overallNumer,unitPrice*packTotal); // オリパ全体の還元率
  }
  return d;
}
function enrichOrderPackDetails(view,admin){
  if(view&&Array.isArray(view.items)){
    view.items=view.items.map(it=>{
      const x={...it,image:imageUrlOrEmpty(it.image)};
      const d=packOrderDetailOf(it,admin);
      if(d)x.packDetail=d; else delete x.packDetail;
      delete x.packSnapshot; // 生スナップショットは出さず、整形した中身明細だけ出す
      if(!admin)delete x.packAssignments;
      return x;
    });
  }
  return view;
}
/* §179 店頭専用商品（storeOnly）：商品リスト・検索・ランキング等の
   お客様側には一切出さず、バーコードだけ発行して店頭レジで売るための商品。
   公開判定はこの関数に集約する（active でも storeOnly なら公開しない） */
function isPublicProduct(p) { return !!(p && p.active && !p.prizeFor && !p.storeOnly && !p.amountOnly); } /* §202 金額バーコードも公開しない */
function publicProduct(p, likeMap) {
  const { barcode, linkKey, linkSource, linkDraft, priceSet, costPrice, suggestedPrice, linkBarcode, linkWarning, labelPrintedAt, labelPrintedPrice, lastPriceChange, variants, storeOnly, amountOnly, storageLocation, storageCase, storageShelfId, storageCaseId, ...rest } = p; /* §197・§198 保管場所は公開しない */
  const vs = variantsOf(p);
  const stockTotal = productStockTotal(p);
  const inStockVs = vs.filter((v) => Number(v.stock || 0) > 0);
  const prices = (inStockVs.length ? inStockVs : vs).map(variantEffectivePrice);
  return {
    ...rest,
    image: imageUrlOrEmpty(p.image), /* 旧データに不正な画像URLが残っていても公開側へ出さない */
    rarity: p.rarity || '', productCode: p.productCode || '', series: p.series || '',
    // 状態別価格・在庫（バーコード・ラベル記録は店舗管理専用のため含めない）
    variants: vs.map((v) => ({ id: v.id, name: v.name || '', price: yen(v.price),
      salePrice: v.salePrice != null ? yen(v.salePrice) : null,
      effectivePrice: p.pointsOnly ? 0 : variantEffectivePrice(v),
      stock: Math.max(0, parseInt(v.stock, 10) || 0), soldOut: Number(v.stock || 0) <= 0 })),
    variantCount: vs.length,
    minPrice: p.pointsOnly ? 0 : Math.min(...prices),
    maxPrice: p.pointsOnly ? 0 : Math.max(...prices),
    stock: stockTotal,
    likeCount: likeCountOf(p.id, likeMap),
    newBadge: newBadgeEffective(p),
    newBadgeExpiresAt: newBadgeExpiresAt(p),
    taxMode: productTaxModeOf(p.taxMode),
    // 梱包料金の設定は注文画面の表示計算に必要な公開価格情報としてそのまま出す
    packingFeeMode: productPackingModeOf(p.packingFeeMode),
    packingFee: packingFeeOf(p.packingFee, 0),
    // 荷物サイズは注文画面の送料表示・小型配送判定に必要な公開情報としてそのまま出す
    parcelSize: productParcelSize(p),
    noSmallDelivery: productParcelSize(p) !== 'small',
    // 発送できる配送方法の制限（null＝全て可）。注文画面の選択可否・バッジ表示に必要
    allowedDeliveryMethodIds: productAllowedMethodIds(p),
    price: yen(cheapestVariant(p).price),
    salePrice: cheapestVariant(p).salePrice != null ? yen(cheapestVariant(p).salePrice) : null,
    effectivePrice: p.pointsOnly ? 0 : Math.min(...prices), // 一覧の最安価格（ポイント限定は0円）
    // ポイント限定商品：お金では買えず、必要ポイント数で交換する（会員ログイン必須）
    pointsOnly: !!p.pointsOnly,
    requiredPoints: Number.isInteger(p.requiredPoints) && p.requiredPoints > 0 ? p.requiredPoints : 0,
    ...packInfoOf(p),
    lottery: (() => { const l = activeLotteryForProduct(p.id); return l ? { id: l.id, status: lotteryStatus(l) } : null; })(),
    soldOut: stockTotal <= 0, // 全状態の在庫が0のときだけ売り切れ
    lowStock: stockTotal > 0 && stockTotal <= LOW_STOCK,
  };
}
/* 店舗管理向けの商品表現（商品バーコード付き。管理APIでのみ使う） */
function adminProduct(p, likeMap, actor) {
  const pi=packInfoOf(p); const isFuku=pi.productType==='fukubukuro';
  const denom=isFuku?effectivePrice(p):effectivePrice(p)*pi.packTotal;
  const numer=isFuku?pi.packContentsValue:pi.packContents.reduce((a,t)=>a+t.value*t.count,0)+(pi.lastOnePrize?pi.lastOnePrize.value:0)+Math.max(0,pi.packTotal-pi.packContents.reduce((a,t)=>a+t.count,0))*pi.packMinGuarantee;
  const view = { ...publicProduct(p, likeMap), packReturnRate: pi.productType&&denom>0?Math.round(numer/denom*1000)/10:null, barcode: p.barcode || '',
    // 管理画面では状態ごとのバーコード・ラベル印刷記録も出す（ラベルは状態別に別項目）
    variants: variantsOf(p).map((v) => ({ id: v.id, name: v.name || '', price: yen(v.price),
      salePrice: v.salePrice != null ? yen(v.salePrice) : null,
      effectivePrice: p.pointsOnly ? 0 : variantEffectivePrice(v),
      stock: Math.max(0, parseInt(v.stock, 10) || 0), soldOut: Number(v.stock || 0) <= 0,
      barcode: v.barcode || '', labelPrintedAt: v.labelPrintedAt || null,
      labelPrintedPrice: Number.isInteger(v.labelPrintedPrice) ? v.labelPrintedPrice : null })),
    storeOnly: !!p.storeOnly, // §179 店頭専用（リスト非掲載・バーコードのみ）
    amountOnly: !!p.amountOnly, // §202 金額バーコード（金額だけ・在庫管理なし）
    linkKey: p.linkKey || '', linkSource: p.linkSource || '', linkDraft: !!p.linkDraft,
    priceSet: p.priceSet !== false, costPrice: yen(p.costPrice), suggestedPrice: yen(p.suggestedPrice),
    storageLocation: p.storageLocation || '', /* §197 保管場所（棚・管理のみ） */
    storageCase: p.storageCase || '', storageShelfId: p.storageShelfId || '', storageCaseId: p.storageCaseId || '', /* §198 ケース（管理のみ） */
    linkBarcode: p.linkBarcode || '', linkWarning: p.linkWarning || '',
    labelPrintedAt: p.labelPrintedAt || null,
    labelPrintedPrice: Number.isInteger(p.labelPrintedPrice) ? p.labelPrintedPrice : null,
    lastPriceChange: (p.lastPriceChange && typeof p.lastPriceChange === 'object') ? p.lastPriceChange : null };
  /* 仕入単価・推奨価格はオーナーだけ（セキュリティ点検）。
     actor未指定の内部呼び出しも安全側に倒して落とす */
  if (!actor || actor.role !== 'owner') { delete view.costPrice; delete view.suggestedPrice; }
  if (actor && actor.role === 'staff' && !actorHasPerm(actor, 'products')) {
    delete view.storageLocation; delete view.storageCase; delete view.storageShelfId; delete view.storageCaseId;
  }
  return view;
}
/* 配送方法まわり：有効な方法だけをお客様が選べる。送料は注文時に確定し、注文データへ保存する。
   発送元そのものは計算に使わず、保存されている各方法の送料（表）が実質を決める */
function activeDeliveryMethods() {
  return (db.settings.deliveryMethods || []).filter((d) => d.active);
}
function deliveryMethodById(id) {
  return (db.settings.deliveryMethods || []).find((d) => d.id === id) || null;
}
/* 配送方法＋届け先都道府県＋小計から送料を計算する。
   送料無料の基準金額を満たした場合は、どの方法でも0円
   （送料無料は送料だけに適用し、梱包料金は別途請求する） */
function shippingForOrder(method, subtotal, prefecture, parcelSize) {
  const th = yen(db.settings.freeShippingThreshold);
  if (th > 0 && subtotal >= th) return 0;
  if (!method) return 0;
  if (method.type === 'free') return 0;
  if (method.type === 'flat') return yen(method.flatFee);
  // regional：届け先都道府県のエリアの送料。サイズ別表がある方法は荷物サイズの行を使う
  // （小型商品だけの注文は最小の60サイズ扱い）。表が無い方法は従来どおり全サイズ共通
  const area = areaOfPref(prefecture);
  if (!area) return 0;
  const sizeTable = methodSizeTable(method);
  // parcelSize にはサイズアップ後の実効サイズ（60〜160）が渡る想定。小型・未指定は60扱い
  if (sizeTable) return yen(sizeTable[effectiveParcelSize(method, parcelSize)][area]);
  if (!method.table) return 0;
  return yen(method.table[area]);
}
/* ---- 配送希望時間帯（日付指定なし・時間帯のみ） ----
   お客様が注文時に希望時間帯を選べる（任意）。確実にその時間帯に届く保証ではなく、
   画面・メールでは「ご希望に添えない場合があります」と案内する。
   対象は宅配便・ゆうパック等の地域別（regional）で小型扱いでない方法と、
   宅急便コンパクト（小型ルール適用だが宅配便のため時間帯指定可）。
   店頭受取（free）・ネコポス／クリックポスト／レターパック等の全国一律（flat）は対象外 */
const DELIVERY_TIME_SLOTS = ['午前中', '14〜16時', '16〜18時', '18〜20時', '19〜21時'];
/* 旧表記「20〜21時」は2026-12-19にヤマト標準の「19〜21時」へ修正。
   過去注文に保存済みの旧値はそのまま表示し、古い画面からの注文も弾かないよう検証では受け付ける（保存値もそのまま） */
const DELIVERY_TIME_SLOTS_LEGACY = ['20〜21時'];
function deliveryTimeSlotEnabled() {
  return !db || !db.settings || db.settings.deliveryTimeSlotEnabled !== false;
}
function deliveryMethodAcceptsTimeSlot(d) {
  return !!d && d.type === 'regional' && (!d.small || isCompactDeliveryMethod(d));
}
/* 注文の希望時間帯を検証する。受付OFF・対象外の配送方法では黙って無視（空文字）。
   対象方法で不正な値が来た場合だけエラー文字列を返す */
function parseDeliveryTimeSlot(value, method) {
  if (!deliveryTimeSlotEnabled() || !deliveryMethodAcceptsTimeSlot(method)) return { slot: '' };
  const slot = typeof value === 'string' ? value.trim() : '';
  if (!slot) return { slot: '' };
  if (!DELIVERY_TIME_SLOTS.includes(slot) && !DELIVERY_TIME_SLOTS_LEGACY.includes(slot)) return { error: '配送希望時間帯の指定が不正です' };
  return { slot };
}
function deliveryTimeSlotText(order) {
  const slot = order && typeof order.deliveryTimeSlot === 'string' ? order.deliveryTimeSlot : '';
  return slot ? '配送希望時間帯：' + slot + '（ご希望に添えない場合があります）' : '';
}
/* お客様向けの配送方法表現（送料表など金額情報は公開価格なのでそのまま出す） */
function deliveryMethodPublic(d) {
  return { id: d.id, name: d.name, type: d.type, table: d.table || null, sizeTable: methodSizeTable(d), flatFee: yen(d.flatFee), small: !!d.small, active: !!d.active,
    packingFee: packingFeeOf(d.packingFee, defaultPackingFeeForMethod(d)), compact: isCompactDeliveryMethod(d),
    description: normalizeDeliveryDescription(d.description),
    acceptsTimeSlot: deliveryMethodAcceptsTimeSlot(d) };
}
function deductStock(order) {
  if (order.stockDeducted) return;
  for (const it of order.items) {
    const p = db.products.find((x) => x.id === it.productId);
    if (it.amountOnly || (p && p.amountOnly)) continue; /* §202 金額バーコードは在庫を減らさない */
    if (p && p.productType==='oripa' && !it.packAssignments) it.packAssignments = assignPackContents(p, it.qty);
    if (p) adjustVariantStock(p, it.variantId || '', -it.qty);
  }
  order.stockDeducted = true;
}
function restoreStock(order) {
  if (!order.stockDeducted) return;
  for (const it of order.items) {
    const p = db.products.find((x) => x.id === it.productId);
    if (it.amountOnly || (p && p.amountOnly)) continue; /* §202 金額バーコードは在庫を戻さない（減らしていない） */
    if (p && it.packAssignments) { returnPackContents(p, it.packAssignments); delete it.packAssignments; }
    if (p) adjustVariantStock(p, it.variantId || '', it.qty);
  }
  order.stockDeducted = false;
}

/* ---- 未払い注文の在庫・強制キャンセル ----
   在庫は支払いが確定した時点（Stripe検証済み／店舗の入金確認）でだけ減らす。
   未払いの間は在庫を確保しないため、同じ商品の未払い注文が複数あってもよい。
   その間に売り切れて注文を満たせなくなった未払い注文と、支払い期限
   （初期値48時間・店舗設定で1〜720時間）を過ぎた未払い注文は強制キャンセルし、
   お客様へサイト内メッセージで知らせる。オークション落札分は落札者専用の
   在庫で購入期限も7日間のため、この自動キャンセルの対象外にする。
   店頭販売（POS）は即時支払いで在庫もその場で減るため対象外。
   追加請求の未払いは在庫に影響しない */
function unpaidOrderExpiryHours() {
  const v = db && db.settings ? db.settings.unpaidOrderExpiryHours : 48;
  return Number.isInteger(v) && v >= 1 && v <= 720 ? v : 48;
}
function isAuctionOrder(order) {
  if (!order) return false;
  if ((db.auctions || []).some((a) => a.orderId && a.orderId === order.id)) return true;
  return (order.items || []).some((it) => {
    const p = db.products.find((x) => x.id === it.productId);
    return !!(p && p.prizeFor);
  });
}
function isUnpaidOnlineOrder(order) {
  return !!order && order.channel !== 'store' && !order.paid && order.status === '注文受付';
}
function paymentDeadlineAt(order) {
  if (!isUnpaidOnlineOrder(order) || isAuctionOrder(order)) return null;
  const created = new Date(order.createdAt).getTime();
  if (!Number.isFinite(created)) return null;
  return new Date(created + unpaidOrderExpiryHours() * 60 * 60 * 1000).toISOString();
}
/* 注文明細を現在の在庫で満たせるか。満たせなければ理由文字列、満たせれば null。
   同じ商品の複数行は合算して判定する。商品が削除されている場合も満たせない扱い */
function orderStockShortage(order) {
  const merged = new Map();
  for (const it of order.items || []) {
    const qty = parseInt(it.qty, 10) || 0;
    const key = it.productId + '\u0000' + (it.variantId || '');
    const cur = merged.get(key) || { productId: it.productId, variantId: it.variantId || '', qty: 0 };
    cur.qty += qty;
    merged.set(key, cur);
  }
  for (const { productId, variantId, qty } of merged.values()) {
    const p = db.products.find((x) => x.id === productId);
    if (!p) return '商品が見つかりません';
    const v = findVariant(p, variantId);
    if (!v) return `「${p.name}」の状態が見つかりません`;
    if (qty > Number(v.stock || 0)) return `「${orderItemName(p, v)}」の在庫が不足しています（在庫 ${v.stock} 点）`;
  }
  return null;
}
/* 開いたままのStripeセッションを失効させる（自動キャンセル後の支払い防止）。
   失敗しても業務は止めない（ベストエフォート）。既に支払われていた場合は
   検証API側で返金処理に倒す */
function expireOrderStripeSessionQuiet(order) {
  const stripe = stripeClientForKey(stripeKeySource().key);
  if (stripe && order.stripeSessionId) {
    stripe.checkout.sessions.expire(order.stripeSessionId).catch(() => {});
  }
  // §186 Square 決済リンクも無効化する（自動キャンセル後の支払い防止）
  if (order.squarePaymentLinkId && squareTokenSource().token) {
    squareApi('DELETE', '/v2/online-checkout/payment-links/' + encodeURIComponent(order.squarePaymentLinkId)).catch(() => {});
  }
}
/* 未払い注文の強制キャンセル（売り切れ／支払い期限切れ）。
   在庫を減らしていた注文（旧方式の残り等）は戻し、お客様へメッセージを送る。
   保存は呼び出し側で行う。キャンセルしたら true */
function forceCancelUnpaidOrder(order, kind) {
  if (!isUnpaidOnlineOrder(order) || isAuctionOrder(order)) return false;
  restoreStock(order); // 未払いの間は通常減らしていないため、通常は何もしない（二重に戻さない）
  restoreOrderPointsUsed(order, '注文キャンセル'); // 未払い注文で確保していた利用ポイントを返す
  releaseCouponUsage(order); // クーポンの使用回数も戻す（§163）
  order.status = 'キャンセル';
  order.autoCancelled = true;
  order.cancelledAt = new Date().toISOString();
  order.cancelReason = kind === 'expired'
    ? `支払い期限（${unpaidOrderExpiryHours()}時間）を過ぎたため自動キャンセル`
    : '売り切れのため自動キャンセル';
  expireOrderStripeSessionQuiet(order);
  const body = kind === 'expired'
    ? `ご注文ありがとうございました。注文 ${order.number} は、お支払い期限（ご注文から${unpaidOrderExpiryHours()}時間）を過ぎたため、自動的にキャンセルとなりました。お支払いは完了していませんので、請求は発生しません。再度ご希望の場合は、あらためてご注文ください。`
    : `ご注文ありがとうございました。注文 ${order.number} は、お支払い完了前に商品が売り切れたため、自動的にキャンセルとなりました。お支払いは完了していませんので、請求は発生しません。ご迷惑をおかけし申し訳ございません。`;
   sendOrderShopMessage(order, `注文 ${order.number} のキャンセルについて`, body);
emailOrderAutoCancelled(order, body); // メールでも知らせる（サイトを見ないお客様向け）
// 強制キャンセルは対応完了として、注文に紐づくスレッドを完了にする（お客様未読は残す）
completeOrderMessageThreads(order);
  linkPushOrderStock(order);
  return true;
}
/* 現在の在庫で満たせなくなった未払い注文を強制キャンセルする。
   支払い完了・店頭販売・在庫編集などで在庫が減った直後に呼ぶ。
   在庫がまだ足りる未払い注文はそのまま残す（在庫は確保しない） */
function cancelUnfulfillableUnpaidOrders(exceptOrderId) {
  let count = 0;
  for (const o of [...db.orders]) {
    if (exceptOrderId && o.id === exceptOrderId) continue;
    if (!isUnpaidOnlineOrder(o) || isAuctionOrder(o)) continue;
    if (orderStockShortage(o) && forceCancelUnpaidOrder(o, 'soldout')) count += 1;
  }
  if (count) saveDB();
  return count;
}
/* 支払い期限を過ぎた未払い注文を強制キャンセルする。
   起動時・定期チェック・APIアクセス時に呼ぶ（外部cronは使わない） */
function expireUnpaidOrders(nowMs) {
  const now = Number.isFinite(nowMs) ? nowMs : Date.now();
  let count = 0;
  for (const o of [...db.orders]) {
    if (!isUnpaidOnlineOrder(o) || isAuctionOrder(o)) continue;
    const deadline = paymentDeadlineAt(o);
    if (deadline && new Date(deadline).getTime() <= now && forceCancelUnpaidOrder(o, 'expired')) count += 1;
  }
  if (count) saveDB();
  return count;
}

/* ---- 会員ランク・購入制限 ----
   ランク実績は「支払い済み（paid）かつキャンセル以外」の注文で数える（オンライン・店頭POS共通。
   オークション落札分・抽選当選分の購入注文も通常の注文として同じ条件で数える）。
   金額は実際に支払った税込合計（total。送料・梱包料金・消費税込み）。未払いの注文受付は、
   支払いが確定するまで実績に入らない。支払い済みの追加請求は金額だけ加算する（件数は数えない）。
   連携時は相手サイトの実績（linkActivity、メール一致）も合算する。
   これに加え、複製用リセット（会員引き継ぎON）で注文履歴を消すときに保存した
   ランク繰越（member.rankCarryCount / rankCarryAmount）を常に加算する。繰越は
   リセット時点の実績そのもの（既存の繰越＋注文＋追加請求＋連携実績）のスナップショットで、
   リセット後は履歴が消えているため二重計上にならず、繰り返しリセットしても累積する。
   繰越はランク判定（会員証・マイページ・ランク制限・抽選の最低ランク・ポイント付与レート）に
   だけ使い、ランキング（rankingResult）の購入数・購入金額には含めない */
function rankTiersView() { return normalizeRankTiers(db.rankTiers); }
/* 会員のランク繰越（欠落・不正値は0）。設定するのは複製用リセットの引き継ぎ時と、
   連携で会員が新規作成されるときだけ（選択削除・通常の履歴削除では触らない） */
function rankCarryOf(member) {
  const count = member && Number.isInteger(member.rankCarryCount) ? member.rankCarryCount : 0;
  const amount = member && Number.isInteger(member.rankCarryAmount) ? member.rankCarryAmount : 0;
  return { count: Math.max(0, count), amount: Math.max(0, amount) };
}
function memberRankStats(memberId, excludeOrderId) {
  const member = db.members.find((m) => m.id === memberId);
  const carry = rankCarryOf(member);
  let count = carry.count, amount = carry.amount;
  for (const o of db.orders) {
    if (o.memberId === memberId && o.paid && o.status !== 'キャンセル' && o.id !== excludeOrderId) { count++; amount += yen(o.total); }
  }
  // 支払い済みの追加請求（送料差額等）も実際に支払った額として累計金額に含める（件数は数えない）
  for (const c of ensureAdditionalCharges()) {
    if (c.memberId === memberId && c.status === 'paid') {
      const o = db.orders.find((x) => x.id === c.orderId);
      if (o && o.status !== 'キャンセル') amount += yen(c.amount);
    }
  }
  // 連携時は買取サイトの実績（メール一致）も合算する
  if (member && linkSettings().memberEnabled) {
    const peer = linkPeerActivity(member.email);
    count += peer.count; amount += peer.amount;
  }
  return { count, amount, carryCount: carry.count, carryAmount: carry.amount };
}
function rankForMember(memberId, excludeOrderId) {
  const tiers = rankTiersView();
  const st = memberRankStats(memberId, excludeOrderId);
  let level = 0;
  tiers.forEach((t, i) => { if (st.count >= t.minCount && st.amount >= t.minAmount) level = i; });
  return { tier: tiers[level], level, nextTier: level + 1 < tiers.length ? tiers[level + 1] : null, ...st };
}
/* 商品の minRank が要求するランクの段階。制限なしは -1、会員限定（member）は 0、
   ランクIDは現在のランク一覧での位置（初期ランクIDなら0）。未知のIDは制限なし扱い */
function minRankLevel(minRank) {
  if (!minRank) return -1;
  if (minRank === 'member') return 0;
  const i = rankTiersView().findIndex((t) => t.id === minRank);
  return i >= 0 ? i : -1;
}
/* ランクの表示名（「◯◯会員」）。名前が既に「会員」で終わる場合はそのまま使う
   （既存DBの初期ランク「一般会員」を「一般会員会員」にしないため） */
function rankDisplayName(tier) {
  if (!tier || !tier.name) return '';
  return tier.name.endsWith('会員') ? tier.name : tier.name + '会員';
}
/* 会員の累計購入個数（その商品・キャンセル以外の注文。オンライン・店頭POS共通、未払いも含む） */
function purchasedQtyOf(memberId, productId) {
  let qty = 0;
  for (const o of db.orders) {
    if (o.memberId !== memberId || o.status === 'キャンセル') continue;
    for (const it of o.items || []) if (it.productId === productId) qty += parseInt(it.qty, 10) || 0;
  }
  return qty;
}
/* 小型配送の可否判定（オンライン注文の確定時にサーバー側で必ず行う）。
   items は合算済み明細 [{product, qty}]。小型配送できない理由を日本語で返し、可能なら null。
   理由は (1) 小型配送不可フラグの商品 (2) 商品ごとの個数しきい値到達
   (3) 店舗全体の合計点数しきい値到達 の順に具体的に示す */
function smallDeliveryError(items, method) {
  const methodName = method && method.name ? method.name : '小型配送';
  for (const { product: p } of items) {
    const sz = p ? productParcelSize(p) : 'small';
    if (sz !== 'small') return `「${methodName}」は、荷物サイズ${sz}の商品「${p.name}」が含まれているため選べません`;
    if (p && p.noSmallDelivery) return `「${methodName}」は、小型配送できない商品「${p.name}」が含まれているため選べません`;
  }
  // 合算でサイズアップする注文は小型配送できない（小型のみ3個以上で60サイズ扱いに
  // なる場合も含む。60サイズ以上の商品がある場合は上の判定で先に止まる）
  const sizeUp = cartSizeUp(items);
  if (sizeUp.sizedUp) {
    if (sizeUp.smallOnly) {
      return `「${methodName}」は、小型商品3個以上のため${sizeUp.effectiveSize}サイズ扱いです（小型商品 ${sizeUp.smallQty} 個）。他の配送方法をお選びください`;
    }
    return `「${methodName}」は、合算で${sizeUp.effectiveSize}サイズ扱いのため選べません。他の配送方法をお選びください`;
  }
  for (const { product: p, qty } of items) {
    const th = p && Number.isInteger(p.smallDeliveryQtyThreshold) ? p.smallDeliveryQtyThreshold : 0;
    if (th > 0 && qty >= th) return `「${methodName}」は、「${p.name}」が ${th} 点以上のご注文では選べません（${qty} 点）。他の配送方法をお選びください`;
  }
  const totalTh = Number.isInteger(db.settings.smallDeliveryTotalQtyThreshold) ? db.settings.smallDeliveryTotalQtyThreshold : 0;
  const totalQty = items.reduce((sum, it) => sum + (it.qty || 0), 0);
  if (totalTh > 0 && totalQty >= totalTh) {
    return `「${methodName}」は、合計 ${totalTh} 点以上のご注文では選べません（合計 ${totalQty} 点）。他の配送方法をお選びください`;
  }
  return null;
}
/* 個数制限・ランク制限の判定（オンライン注文の確定時にサーバー側で必ず行う）。
   items は合算済み明細 [{product, qty}]、member はログイン中の会員または null（ゲスト）。
   オークション落札分（prizeFor）は落札者本人の購入手続きを妨げないため対象外。
   店頭レジ（POS）は管理者の裁量販売として制限を適用しない（在庫のみ判定） */
function purchaseLimitError(items, member) {
  const m = member && !member.withdrawn ? member : null;
  for (const { product: p, qty } of items) {
    if (!p || p.prizeFor) continue;
    const perOrder = Number.isInteger(p.maxQtyPerOrder) ? p.maxQtyPerOrder : 0;
    if (perOrder > 0 && qty > perOrder) {
      return `「${p.name}」はお一人様 ${perOrder} 点までです（${qty} 点は注文できません）`;
    }
    const needLevel = minRankLevel(p.minRank);
    if (needLevel >= 0) {
      const tierName = needLevel > 0 ? rankDisplayName(rankTiersView().find((x) => x.id === p.minRank)) : '';
      if (!m) {
        return tierName
          ? `「${p.name}」は${tierName}以上限定です。ログインしてからご注文ください`
          : `「${p.name}」は会員限定です。ログインしてからご注文ください`;
      }
      const r = rankForMember(m.id);
      if (r.level < needLevel) {
        return `「${p.name}」は${tierName}以上限定です（現在のランク：${rankDisplayName(r.tier)}）`;
      }
    }
    const perMember = Number.isInteger(p.maxQtyPerMember) ? p.maxQtyPerMember : 0;
    if (perMember > 0) {
      if (!m) return `「${p.name}」はお一人様合計 ${perMember} 点までのため、ログインしてからご注文ください`;
      const past = purchasedQtyOf(m.id, p.id);
      if (past + qty > perMember) {
        const remain = Math.max(0, perMember - past);
        return remain > 0
          ? `「${p.name}」はお一人様合計 ${perMember} 点までです（購入済み ${past} 点・あと ${remain} 点まで注文できます）`
          : `「${p.name}」はお一人様合計 ${perMember} 点までのため、これ以上注文できません（購入済み ${past} 点）`;
      }
    }
  }
  return null;
}
/* 会員情報の本人向け表現（パスワードハッシュは含めない）。
   会員番号は本人（ログイン中の会員）と店舗管理にだけ出し、公開APIには決して含めない */
function memberPublic(m) {
  return { id: m.id, memberNumber: m.memberNumber || '', pointBalance: pointBalanceOf(m.id), rank: rankForMember(m.id), name: m.name, nickname: m.nickname || '', email: m.email, phone: m.phone, postal: m.postal || '', prefecture: m.prefecture || '', address: m.address || '', emailVerified: !!m.emailVerifiedAt, emailVerifiedAt: m.emailVerifiedAt || null, rankingHidden: !!m.rankingHidden, favoriteProductIds: Array.isArray(m.favoriteProductIds) ? [...m.favoriteProductIds] : [] };
}
/* 店舗管理向けの会員表現（お客様一覧・会員番号検索で共用） */
function adminMemberView(m) {
  return {
    id: m.id, memberNumber: m.memberNumber || '', pointBalance: pointBalanceOf(m.id), rank: rankForMember(m.id), name: m.name, nickname: m.nickname || '', email: m.email, phone: m.phone,
    postal: m.postal || '', prefecture: m.prefecture || '', address: m.address || '',
    createdAt: m.createdAt || '', withdrawn: !!m.withdrawn, withdrawnAt: m.withdrawnAt || '',
    emailVerified: !!m.emailVerifiedAt, emailVerifiedAt: m.emailVerifiedAt || null,
    orderCount: db.orders.filter((o) => o.memberId === m.id && o.status !== 'キャンセル').length,
    // ランク繰越（複製用リセット等で引き継いだ実績分）。rank.count/amount には既に含まれている
    rankCarryCount: rankCarryOf(m).count, rankCarryAmount: rankCarryOf(m).amount,
  };
}
/* ---- ポイント（店頭・オンライン共通） ----
   台帳（pointLedger）が正で、残高はその会員の entries の points 合計。
   type: grant=付与 / use=使用 / adjust=調整（手動・返還・付与取消）/ void=退会による失効。
   points は符号付き（付与・増加調整は正、使用・減少調整・失効は負）。
   付与時の対象額と適用レート（earnAmount/earnPoints）を記録に残すため、
   後から設定を変えても過去の付与は変わらない。
   オンライン注文：会員のみ。利用は注文確定時に差し引いて確保し（二重使用防止）、
   キャンセル・強制キャンセルで返還する。付与は支払い確定時（Stripe検証済み／
   店舗の入金確認）に、ポイント利用後の商品代金（税込換算・送料／梱包料金を除く）を
   対象として1回だけ行う。追加請求も支払い確定時に請求額を対象に付与する。
   支払い済み注文のキャンセル・返金では付与を取り消し（残高がマイナスになる場合も
   台帳に残して管理画面で分かるようにする）、利用分は返還する */
/* 会員の実効付与レート：現在ランクに上書き設定（◯円ごとに◯ポイント）があればそれ、
   無ければ店舗全体のレート。判定は付与する時点（支払い確定時）のランクで行う */
function earnRateForMember(member, excludeOrderId) {
  const base = {
    earnAmount: Math.max(1, parseInt(db.settings.pointEarnAmount, 10) || 300),
    earnPoints: Math.max(1, parseInt(db.settings.pointEarnPoints, 10) || 1),
    rankOverride: false,
  };
  if (!member) return base;
  const tier = rankForMember(member.id, excludeOrderId).tier;
  if (tier && Number.isInteger(tier.pointEarnAmount) && tier.pointEarnAmount >= 1
    && Number.isInteger(tier.pointEarnPoints) && tier.pointEarnPoints >= 1) {
    return { earnAmount: tier.pointEarnAmount, earnPoints: tier.pointEarnPoints, rankOverride: true };
  }
  return base;
}
function pointSettingsView(member, excludeOrderId) {
  const rate = earnRateForMember(member || null, excludeOrderId);
  return {
    enabled: db.settings.pointsEnabled !== false,
    earnAmount: rate.earnAmount,
    earnPoints: rate.earnPoints,
    rankOverride: rate.rankOverride,
    onlineEarnEnabled: db.settings.onlinePointsEarnEnabled !== false,
    onlineRedeemEnabled: db.settings.onlinePointsRedeemEnabled !== false,
    redeemMin: Math.min(1000000, Math.max(1, parseInt(db.settings.pointRedeemMin, 10) || 1)),
    redeemMaxPercent: Math.min(100, Math.max(1, parseInt(db.settings.pointRedeemMaxPercent, 10) || 100)),
    redeemYenPerPoint: 1,
  };
}
function pointsEarnSnapshot(member, excludeOrderId) {
  const st = pointSettingsView(member || null, excludeOrderId);
  return { enabled: st.enabled && st.onlineEarnEnabled, earnAmount: st.earnAmount, earnPoints: st.earnPoints, rankOverride: st.rankOverride };
}
function pointBalanceOf(memberId) {
  const member = db.members.find((m) => m.id === memberId);
  const email = member ? linkEmailKey(member.email) : '';
  return (db.pointLedger || []).reduce((sum, e) =>
    sum + ((e.memberId === memberId || (!e.memberId && email && linkEmailKey(e.email) === email)) ? (Number(e.points) || 0) : 0), 0);
}
function pointHistoryOf(memberId) {
  const member = db.members.find((m) => m.id === memberId);
  const email = member ? linkEmailKey(member.email) : '';
  return (db.pointLedger || []).map((e, i) => ({ e, i })).filter((x) => x.e.memberId === memberId || (!x.e.memberId && email && linkEmailKey(x.e.email) === email))
    .sort((a, b) => String(b.e.createdAt).localeCompare(String(a.e.createdAt)) || b.i - a.i).map((x) => x.e)
    .map((e) => ({
      id: e.id, type: e.type, points: Number(e.points) || 0,
      purchaseAmount: e.purchaseAmount == null ? null : Number(e.purchaseAmount),
      earnAmount: e.earnAmount == null ? null : Number(e.earnAmount),
      earnPoints: e.earnPoints == null ? null : Number(e.earnPoints),
      memo: e.memo || '', balanceAfter: Number(e.balanceAfter) || 0, createdAt: e.createdAt,
    }));
}
/* 台帳へ1件追加し、追加後の残高を balanceAfter に記録する。残高が負になる追加は呼び出し側で弾く */
function addPointEntry(member, type, points, purchaseAmount, memo, rate, opts) {
  const entry = {
    id: uid(), memberId: member.id, memberNumber: member.memberNumber || '', type,
    points, purchaseAmount: purchaseAmount == null ? null : purchaseAmount,
    earnAmount: rate ? rate.earnAmount : null, earnPoints: rate ? rate.earnPoints : null,
    memo: String(memo || '').slice(0, 200),
    balanceAfter: pointBalanceOf(member.id) + points,
    createdAt: new Date().toISOString(),
  };
  entry.email = member.email || '';
  db.pointLedger.push(entry);
  if (opts && opts.noLink) return entry; // 退会失効など、連携イベントを送らない台帳記録
  enqueueLinkEvent('points', {
    email: member.email, points, pointType: type, purchaseAmount: entry.purchaseAmount,
    memo: entry.memo, source: 'ec', refEventId: entry.id,
  }, 'ec-points-' + entry.id);
  return entry;
}
const orderPointsUsed = (o) => Math.max(0, parseInt(o && o.pointsUsed, 10) || 0); // ポイント利用（値引き）分
const orderPointsOnlyPoints = (o) => Math.max(0, parseInt(o && o.pointsOnlyPoints, 10) || 0); // ポイント限定商品の交換分
const orderTotalPointsDeducted = (o) => orderPointsUsed(o) + orderPointsOnlyPoints(o);
function orderMember(o) {
  if (!o || !o.memberId) return null;
  const m = db.members.find((x) => x.id === o.memberId);
  return m && !m.withdrawn ? m : null;
}
/* オンライン注文で確保した利用ポイントを返還する（冪等）。
   退会済み会員には返さない（退会時に残高は失効済みのため） */
function restoreOrderPointsUsed(order, reason) {
  const used = orderTotalPointsDeducted(order);
  if (!used || order.pointsUsedRestoredAt) return 0;
  const member = orderMember(order);
  order.pointsUsedRestoredAt = new Date().toISOString();
  if (!member) return 0;
  addPointEntry(member, 'adjust', used, null,
    `ポイント返還（${reason || '注文キャンセル'}） ${order.number || ''}`.trim(), null);
  return used;
}
/* キャンセルから戻した注文で、返還済みの利用ポイントを再度確保する。
   残高が足りなければ false（呼び出し側で復帰を止める） */
function redeductOrderPointsUsed(order) {
  const used = orderTotalPointsDeducted(order);
  if (!used || !order.pointsUsedRestoredAt) return true;
  const member = orderMember(order);
  if (!member || pointBalanceOf(member.id) < used) return false;
  const entry = addPointEntry(member, 'use', -used, null,
    `オンライン注文で利用 ${order.number || ''}`.trim(), null);
  order.pointsUsedEntryId = entry.id;
  order.pointsUsedRestoredAt = null;
  return true;
}
/* オンライン注文のポイント付与（支払い確定時に1回だけ・冪等）。
   対象額は注文確定時にスナップショットした pointsEarnBase（利用後の商品代金・税込換算） */
function grantOnlineOrderPoints(order) {
  if (!order || order.channel === 'store' || !order.onlinePointsEligible) return 0;
  if (!order.paid || order.status === 'キャンセル') return 0;
  if (Number(order.pointsGranted) > 0 && !order.pointsGrantRevokedAt) return Number(order.pointsGranted);
  const member = orderMember(order);
  if (!member) return 0;
  // レートは支払い確定時点のランクで決める（注文時点のスナップショットは使わない）。
  // この注文自体でランクアップしても、その注文には前のランクのレートを使う
  const snap = pointsEarnSnapshot(member, order.id);
  if (!snap.enabled) return 0;
  const base = Math.max(0, parseInt(order.pointsEarnBase, 10) || 0);
  const earned = Math.floor(base / Math.max(1, snap.earnAmount || 300)) * Math.max(1, snap.earnPoints || 1);
  if (earned < 1) { order.pointsGranted = 0; return 0; }
  const entry = addPointEntry(member, 'grant', earned, base,
    `オンライン注文 ${order.number || ''}`.trim(), snap);
  order.pointsGranted = earned;
  order.pointEntryId = entry.id;
  order.pointsGrantRevokedAt = null;
  return earned;
}
/* 追加請求のポイント付与（支払い確定時に1回だけ・冪等。対象額＝請求額） */
function grantAdditionalChargePoints(charge, order) {
  if (!charge || !charge.onlinePointsEligible || charge.status !== 'paid') return 0;
  if (Number(charge.pointsGranted) > 0 && !charge.pointsGrantRevokedAt) return Number(charge.pointsGranted);
  if (!order || order.status === 'キャンセル') return 0;
  const member = orderMember(order);
  if (!member) return 0;
  const snap = pointsEarnSnapshot(member); // 支払い確定時点のランクのレート
  if (!snap.enabled) return 0;
  const base = Math.max(0, yen(charge.amount));
  const earned = Math.floor(base / Math.max(1, snap.earnAmount || 300)) * Math.max(1, snap.earnPoints || 1);
  if (earned < 1) { charge.pointsGranted = 0; return 0; }
  const entry = addPointEntry(member, 'grant', earned, base,
    `追加請求 ${charge.number || ''}（注文 ${order.number || ''}）`, snap);
  charge.pointsGranted = earned;
  charge.pointEntryId = entry.id;
  charge.pointsGrantRevokedAt = null;
  return earned;
}
/* オンライン注文（＋追加請求）の付与取消。残高がマイナスになる場合も
   台帳にそのまま残す（不足分が管理画面・履歴で分かる） */
function revokeOnlineOrderPoints(order, reason) {
  if (!order || order.channel === 'store') return 0;
  const member = orderMember(order);
  let revoked = 0;
  if (Number(order.pointsGranted) > 0 && !order.pointsGrantRevokedAt) {
    order.pointsGrantRevokedAt = new Date().toISOString();
    if (member) {
      addPointEntry(member, 'adjust', -Number(order.pointsGranted), null,
        `ポイント付与取消（${reason || '注文キャンセル'}） ${order.number || ''}`.trim(), null);
      revoked += Number(order.pointsGranted);
    }
  }
  for (const c of additionalChargesOfOrder(order.id)) {
    if (Number(c.pointsGranted) > 0 && !c.pointsGrantRevokedAt) {
      c.pointsGrantRevokedAt = new Date().toISOString();
      if (member) {
        addPointEntry(member, 'adjust', -Number(c.pointsGranted), null,
          `ポイント付与取消（${reason || '注文キャンセル'}） ${c.number || ''}（注文 ${order.number || ''}）`, null);
        revoked += Number(c.pointsGranted);
      }
    }
  }
  return revoked;
}
function needMember(req, res) {
  const s = getSession(req, 'member');
  if (!s) { send(res, 401, { ok: false, error: 'ログインが必要です' }); return null; }
  const m = db.members.find((x) => x.id === s.ownerId);
  if (!m || m.withdrawn) { send(res, 401, { ok: false, error: 'ログインが必要です' }); return null; }
  return m;
}
function needAdmin(req, res) {
  const a = adminActorOf(req);
  if (!a) { send(res, 401, { ok: false, error: '管理ログインが必要です' }); return false; }
  req.adminActor = a;
  return true;
}

/* ---- レシート保管（仕入／備品／送料・店舗管理のみ） ----
   「この商品を買って、ここで販売している」証明として、仕入時のレシート番号・
   画像を商品に紐付けて保管する。備品（スリーブ・プリンター等）のレシートも
   品目・用途付きで保管でき、備品・送料は商品に紐付けない。送料レシート（発送時に払った運賃の控え）は
   注文に紐付けられる（1枚で複数注文分・1注文に複数枚も可。店頭販売は対象外）。
   レシート番号か画像のどちらか（両方でも可）が必須。画像は1件に複数枚（最大10枚）貼れる。
   画像は公開フォルダに置かず DATA_DIR/purchase-receipts に保存し、管理認証付き
   エンドポイントでのみ配信する。公開API・お客様画面・連携イベントには一切出さない。
   買取連携の下書き商品にも同じように紐付けられる（買取記録とは別の購入証明）。
   譲渡用リセット：データ保持モードでは店舗の記録として残し、全消去モードでは
   レシートと画像をすべて消去する */
function ensurePurchaseReceipts() {
  if (!Array.isArray(db.purchaseReceipts)) db.purchaseReceipts = [];
  return db.purchaseReceipts;
}
function receiptProductSummary(p) {
  return {
    id: p.id, name: p.name, stock: p.stock, active: !!p.active,
    linkDraft: !!p.linkDraft, priceSet: p.priceSet !== false, barcode: p.barcode || '',
    category: p.category || '', condition: p.condition || '', rarity: p.rarity || '',
    productCode: p.productCode || '', series: p.series || '', linkSource: p.linkSource || '',
  };
}
const RECEIPT_CATEGORIES = { purchase: '仕入', supplies: '備品', shipping: '送料' };
const receiptCategoryOf = (r) => (RECEIPT_CATEGORIES[r && r.category] ? r.category : 'purchase');
/* §206 青色申告決算書の経費科目（決算書の並び順。支払手数料は空欄科目に追加する分）。
   レシート保管の備品・送料は、科目を指定すればその科目、指定が無ければ
   種類と品目・用途・店名・メモの言葉から自動で振り分ける */
const EXPENSE_ACCOUNTS = ['租税公課','荷造運賃','水道光熱費','旅費交通費','通信費','広告宣伝費',
  '接待交際費','損害保険料','修繕費','消耗品費','減価償却費','福利厚生費','給料賃金','外注工賃',
  '利子割引料','地代家賃','貸倒金','雑費','支払手数料'];
const EXPENSE_ACCOUNT_KEYWORDS = [
  ['旅費交通費', /交通|駐車|高速|ガソリン|電車|バス|タクシー|新幹線|飛行機|宿泊|ホテル|ETC|燃料|軽油|出張/],
  ['通信費', /通信|電話|携帯|スマホ|インターネット|回線|プロバイダ|切手|はがき|郵便料金|Wi-?Fi/i],
  ['水道光熱費', /電気|ガス|水道|光熱/],
  ['地代家賃', /家賃|賃料|地代|駐車場代.*月|テナント|店舗賃借/],
  ['広告宣伝費', /広告|宣伝|チラシ|ポスター|看板|販促|ノベルティ|名刺/],
  ['接待交際費', /接待|交際|飲食|会食|手土産|贈答/],
  ['損害保険料', /保険/],
  ['修繕費', /修理|修繕|メンテナンス|部品交換/],
  ['租税公課', /税金|印紙|登録免許|事業税|固定資産税|自動車税|手数料.*役所|許可.*手数料/],
  ['福利厚生費', /福利|健康診断|制服|ユニフォーム/],
  ['給料賃金', /給料|賃金|アルバイト代|パート代|人件費/],
  ['外注工賃', /外注|委託|代行/],
  ['利子割引料', /利息|利子|ローン.*金利|借入.*利息/],
  ['荷造運賃', /送料|運賃|宅急便|宅配|ゆうパック|レターパック|クリックポスト|梱包.*発送/],
  ['消耗品費', /スリーブ|梱包|封筒|段ボール|ダンボール|テープ|ラベル|プリンター|インク|用紙|文具|備品|袋|箱|ケース|電池|工具/],
];
function expenseAccountOf(r){
  if(r && EXPENSE_ACCOUNTS.includes(r.expenseAccount)) return r.expenseAccount;
  const cat=receiptCategoryOf(r);
  if(cat==='shipping') return '荷造運賃';
  if(cat!=='supplies') return '';
  const text=[r.item,r.store,r.memo].filter(Boolean).join(' ');
  for(const [account,re] of EXPENSE_ACCOUNT_KEYWORDS) if(re.test(text)) return account;
  return '消耗品費';
}
/* 送料レシートに紐付いた注文の要約（店舗管理のみ。注文番号・お客様名・日時・金額・追跡番号） */
function receiptOrderSummary(o) {
  return {
    id: o.id, number: o.number || '',
    customerName: (o.customer && o.customer.name) || '',
    createdAt: o.createdAt, status: o.status, paid: !!o.paid,
    total: yen(o.total), trackingNumber: o.trackingNumber || '',
  };
}
/* 注文カードに出す送料レシートの要約（店舗管理のみ） */
function shippingReceiptSummary(r) {
  return {
    id: r.id, number: r.number || '', store: r.store || '', date: r.date || '',
    amount: yen(r.amount), item: r.item || '', memo: r.memo || '',
    imageCount: receiptImageFiles(r).length,
    imageUrl: receiptImageFiles(r).length ? '/api/admin/purchase-receipts/' + r.id + '/images/0' : '',
    images: receiptImageFiles(r).map((f, i) => ({ index: i, url: '/api/admin/purchase-receipts/' + r.id + '/images/' + i })),
  };
}
const shippingReceiptsOfOrder = (orderId) => ensurePurchaseReceipts()
  .filter((r) => receiptCategoryOf(r) === 'shipping' && (r.orderIds || []).includes(orderId))
  .sort((a, b) => String(b.date || b.createdAt).localeCompare(String(a.date || a.createdAt)));
function purchaseReceiptView(r) {
  const products = (r.productIds || [])
    .map((id) => db.products.find((p) => p.id === id))
    .filter(Boolean)
    .map(receiptProductSummary);
  const orders = receiptCategoryOf(r) === 'shipping'
    ? (r.orderIds || []).map((id) => db.orders.find((o) => o.id === id && o.channel !== 'store')).filter(Boolean).map(receiptOrderSummary)
    : [];
  return {
    id: r.id, category: receiptCategoryOf(r),
    categoryLabel: RECEIPT_CATEGORIES[receiptCategoryOf(r)],
    expenseAccount: EXPENSE_ACCOUNTS.includes(r.expenseAccount) ? r.expenseAccount : '',
    expenseAccountResolved: expenseAccountOf(r), /* §206 実際に振り分けられる科目 */
    item: r.item || '',
    number: r.number || '', store: r.store || '', date: r.date || '',
    amount: yen(r.amount), memo: r.memo || '',
    hasImage: receiptImageFiles(r).length > 0,
    imageCount: receiptImageFiles(r).length,
    imageUrl: receiptImageFiles(r).length ? '/api/admin/purchase-receipts/' + r.id + '/images/0' : '',
    images: receiptImageFiles(r).map((f, i) => ({ index: i, url: '/api/admin/purchase-receipts/' + r.id + '/images/' + i })),
    productIds: products.map((p) => p.id), products,
    orderIds: orders.map((o) => o.id), orders,
    recordPrintedAt: r.recordPrintedAt || null, // §178
    createdAt: r.createdAt, updatedAt: r.updatedAt,
  };
}
/* 区分ごとの件数・合計金額（全期間／今月）。今月は購入日（YYYY-MM-DD）の
   年月が日本時間の今月と一致する分だけを数える（購入日なしは今月に含めない） */
function purchaseReceiptSummary() {
  const month = new Date(Date.now() + 9 * 60 * 60 * 1000).toISOString().slice(0, 7);
  const blank = () => ({ count: 0, total: 0, monthTotal: 0 });
  const summary = { all: blank(), purchase: blank(), supplies: blank(), shipping: blank(), month };
  for (const r of ensurePurchaseReceipts()) {
    const cat = receiptCategoryOf(r);
    for (const key of ['all', cat]) {
      summary[key].count += 1;
      summary[key].total += yen(r.amount);
      if (String(r.date || '').slice(0, 7) === month) summary[key].monthTotal += yen(r.amount);
    }
  }
  return summary;
}
/* §201 レシート保管コピー：全部／月ごと／種類ごと（仕入・備品・送料）を
   月ごとに早い順（日付昇順・同日は登録順）でテキスト化する。購入日なしは末尾に分ける。
   写真は有無と場所（管理認証付きURL）だけ入れ、画像自体は既存の拡大表示で保存・共有する。
   お客様名は入れない（紐付け注文は注文番号だけ） */
function purchaseReceiptCopyText(year, month, category) {
  const yenF = (v) => yen(v).toLocaleString('ja-JP') + '円';
  let list = ensurePurchaseReceipts().map(purchaseReceiptView);
  let title = 'レシート保管記録';
  if (category && RECEIPT_CATEGORIES[category]) {
    list = list.filter((r) => r.category === category);
    title = RECEIPT_CATEGORIES[category] + ' ' + title;
  }
  if (month) { list = list.filter((r) => String(r.date || '').startsWith(month)); title = month + ' ' + title; }
  else if (year) { list = list.filter((r) => String(r.date || '').startsWith(String(year))); title = year + '年 ' + title; }
  list.sort((a, b) => {
    const da = String(a.date || ''), dbb = String(b.date || '');
    if (!da && dbb) return 1;
    if (da && !dbb) return -1;
    return da.localeCompare(dbb) || String(a.createdAt || '').localeCompare(String(b.createdAt || ''));
  });
  const lineOf = (r) => [r.date || '購入日なし', r.categoryLabel,
    '店名：' + (r.store || '—'), '品目：' + (r.item || '—'),
    '金額' + yenF(r.amount),
    'レシート番号：' + (r.number || 'なし'),
    '備考：' + (r.memo || '—'),
    '写真：' + (r.imageCount ? 'あり（' + r.imageCount + '枚：' + r.images.map((x) => x.url).join(' ') + '）' : 'なし'),
    ...(r.products.length ? ['紐付け商品：' + r.products.map((x) => x.name).join('、')] : []),
    ...(r.orders.length ? ['紐付け注文：' + r.orders.map((x) => x.number).join('、')] : []),
  ].join('／');
  const subtotalLine = (label, rows) => {
    const parts = Object.keys(RECEIPT_CATEGORIES)
      .map((cat) => {
        const sub = rows.filter((r) => r.category === cat);
        return sub.length ? RECEIPT_CATEGORIES[cat] + ' ' + yenF(sub.reduce((a, r) => a + r.amount, 0)) + '（' + sub.length + '件）' : '';
      }).filter(Boolean);
    return label + ' 小計：' + (parts.length ? parts.join('／') + '／' : '')
      + '合計 ' + yenF(rows.reduce((a, r) => a + r.amount, 0)) + '（' + rows.length + '件）';
  };
  const lines = [title + '（早い順）', '日付／種類／店名／品目／金額／レシート番号／備考／写真'];
  const dated = list.filter((r) => /^\d{4}-\d{2}-\d{2}$/.test(String(r.date || '')));
  const undated = list.filter((r) => !/^\d{4}-\d{2}-\d{2}$/.test(String(r.date || '')));
  const months = [...new Set(dated.map((r) => r.date.slice(0, 7)))].sort();
  for (const m of months) {
    const rows = dated.filter((r) => r.date.startsWith(m));
    lines.push('', '■ ' + m);
    for (const r of rows) lines.push(lineOf(r));
    lines.push(subtotalLine(m, rows));
  }
  if (undated.length) {
    lines.push('', '■ 購入日なし');
    for (const r of undated) lines.push(lineOf(r));
    lines.push(subtotalLine('購入日なし', undated));
  }
  if (!list.length) lines.push('', '（該当するレシートはありません）');
  lines.push('', subtotalLine('全体', list).replace('全体 小計', '全体合計'));
  return lines.join('\n');
}
/* レシートの画像ファイル名一覧。旧形式（単一 imageFile）も読めるようにする */
function receiptImageFiles(r) {
  if (!r) return [];
  const list = [...(Array.isArray(r.imageFiles) ? r.imageFiles : []),
    ...(typeof r.imageFile === 'string' && r.imageFile ? [r.imageFile] : [])];
  return [...new Set(list.filter((f) => typeof f === 'string' && /^[A-Za-z0-9._-]+$/.test(f)))].slice(0, RECEIPT_IMAGE_MAX);
}
function deleteReceiptImageFiles(files) {
  for (const f of files || []) {
    if (/^[A-Za-z0-9._-]+$/.test(f)) {
      try { fs.unlinkSync(path.join(RECEIPT_DIR, f)); } catch {}
    }
  }
}
/* リクエストから新規画像（base64 data URL）の配列を取り出す。
   imageDataList（複数）／imageData・data（旧形式・1枚）の両方を受ける */
function receiptImageDataList(b) {
  const list = [];
  if (Array.isArray(b.imageDataList)) list.push(...b.imageDataList);
  if (b.imageData) list.push(b.imageData);
  if (b.data && !b.imageData) list.push(b.data);
  return list.filter((d) => typeof d === 'string' && d);
}
/* レシート画像（base64 data URL・複数）の検証と保存。レシート全体の写真を想定し、
   切り取りはしない。JPEG/PNG/WebP・1枚10MBまで・合計15MBまで。
   全部検証してから書き、失敗したら書いた分を消して何も残さない */
function saveReceiptImages(receiptId, dataList) {
  const decoded = [];
  let total = 0;
  for (const data of dataList) {
    const parsed = parseImageData(data, RECEIPT_IMAGE_MAX_BYTES, true);
    if (!parsed) {
      const declared = /^data:image\/(jpeg|png|webp);base64,/.test(String(data || ''));
      throw Object.assign(new Error(declared ? '画像データが不正か、サイズが大きすぎます（1枚10MBまで）' : 'JPEG/PNG/WebP画像が必要です'), { status: 400 });
    }
    total += parsed.buf.length;
    if (total > RECEIPT_IMAGES_TOTAL_MAX_BYTES) throw Object.assign(new Error('画像の合計サイズが大きすぎます（合計15MBまで）。枚数を減らしてください'), { status: 400 });
    decoded.push(parsed);
  }
  const fnames = [];
  try {
    for (const d of decoded) {
      const fname = `receipt-${String(receiptId).replace(/[^A-Za-z0-9_-]/g, '-')}-${Date.now()}-${crypto.randomBytes(8).toString('hex')}.${d.ext}`;
      fs.writeFileSync(path.join(RECEIPT_DIR, fname), d.buf);
      fnames.push(fname);
    }
  } catch (e) {
    deleteReceiptImageFiles(fnames);
    throw e;
  }
  return fnames;
}
/* レシート入力の検証・正規化。base は既存レコード（新規は null）。
   戻り値 { fields } または { error }。画像の有無は呼び出し側で最終判定する */
function parsePurchaseReceiptBody(b, base) {
  const pick = (key, cur) => (b[key] !== undefined ? b[key] : cur);
  const categoryRaw = pick('category', base ? base.category : 'purchase');
  if (!RECEIPT_CATEGORIES[categoryRaw]) return { error: '区分は仕入・備品・送料のいずれかを選んでください' };
  const category = categoryRaw;
  /* §206 経費科目：空欄は自動振り分け。仕入には付けない */
  const expenseAccountRaw = String(pick('expenseAccount', base ? base.expenseAccount : '') || '').trim();
  if (expenseAccountRaw && !EXPENSE_ACCOUNTS.includes(expenseAccountRaw))
    return { error: '経費科目の指定が不正です' };
  const expenseAccount = category === 'purchase' ? '' : expenseAccountRaw;
  const item = String(pick('item', base ? base.item : '') || '').trim();
  const number = String(pick('number', base ? base.number : '') || '').trim();
  const store = String(pick('store', base ? base.store : '') || '').trim();
  const date = String(pick('date', base ? base.date : '') || '').trim();
  const memo = String(pick('memo', base ? base.memo : '') || '').trim();
  if (item.length > 200) return { error: '品目・用途が長すぎます（200文字まで）' };
  if (number.length > 100) return { error: 'レシート番号が長すぎます（100文字まで）' };
  if (store.length > 100) return { error: '購入店名が長すぎます（100文字まで）' };
  if (memo.length > 2000) return { error: 'メモが長すぎます（2000文字まで）' };
  if (date && !/^\d{4}-\d{2}-\d{2}$/.test(date)) return { error: '購入日は YYYY-MM-DD 形式で入力してください' };
  if (date) {
    const d = new Date(date + 'T00:00:00Z');
    if (Number.isNaN(d.getTime()) || d.toISOString().slice(0, 10) !== date) return { error: '購入日が正しくありません' };
  }
  let amount = base ? yen(base.amount) : 0;
  if (b.amount !== undefined && b.amount !== '' && b.amount !== null) {
    amount = Number(b.amount);
    if (!Number.isInteger(amount) || amount < 0 || amount > 999999999) return { error: '購入金額は0以上の整数で入力してください' };
  } else if (b.amount === '' || b.amount === null) amount = 0;
  let productIds = base ? [...(base.productIds || [])] : [];
  if (b.productIds !== undefined) {
    if (!Array.isArray(b.productIds)) return { error: '紐付ける商品の指定が不正です' };
    productIds = [...new Set(b.productIds.map((id) => String(id)))];
    for (const id of productIds) {
      if (!db.products.some((p) => p.id === id)) return { error: '紐付ける商品が見つかりません' };
    }
  }
  // 備品・送料レシートは商品に紐付けない（仕入から変えた場合も紐付けを外す）
  if (category !== 'purchase') productIds = [];
  let orderIds = base ? [...(base.orderIds || [])] : [];
  if (b.orderIds !== undefined) {
    if (!Array.isArray(b.orderIds)) return { error: '紐付ける注文の指定が不正です' };
    orderIds = [...new Set(b.orderIds.map((id) => String(id)))];
    for (const id of orderIds) {
      const o = db.orders.find((x) => x.id === id);
      if (!o) return { error: '紐付ける注文が見つかりません' };
      if (o.channel === 'store') return { error: '店頭販売には送料レシートを紐付けられません' };
    }
  }
  // 注文に紐付けられるのは送料レシートだけ（区分を変えた場合は紐付けを外す）
  if (category !== 'shipping') orderIds = [];
  return { fields: { category, expenseAccount, item, number, store, date, amount, memo, productIds, orderIds } };
}
/* ---- 追加請求（注文への追加分請求。例：配送方法変更に伴う送料差額720円） ----
   注文とは別レコード（db.additionalCharges）で持ち、注文の total 自体は変えない。
   金額は税込として入力された額をそのまま請求する。支払いは Stripe Checkout
   （既存の保存済みキー）か、店舗が入金確認して手動で支払い済みにする。
   作成時に注文紐付けの店舗メッセージを自動送信し、お客様は注文詳細
   （マイページ／注文番号＋電話番号）から支払える。公開APIには一切出さない */
const ADDITIONAL_CHARGE_MIN = 50; // Stripeの最低決済額（円）に合わせる
const ADDITIONAL_CHARGE_MAX = 999999;
const ADDITIONAL_CHARGE_REASON_MAX = 200;
function ensureAdditionalCharges() {
  if (!Array.isArray(db.additionalCharges)) db.additionalCharges = [];
  if (!Number.isInteger(db.settings.additionalChargeSeq) || db.settings.additionalChargeSeq < 0) db.settings.additionalChargeSeq = 0;
  return db.additionalCharges;
}
const additionalChargesOfOrder = (orderId) =>
  ensureAdditionalCharges().filter((c) => c.orderId === orderId)
    .sort((a, b) => String(a.createdAt).localeCompare(String(b.createdAt)));
const additionalChargePaidTotal = (orderId) =>
  additionalChargesOfOrder(orderId).filter((c) => c.status === 'paid').reduce((sum, c) => sum + yen(c.amount), 0);
const additionalChargeUnpaidTotal = (orderId) =>
  additionalChargesOfOrder(orderId).filter((c) => c.status === 'unpaid').reduce((sum, c) => sum + yen(c.amount), 0);
/* お客様向け表現：StripeセッションID等の内部情報は含めない */
function additionalChargeCustomerView(c) {
  return {
    id: c.id, number: c.number || '', orderNumber: c.orderNumber || '',
    amount: yen(c.amount), reason: c.reason || '', status: c.status,
    createdAt: c.createdAt, paidAt: c.paidAt || null, cancelledAt: c.cancelledAt || null,
    payMethod: c.payMethod || null,
    payProvider: c.payProvider || null,
    pointsGranted: Number(c.pointsGranted) > 0 && !c.pointsGrantRevokedAt ? Number(c.pointsGranted) : 0,
  };
}
/* 店舗管理向け表現：Stripeの決済IDを含む（管理APIでのみ使う） */
function additionalChargeAdminView(c) {
  return {
    ...additionalChargeCustomerView(c),
    memberId: c.memberId || null,
    stripeSessionId: c.stripeSessionId || null,
    stripePaymentIntentId: c.stripePaymentIntentId || null,
    squareOrderId: c.squareOrderId || null,
    squarePaymentId: c.squarePaymentId || null,
    messageThreadId: c.messageThreadId || null,
  };
}
/* 注文表現へ追加請求一覧と合計を付ける（注文合計＋追加請求を分けて表示できるように） */
function attachAdditionalCharges(view, o, admin) {
  const charges = additionalChargesOfOrder(o.id);
  view.additionalCharges = charges.map((c) => (admin ? additionalChargeAdminView(c) : additionalChargeCustomerView(c)));
  view.additionalChargesPaidTotal = additionalChargePaidTotal(o.id);
  view.additionalChargesUnpaidTotal = additionalChargeUnpaidTotal(o.id);
  view.grandTotal = yen(o.total) + view.additionalChargesPaidTotal; // 注文合計＋支払い済み追加請求
  return view;
}
/* 注文紐付けの店舗メッセージを送る（追加請求の作成・取消・入金確認の案内用）。
   送信できない注文（退会済み・電話番号なしのゲスト等）では null を返す */
function sendOrderShopMessage(order, subject, body) {
  const member = order.memberId ? db.members.find((x) => x.id === order.memberId) : null;
  if (order.memberWithdrawn || (member && member.withdrawn)) return null;
  const name = member ? member.name : String((order.customer && order.customer.name) || '');
  const phone = member ? member.phone : String((order.customer && order.customer.phone) || '');
  const email = member ? member.email : String((order.customer && order.customer.email) || '');
  if (!member && !phone) return null;
  // 注文番号ごとにスレッドは1つ：既にその注文のスレッドがあれば新規作成せず追記する
  // （追加請求・強制キャンセルの自動メッセージも同じスレッドに入る。メールは
  // 呼び出し側の専用イベントで1通だけ送るため、ここではメールを送らない）
  const existing = findOrderThread(order.id);
  if (existing) {
    appendAdminMessage(existing, body);
    if (!existing.memberId && member) existing.memberId = member.id;
    if (!existing.name && name) existing.name = name;
    if (!existing.phone && phone) existing.phone = phone;
    if (!existing.email && email) existing.email = email;
    if (!existing.orderNumber) existing.orderNumber = order.number;
    return existing;
  }
  const now = new Date().toISOString();
  const t = {
    id: uid(), number: null, kind: 'shop',
    memberId: member ? member.id : null,
    orderId: order.id, orderNumber: order.number,
    name, email, phone,
    subject: subject || `注文 ${order.number} について`,
    status: '対応中',
    messages: [{ from: 'admin', body, at: now }],
    adminUnread: false, customerUnread: true, withdrawn: false, mergedNumbers: [],
    createdAt: now, updatedAt: now,
  };
  ensureInquiries().push(t);
  return t;
}
/* 強制キャンセルした注文に紐づくメッセージスレッドを全て「完了」にする。
   キャンセル通知の新規スレッドだけでなく、以前からその注文に紐づいていた
   スレッドも含める（対応中・未対応のまま残さない）。未読フラグは変えないため、
   お客様側ではキャンセル通知が未読として表示され、開くと既読になる。
   完了後に本人から返信が来たら、従来どおり対応中へ再オープンする。
   手動キャンセルでは呼ばない（店舗が対応を続ける場合があるため従来どおり） */
function completeOrderMessageThreads(order) {
  if (!order) return 0;
  let count = 0;
  for (const t of ensureInquiries()) {
    if (t.orderId === order.id && t.status !== '完了') { t.status = '完了'; count += 1; }
  }
  return count;
}
/* お客様向けの注文表現（StripeセッションIDなど内部情報は含めない） */
function orderPublic(o) {
  const c = { ...o };
  delete c.stripeSessionId;
  delete c.stripePaymentIntentId;
  delete c.stripeRefundId;
  delete c.squarePaymentLinkId;
  delete c.squareOrderId;
  delete c.squarePaymentId;
  delete c.squarePaymentLinkUrl;
  delete c.squareRefundId;
  delete c.memberId; // 会員内部IDはお客様側に出さない
  delete c.refundError; // 返金失敗の詳細は店舗管理向け（お客様には要返金の有無だけ出す）
  delete c.packedAt; // 梱包済みは管理画面だけの作業メモ（マイページ・注文照会・公開APIには出さない）
  delete c.receiptName; // §215 領収書の宛名は管理画面と領収書だけ
  delete c.salesRecordPrintedAt;
  enrichOrderPackDetails(c,false); // 福袋・オリパの中身明細（還元率・割当中身は店側だけ）
  delete c.pointEntryId; delete c.pointsUsedEntryId;
  delete c.registerHandler; /* §204 レジ担当は管理画面とレシートだけ */ // ポイント台帳の内部IDはお客様に出さない
  delete c.shippingReceipts; delete c.shippingReceiptsTotal; // 送料レシートも管理画面だけ
  c.paymentDeadlineAt = paymentDeadlineAt(o); // 未払い注文の支払い期限（対象外は null）
  return attachAdditionalCharges(c, o, false);
}
/* 店舗管理向けの注文表現（Stripeの決済ID・返金IDを含む。管理APIでのみ使う） */
function orderAdminView(o, actor) {
  const c = { ...o };
  enrichOrderPackDetails(c,true); // 福袋・オリパの中身明細＋還元率（店側だけ）
  delete c.stripeSessionId;
  delete c.squarePaymentLinkId;
  delete c.squarePaymentLinkUrl;
  c.paymentDeadlineAt = paymentDeadlineAt(o);
  // 紐付いた送料レシート（レシート保管権限のあるスタッフ／オーナーだけ。
  // 注文対応・レジ権限だけのスタッフへ発送実費・レシート内容を出さない）
  const srs = (o.channel === 'store' || !actorHasPerm(actor, 'receipts')) ? [] : shippingReceiptsOfOrder(o.id);
  c.shippingReceipts = srs.map(shippingReceiptSummary);
  c.shippingReceiptsTotal = srs.reduce((sum, r) => sum + yen(r.amount), 0);
  return attachAdditionalCharges(c, o, true);
}
/* 注文へのアクセス権チェック：会員本人（トークン）か、注文番号＋電話番号の一致で認める */
function findCustomerOrder(req, number, phone) {
  const o = db.orders.find((x) => x.number === String(number || '').trim());
  if (!o) return null;
  const s = getSession(req, 'member');
  if (s && o.memberId && o.memberId === s.ownerId) return o;
  if (phone !== undefined && String(phone || '').trim() && o.customer.phone === String(phone).trim()) return o;
  return null;
}

/* ---- お問い合わせ・メッセージ（サイト内完結。メールは送信しない） ----
   お客様→店舗のお問い合わせ（kind='inquiry'・受付番号 TO-000001…）と、
   店舗→お客様のメッセージ（kind='shop'・会員詳細／注文詳細から送信。注文紐付け任意）を
   同じスレッド形式（db.inquiries）で扱う。買取サイトのお問い合わせと同じ考え方。
   返信はサイト内だけに表示され、メールは送らない（お客様がサイトを見た時に表示される）。
   公開APIには一切出さず、読めるのは本人（会員ログイン／受付番号＋電話番号／
   注文番号＋電話番号）と店舗管理だけ。未読はスレッド単位のフラグで持ち、
   スレッドを開いたときに既読にする。ステータスは未対応／対応中／完了で、
   完了後に本人から返信が来たら対応中へ再オープンする */
const INQUIRY_LIMITS = { name: 100, phone: 30, email: 254, subject: 100, body: 3000 };
function ensureInquiries() {
  if (!Array.isArray(db.inquiries)) db.inquiries = [];
  if (!Number.isInteger(db.settings.inquirySeq) || db.settings.inquirySeq < 0) db.settings.inquirySeq = 0;
  return db.inquiries;
}
/* 電話番号の比較用正規化：数字だけを取り出す（ハイフン・空白の有無で照合が外れないように） */
const phoneDigits = (v) => String(v || '').replace(/\D/g, '');
function phoneMatches(a, b) {
  const da = phoneDigits(a); const dbDigits = phoneDigits(b);
  return !!da && da === dbDigits;
}
/* ---- 注文番号ごとのメッセージ統合 ----
   ルール：注文に紐づくやり取り（お問い合わせ・注文詳細／会員詳細からの店舗
   メッセージ・追加請求／強制キャンセルの自動メッセージ）は注文番号ごとに1つの
   スレッドにまとめる。注文紐付けのない会員宛て一般メッセージ（店舗発信）も
   会員ごとに1つ。注文紐付けのないお客様発のお問い合わせは1件ごとに分ける */
function findOrderThread(orderId) {
  if (!orderId) return null;
  return ensureInquiries().find((t) => t.orderId === orderId) || null;
}
function findMemberGeneralThread(memberId) {
  if (!memberId) return null;
  return ensureInquiries().find((t) => t.memberId === memberId && !t.orderId && t.kind === 'shop') || null;
}
/* 店舗メッセージを既存スレッドへ追記する（保存・メール送信は呼び出し側） */
function appendAdminMessage(t, body) {
  const now = new Date().toISOString();
  t.messages.push({ from: 'admin', body, at: now });
  t.updatedAt = now;
  t.customerUnread = true;
  t.adminUnread = false;
  t.status = '対応中';
  return t;
}
/* 同じ注文（または同じ会員の一般メッセージ）に紐づく重複スレッドを1つに統合する。
   メッセージは時系列に並べ替え、未読はどちらか未読なら残し、ステータスは未読の
   お客様メッセージがあれば未対応、無ければ最新スレッドのものを採る。
   統合で消える受付番号は mergedNumbers に残し、照会でも開けるようにする。
   追加請求の messageThreadId は統合先へ付け替える。退会で匿名化された分は
   連絡先を復活させない */
function mergeDuplicateThreads() {
  if (!Array.isArray(db.inquiries)) return 0;
  const groups = new Map();
  for (const t of db.inquiries) {
    const key = t.orderId ? 'order:' + t.orderId
      : (t.memberId && t.kind === 'shop' ? 'member-general:' + t.memberId : null);
    if (!key) continue;
    if (!groups.has(key)) groups.set(key, []);
    groups.get(key).push(t);
  }
  let merged = 0;
  const removed = new Map(); // 消えるスレッドID -> 統合先スレッドID
  for (const [key, list] of groups) {
    if (list.length < 2) continue;
    const byCreated = [...list].sort((a, b) =>
      String(a.createdAt).localeCompare(String(b.createdAt)) || String(a.id).localeCompare(String(b.id)));
    const base = byCreated[0];
    const byUpdated = [...list].sort((a, b) => String(b.updatedAt).localeCompare(String(a.updatedAt)));
    const latest = byUpdated[0];
    const all = [];
    for (const t of byCreated) for (const mm of (t.messages || [])) all.push(mm);
    base.messages = all.map((mm, i) => ({ mm, i }))
      .sort((a, b) => String(a.mm.at).localeCompare(String(b.mm.at)) || a.i - b.i)
      .map((x) => x.mm);
    const numbers = [];
    for (const t of byCreated) {
      if (t.number && !numbers.includes(t.number)) numbers.push(t.number);
      for (const n of (t.mergedNumbers || [])) if (!numbers.includes(n)) numbers.push(n);
    }
    base.number = numbers.length ? numbers[0] : (base.number || null);
    base.mergedNumbers = numbers.slice(1);
    if (list.some((t) => t.kind === 'inquiry')) base.kind = 'inquiry';
    if (!base.memberId) base.memberId = (list.find((t) => t.memberId) || {}).memberId || null;
    if (!base.orderNumber) base.orderNumber = (list.find((t) => t.orderNumber) || {}).orderNumber || '';
    base.withdrawn = list.some((t) => t.withdrawn);
    if (base.withdrawn) {
      base.name = WITHDRAWN_NAME; base.email = ''; base.phone = ''; base.customerUnread = false;
    } else {
      for (const f of ['name', 'email', 'phone']) {
        const v = byUpdated.map((t) => t[f]).find((x) => x);
        if (v) base[f] = v;
      }
    }
    base.subject = key.startsWith('order:') && base.orderNumber
      ? `注文 ${base.orderNumber} について`
      : (byCreated.map((t) => t.subject).find((x) => x) || base.subject || '');
    base.adminUnread = list.some((t) => t.adminUnread);
    if (!base.withdrawn) base.customerUnread = list.some((t) => t.customerUnread);
    base.status = base.adminUnread ? '未対応' : latest.status;
    base.updatedAt = latest.updatedAt;
    for (const t of list) if (t !== base) { removed.set(t.id, base.id); merged += 1; }
  }
  if (!removed.size) return 0;
  db.inquiries = db.inquiries.filter((t) => !removed.has(t.id));
  if (Array.isArray(db.additionalCharges)) {
    for (const c of db.additionalCharges) {
      if (c.messageThreadId && removed.has(c.messageThreadId)) c.messageThreadId = removed.get(c.messageThreadId);
    }
  }
  return merged;
}
/* お客様向け表現：会員ID・連絡先など本人確認に使った情報は返さない */
function inquiryCustomerView(t) {
  return {
    id: t.id, number: t.number || null, kind: t.kind === 'shop' ? 'shop' : 'inquiry',
    subject: t.subject || '', status: t.status,
    orderNumber: t.orderNumber || '',
    messages: (t.messages || []).map((mm) => ({ from: mm.from, body: mm.body, at: mm.at })),
    customerUnread: !!t.customerUnread, hasNewReply: !!t.customerUnread,
    createdAt: t.createdAt, updatedAt: t.updatedAt,
  };
}
/* 店舗管理向け表現：連絡先・会員／注文の紐付けを含む（管理APIでのみ使う） */
function inquiryAdminView(t) {
  const member = t.memberId ? db.members.find((m) => m.id === t.memberId) : null;
  return {
    ...inquiryCustomerView(t),
    memberId: t.memberId || null,
    memberNumber: member ? (member.memberNumber || '') : '',
    memberWithdrawn: !!(t.withdrawn || (member && member.withdrawn)),
    orderId: t.orderId || null,
    mergedNumbers: Array.isArray(t.mergedNumbers) ? t.mergedNumbers : [],
    name: t.name || '', email: t.email || '', phone: t.phone || '',
    adminUnread: !!t.adminUnread, hasNewMessage: !!t.adminUnread,
  };
}
function inquirySummary(t, admin) {
  const v = admin ? inquiryAdminView(t) : inquiryCustomerView(t);
  const last = (t.messages || [])[t.messages.length - 1];
  delete v.messages;
  return { ...v, lastFrom: last ? last.from : null, lastMessage: last ? String(last.body).slice(0, 80) : '' };
}
const inquiryAdminUnreadCount = () => ensureInquiries().filter((t) => t.adminUnread).length;
const inquiryCustomerUnreadCount = (memberId) =>
  ensureInquiries().filter((t) => t.memberId === memberId && t.customerUnread).length;
/* 受付番号＋電話番号で本人のお問い合わせスレッドを引く。
   どちらかが空の照会は受け付けない（退会で匿名化されたスレッドが番号だけで引けるのを防ぐ） */
function findInquiryByNumberPhone(number, phone) {
  const num = String(number || '').trim();
  if (!num || !String(phone || '').trim()) return null;
  return ensureInquiries().find((t) => (t.number === num || (t.mergedNumbers || []).includes(num)) && phoneMatches(t.phone, phone)) || null;
}
/* 入力検証：長さ上限とメール形式。エラー文字列か null を返す */
function validateInquiryFields(f) {
  if (f.name !== undefined && f.name.length > INQUIRY_LIMITS.name) return `お名前は${INQUIRY_LIMITS.name}文字以内で入力してください`;
  if (f.phone !== undefined && f.phone.length > INQUIRY_LIMITS.phone) return `電話番号は${INQUIRY_LIMITS.phone}文字以内で入力してください`;
  if (f.email) {
    if (f.email.length > INQUIRY_LIMITS.email || !/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(f.email)) return 'メールアドレスの形式が正しくありません';
  }
  if (f.subject !== undefined && f.subject.length > INQUIRY_LIMITS.subject) return `件名は${INQUIRY_LIMITS.subject}文字以内で入力してください`;
  if (f.body !== undefined && f.body.length > INQUIRY_LIMITS.body) return `本文は${INQUIRY_LIMITS.body}文字以内で入力してください`;
  return null;
}
const inquiryBodyOf = (b) => String(b.body !== undefined ? b.body : (b.message || '')).trim();
/* 本人がメッセージを追加したときの共通処理：管理側を未読にし、完了済みなら再オープンする */
function customerPostedInquiry(t, body) {
  const now = new Date().toISOString();
  t.messages.push({ from: 'customer', body, at: now });
  t.updatedAt = now;
  t.adminUnread = true;
  t.customerUnread = false;
  if (t.status === '完了') t.status = '対応中'; // 完了したスレッドへの返信は再オープン
  saveDB();
}
/* 店舗がメッセージを追加したときの共通処理：お客様側を未読にし、対応中にする */
function adminPostedInquiry(t, body) {
  const now = new Date().toISOString();
  t.messages.push({ from: 'admin', body, at: now });
  t.updatedAt = now;
  t.customerUnread = true;
  t.adminUnread = false;
  t.status = '対応中';
  saveDB();
}
/* ゲストのお問い合わせ作成のレート制限（IPごと・10分で10件まで。メモリ上のみ）。
   会員ログイン中の作成は対象外。総当たり・スパム投稿から守る */
const inquiryCreateRate = new Map();
function inquiryCreateRateLimited(req) {
  const fwd = String(req.headers['x-forwarded-for'] || '').split(',')[0].trim();
  const ip = fwd || String((req.socket && req.socket.remoteAddress) || 'unknown');
  const now = Date.now();
  let e = inquiryCreateRate.get(ip);
  if (!e || now - e.windowStart >= 10 * 60 * 1000) { e = { windowStart: now, count: 0 }; inquiryCreateRate.set(ip, e); }
  e.count += 1;
  if (inquiryCreateRate.size > 10000) inquiryCreateRate.clear();
  return e.count > 10;
}

/* ---- オークション ---- */
/* 現在価格：入札があれば最高入札額（bids は金額の昇順に積まれる）、無ければ開始価格 */
function auctionCurrentPrice(a) {
  return a.bids && a.bids.length ? yen(a.bids[a.bids.length - 1].amount) : yen(a.startPrice);
}
function auctionTopBid(a) {
  return a.bids && a.bids.length ? a.bids[a.bids.length - 1] : null;
}
/* 落札分の購入期限（確定から7日。旧データで未記録なら確定日時から補う） */
function auctionPrizeExpiresAt(a) {
  if (a.prizeExpiresAt) return a.prizeExpiresAt;
  if (a.finalizedAt && a.winnerId) return new Date(new Date(a.finalizedAt).getTime() + 7 * 24 * 60 * 60 * 1000).toISOString();
  return null;
}
/* 落札分の有効な注文（キャンセル済みは除く。キャンセル後は期限内なら再手続きできる） */
function auctionActiveOrder(a) {
  if (!a.orderId) return null;
  const o = db.orders.find((x) => x.id === a.orderId);
  return o && o.status !== 'キャンセル' ? o : null;
}
/* 購入期限切れ：落札したが有効な注文が無いまま期限を過ぎた状態（§167） */
function auctionPrizeExpired(a) {
  if (!a.finalizedAt || !a.winnerId || auctionActiveOrder(a)) return false;
  const exp = auctionPrizeExpiresAt(a);
  return !!exp && Date.now() >= new Date(exp).getTime();
}
/* ステータスは時刻と確定フラグから導出する（DBには状態を持たない） */
function auctionStatus(a) {
  if (a.finalizedAt) return auctionActiveOrder(a) ? '手続き完了' : (auctionPrizeExpired(a) ? '期限切れ' : (a.winnerId ? '落札' : '終了'));
  const now = Date.now();
  if (now < new Date(a.startsAt).getTime()) return '開催前';
  if (now < new Date(a.endsAt).getTime()) return '開催中';
  return '終了';
}
/* 終了時刻を過ぎたオークションを確定する（遅延確定方式：読み込まれるタイミングで呼ぶ）。
   落札者がいれば、その会員専用の非公開商品（落札分）を作成して購入手続きに進めるようにする */
function finalizeAuction(a) {
  if (a.finalizedAt) return false;
  if (Date.now() < new Date(a.endsAt).getTime()) return false;
  a.finalizedAt = new Date().toISOString();
  const top = auctionTopBid(a);
  a.winnerId = top ? top.memberId : null;
  if (top) {
    const prod = {
      id: uid(), name: a.title + '（落札分）', category: '', price: yen(top.amount), salePrice: null, stock: 1,
      condition: '', description: a.description || '', newBadge: false, noSmallDelivery: true, parcelSize: '60', active: true, // 落札分は60サイズが初期値（商品編集で変更可）
      // 落札時点の全体設定を明示的に固定する（後で全体設定を変えても落札分の商品価格の税区分は変わらない）
      taxMode: taxModeOf(db.settings.taxMode),
      maxQtyPerOrder: 0, maxQtyPerMember: 0, minRank: '', smallDeliveryQtyThreshold: 0, // 落札分の購入手続きに個数・ランク制限は付けない（小型配送の個数しきい値も付けない。全体の合計点数しきい値のみ通常どおり適用）
      packingFeeMode: '', packingFee: 0, // 梱包料金は配送方法の設定に従う（通常注文と同じ計算）
      allowedDeliveryMethodIds: null, // 落札分の購入手続きに配送方法の制限は付けない（商品編集で変更可）
      image: imageUrlOrEmpty(a.image), createdAt: new Date().toISOString(),
      barcode: nextProductBarcode(), // 商品バーコードは落札分の非公開商品にも発行する（番号の一意性を保つため）
      prizeFor: a.id, prizeWinnerId: top.memberId, // 落札者専用の非公開商品（通常の商品一覧には出さない）
    };
    db.products.push(prod);
    a.prizeProductId = prod.id;
    // 購入期限は確定から7日間（表示用。期限切れの自動処理はしない）
    a.prizeExpiresAt = new Date(Date.now() + 7 * 24 * 60 * 60 * 1000).toISOString();
    emailAuctionWon(a, top); // 落札者へメール（確定は一度だけなので二重送信しない）
  }
  return true;
}
function finalizeAuctions() {
  let changed = false;
  for (const a of db.auctions) if (finalizeAuction(a)) changed = true;
  if (changed) saveDB();
  return changed;
}
/* 入札者名のマスク（先頭1文字＋伏せ字）。お客様向け表現でのみ使う */
function maskName(name) {
  const s = String(name || '');
  return s ? s.charAt(0) + '***' : '';
}
/* ニックネーム検証：任意・前後空白除去・20文字以内・制御文字不可。空文字は未設定 */
function validateNickname(v) {
  if (v === undefined) return { value: undefined };
  const s = String(v == null ? '' : v).trim();
  if (/[\u0000-\u001F\u007F]/.test(s)) return { error: 'ニックネームに使えない文字が含まれています' };
  if ([...s].length > 20) return { error: 'ニックネームは20文字以内で入力してください' };
  return { value: s };
}
/* お客様向け入札者表示名：現在のニックネーム優先、未設定・退会済みは氏名マスク。
   会員レコード自体が無い場合だけ入札時のニックネーム snapshot を使う。実名は出さない */
function bidderDisplayName(bid) {
  if (!bid) return '';
  const m = db.members.find((x) => x.id === bid.memberId);
  if (m) return (!m.withdrawn && m.nickname) ? m.nickname : maskName(m.name || bid.name);
  return bid.nickname || maskName(bid.name);
}

/* ---- ランキング（お客様向け・購入数／購入金額／落札数／落札金額／抽選当選数／ポイント獲得数） ----
   集計は保存済みレコードからその都度計算する（ランキング専用の保存データは持たない。
   新しく保存するのは会員の非表示設定 rankingHidden と店舗設定 rankingEnabled だけ）。
   共通：会員のみ（ゲスト注文・退会済み会員・削除済み会員は除く）。表示名はオークションと同じ
   （ニックネーム優先、未設定は氏名マスク）。全期間／今月（日本時間の当月）を切り替えられる。
   同点は同順位（1位・2位・2位・4位方式）。同点内の並びは、その値に到達した日時が早い順。
   上位20件まで表示し、20件目と同点でも21件目以降は表示しない（自分の順位は別に表示する）。
   非表示設定の会員は公開一覧から除くが、本人には「非表示の自分を含めた場合」の順位・値を返す
   （他の非表示会員は順位計算にも入れないため、表示中の会員の順位は公開一覧と一致する）。
   種別ごとの定義：
   - 購入数：支払い済み（paid）かつキャンセル以外の注文件数（オンライン・店頭POS共通。
     落札分・当選分の購入注文も通常の購入として数える。追加請求は数えない）。
     日付は支払い日時（paidAt、無い旧注文は注文日時）。
   - 購入金額：上記注文の商品代金として実際に支払った額。明細小計からポイント利用分を引き、
     税別明細分の消費税を加えた額（ポイント付与対象額 pointsEarnBase と同じ考え方を明細から再計算）。
     送料・梱包料金・追加請求は含めない。ポイント限定商品（単価0円）は0円。
   - オークション落札数／落札金額：落札が確定し、落札分の注文が支払い済み（キャンセル以外）に
     なったものだけを数える（未払い・キャンセル・注文削除は除く）。金額は落札額（最高入札額）合計で、
     同梱した他商品・送料・梱包料金・ポイント利用による値引きは含めない／差し引かない。
     日付は落札分注文の支払い日時（paidAt、無ければ注文日時）。
   - 抽選当選数：当選（繰り上げ当選含む）のうち、購入手続き済み（当選分を含むキャンセル以外の
     注文がある）ものだけを数える。辞退・期限切れ・補欠・落選・中止した抽選は除く。
     未払いでも注文があれば手続き済みとして数え、キャンセルされれば外れる。日付は注文日時。
   - ポイント獲得数：ポイント台帳の付与（type=grant、正の値）の合計から、付与取消
     （type=adjust・負の値でメモが「ポイント付与取消」／「店頭販売取消」で始まる分）を差し引いた額。
     取消は取消した月の集計から差し引く（合計は0未満にしない）。ポイント利用・返還・手動調整・
     残高繰越・退会失効・買取サイト連携で入ったポイント（linkOrigin付き）は含めない。
     日付は台帳の記録日時。
   複製用リセットで引き継いだランク繰越（rankCarryCount/rankCarryAmount）は含めない
   （繰越はランク判定専用。消えた注文の分でランキングを水増ししない）。
   公開APIは順位・表示名・値だけを返し、メール・実名・会員ID・会員番号は決して含めない */
const RANKING_TYPES = {
  purchaseCount: { label: '購入数', unit: '回' },
  purchaseAmount: { label: '購入金額', unit: '円' },
  auctionCount: { label: 'オークション落札数', unit: '回' },
  auctionAmount: { label: 'オークション落札金額', unit: '円' },
  lotteryWins: { label: '抽選当選数', unit: '回' },
  pointsEarned: { label: 'ポイント獲得数', unit: 'pt' },
};
function rankingEnabled() { return !db || !db.settings || db.settings.rankingEnabled !== false; }
function headerDisplay() { const v = db && db.settings && db.settings.headerDisplay; return ['logo', 'logoName', 'name'].includes(v) ? v : 'logo'; }
function rankingJstMonth(iso) {
  const t = Date.parse(iso || '');
  return Number.isFinite(t) ? new Date(t + 9 * 60 * 60 * 1000).toISOString().slice(0, 7) : null;
}
function rankingCurrentMonth() {
  return new Date(Date.now() + 9 * 60 * 60 * 1000).toISOString().slice(0, 7);
}
/* 注文の商品代金として実際に支払った額（ポイント利用後・税別明細分の消費税込み。
   送料・梱包料金・追加請求は含めない）。注文確定時の pointsEarnBase と同じ計算を
   明細スナップショットから再計算するため、旧注文・店頭販売でも同じ定義で数えられる */
function orderMerchandisePaid(o) {
  const items = Array.isArray(o.items) ? o.items : [];
  if (!items.length) return Math.max(0, yen(o.subtotal) - Math.max(0, parseInt(o.pointsUsed, 10) || 0));
  const subtotal = items.reduce((sum, it) => sum + yen(it.unitPrice) * (parseInt(it.qty, 10) || 0), 0);
  const exclBase = items.reduce((sum, it) => sum
    + ((it.taxMode ? it.taxMode === 'excl' : o.taxMode === 'excl') ? yen(it.unitPrice) * (parseInt(it.qty, 10) || 0) : 0), 0);
  const pointsUsed = Math.min(subtotal, Math.max(0, parseInt(o.pointsUsed, 10) || 0));
  const pointsOnExcl = subtotal > 0 ? Math.round(pointsUsed * exclBase / subtotal) : 0;
  const discountedExcl = Math.max(0, exclBase - pointsOnExcl);
  const discountedIncl = Math.max(0, (subtotal - exclBase) - (pointsUsed - pointsOnExcl));
  return discountedIncl + discountedExcl + Math.floor(discountedExcl / 10);
}
function rankingResult(type, period, selfMember) {
  const membersById = new Map(db.members.filter((m) => m && !m.withdrawn).map((m) => [m.id, m]));
  const currentMonth = rankingCurrentMonth();
  const totals = new Map(); // memberId -> { member, value, achievedAtMs }
  const addEvent = (memberId, delta, atIso, countsForAchievement = true) => {
    const member = memberId ? membersById.get(memberId) : null;
    if (!member || !delta) return;
    if (period === 'month' && rankingJstMonth(atIso) !== currentMonth) return;
    let e = totals.get(member.id);
    if (!e) { e = { member, value: 0, achievedAtMs: null }; totals.set(member.id, e); }
    e.value += delta;
    if (countsForAchievement && delta > 0) {
      const t = Date.parse(atIso || '');
      if (Number.isFinite(t) && (e.achievedAtMs === null || t > e.achievedAtMs)) e.achievedAtMs = t;
    }
  };
  if (type === 'purchaseCount' || type === 'purchaseAmount') {
    for (const o of db.orders) {
      if (!o.memberId || !o.paid || o.status === 'キャンセル') continue;
      addEvent(o.memberId, type === 'purchaseCount' ? 1 : orderMerchandisePaid(o), o.paidAt || o.createdAt);
    }
  } else if (type === 'auctionCount' || type === 'auctionAmount') {
    for (const a of db.auctions || []) {
      if (!a.finalizedAt || !a.winnerId || !a.orderId) continue;
      const order = db.orders.find((o) => o.id === a.orderId);
      if (!order || !order.paid || order.status === 'キャンセル' || order.memberId !== a.winnerId) continue;
      const top = auctionTopBid(a);
      if (!top || top.memberId !== a.winnerId) continue;
      addEvent(a.winnerId, type === 'auctionCount' ? 1 : yen(top.amount), order.paidAt || order.createdAt);
    }
  } else if (type === 'lotteryWins') {
    for (const l of ensureLotteries()) {
      if (l.cancelledAt) continue;
      for (const e of l.entries || []) {
        if (e.status !== 'winner') continue;
        const order = lotteryEntryOrder(e);
        if (!order || order.memberId !== e.memberId) continue;
        addEvent(e.memberId, 1, order.createdAt);
      }
    }
  } else if (type === 'pointsEarned') {
    for (const e of db.pointLedger || []) {
      if (!e.memberId || e.linkOrigin) continue;
      const points = Number(e.points) || 0;
      if (e.type === 'grant' && points > 0) addEvent(e.memberId, points, e.createdAt);
      else if (e.type === 'adjust' && points < 0
        && (/^ポイント付与取消/.test(String(e.memo || '')) || /^店頭販売取消/.test(String(e.memo || '')))) {
        addEvent(e.memberId, points, e.createdAt, false); // 取消は差し引くが到達日時には数えない
      }
    }
  }
  const sorted = [...totals.values()]
    .map((e) => ({ ...e, value: Math.max(0, e.value) }))
    .filter((e) => e.value > 0)
    .sort((a, b) => (b.value - a.value)
      || ((a.achievedAtMs === null ? Infinity : a.achievedAtMs) - (b.achievedAtMs === null ? Infinity : b.achievedAtMs))
      || String(a.member.id).localeCompare(String(b.member.id)));
  const publicList = sorted.filter((e) => !e.member.rankingHidden);
  const entries = [];
  publicList.slice(0, 20).forEach((e, i) => {
    const rank = i > 0 && e.value === publicList[i - 1].value ? entries[i - 1].rank : i + 1;
    entries.push({ rank, displayName: bidderDisplayName({ memberId: e.member.id }), value: e.value });
  });
  let own = null;
  if (selfMember) {
    const mine = sorted.find((e) => e.member.id === selfMember.id);
    const basis = sorted.filter((e) => !e.member.rankingHidden || e.member.id === selfMember.id);
    own = {
      rank: mine ? 1 + basis.filter((e) => e.value > mine.value).length : null,
      displayName: bidderDisplayName({ memberId: selfMember.id }),
      value: mine ? mine.value : 0,
      hidden: !!selfMember.rankingHidden,
    };
  }
  return { entries, own };
}
/* お客様向けのオークション表現（入札者名はマスク済み。会員IDなど内部情報は含めない） */
function auctionPublic(a, detail) {
  const top = auctionTopBid(a);
  const out = {
    id: a.id, title: a.title, description: a.description || '', image: imageUrlOrEmpty(a.image),
    startPrice: yen(a.startPrice), buyNowPrice: yen(a.buyNowPrice), increment: yen(a.increment) || 100,
    startsAt: a.startsAt, endsAt: a.endsAt, status: auctionStatus(a),
    currentPrice: auctionCurrentPrice(a), bidCount: a.bids ? a.bids.length : 0,
    topBidder: top ? bidderDisplayName(top) : null,
    finalizedAt: a.finalizedAt || null,
    winner: a.finalizedAt && a.winnerId ? bidderDisplayName(top && top.memberId === a.winnerId ? top : { memberId: a.winnerId, name: top ? top.name : '', nickname: '' }) : null,
  };
  if (detail) {
    out.bids = [...(a.bids || [])].reverse().map((b) => ({ amount: yen(b.amount), at: b.at, name: bidderDisplayName(b) }));
  }
  return out;
}
/* 入札の実行（通常入札／即決共通）。エラー時は理由文字列、成功時は null を返す。
   呼び出し前に finalizeAuctions() で終了済みを確定しておくこと */
function placeBid(a, m, amount) {
  const now = Date.now();
  if (a.finalizedAt) return 'このオークションは終了しています';
  if (now < new Date(a.startsAt).getTime()) return 'まだ開始していません';
  if (now >= new Date(a.endsAt).getTime()) return 'このオークションは終了しています';
  if (!Number.isInteger(amount) || amount <= 0) return '入札額は整数（円）で入力してください';
  const top = auctionTopBid(a);
  if (top && top.memberId === m.id) return 'あなたが現在の最高額入札者です。追加の入札はできません';
  // 即決価格以上の入札は、即決価格で即落札にする
  if (yen(a.buyNowPrice) > 0 && amount >= yen(a.buyNowPrice)) {
    a.bids.push({ memberId: m.id, name: m.name, nickname: m.nickname || '', amount: yen(a.buyNowPrice), at: new Date().toISOString() });
    a.endsAt = new Date().toISOString();
    finalizeAuction(a); // 落札メールは確定側で送る
    if (top && top.memberId !== m.id) emailAuctionOutbid(a, top, true);
    return null;
  }
  const min = top ? yen(top.amount) + (yen(a.increment) || 100) : yen(a.startPrice);
  if (amount < min) return `入札額は ${min.toLocaleString('ja-JP')} 円以上で入力してください`;
  a.bids.push({ memberId: m.id, name: m.name, nickname: m.nickname || '', amount, at: new Date().toISOString() });
  // 自動延長：終了5分前以内に入札があったら、終了時刻を「今から5分後」に延ばす
  if (new Date(a.endsAt).getTime() - Date.now() < 5 * 60 * 1000) {
    a.endsAt = new Date(Date.now() + 5 * 60 * 1000).toISOString();
  }
  if (top && top.memberId !== m.id) emailAuctionOutbid(a, top, false);
  return null;
}


/* ---- 抽選販売 ----
対象商品に紐付けた抽選と、対象商品なしの単独抽選（タイトル・価格・在庫・画像・
送料サイズを抽選自体に持つ）の両方に対応する。紐付けた場合は受付前・受付中は
対象商品を通常購入できず応募のみで、抽選後は当選者数だけ対象商品の在庫を減らし
残りは通常販売に戻る。単独抽選は通常販売の商品を作らず、当選者専用商品だけを発行する。
送料サイズ（parcelSize）は抽選ごとに選べる（小型／60〜160）。未指定なら対象商品の
サイズ（単独抽選は60サイズ）。当選分はそのサイズで送料計算され、同梱購入時は
他の商品と合算して送料1回分になる。
当選者には当選者専用の非公開商品（prizeFor 付き＝オークション落札分と同じ
扱いで、本人だけ注文でき個数・ランク制限を受けない）を発行する。
期限切れ・辞退では補欠（抽選順の次点）を繰り上げ、補欠がいなければ
対象商品の在庫を1つ戻す。応募者名・メールは公開APIに出さない */
function ensureLotteries() {
if (!Array.isArray(db.lotteries)) db.lotteries = [];
return db.lotteries;
}
function lotteryStatus(l) {
if (l.cancelledAt) return '中止';
if (l.drawnAt) {
const active = (l.entries || []).some((e) => e.status === 'winner' &&!lotteryEntryOrder(e));
return active? '抽選済み': '終了';
}
const now = Date.now();
if (now < new Date(l.startsAt).getTime()) return '受付前';
if (now < new Date(l.endsAt).getTime()) return '受付中';
return '抽選済み'; // 締切直後（processLotteries で確定するまでの表示）
}
function activeLotteryForProduct(productId) {
return ensureLotteries().find((l) => l.productId === productId &&!l.cancelledAt &&!l.drawnAt
&& Date.now() < new Date(l.endsAt).getTime()) || null;
}
function lotteryEntryOrder(e) {
if (!e.prizeProductId) return null;
return db.orders.find((o) => o.status!== 'キャンセル'
&& (o.items || []).some((x) => x.productId === e.prizeProductId)) || null;
}
function lotteryNotify(member, subject, body, sendMail = true) {
if (!member || member.withdrawn) return;
const existing = findMemberGeneralThread(member.id);
if (existing) appendAdminMessage(existing, body);
else {
const now = new Date().toISOString();
ensureInquiries().push({
id: uid(), number: null, kind: 'shop', memberId: member.id, orderId: null, orderNumber: null,
name: member.name, email: member.email, phone: member.phone, subject,
status: '対応中', messages: [{ from: 'admin', body, at: now}],
adminUnread: false, customerUnread: true, withdrawn: false, mergedNumbers: [],
createdAt: now, updatedAt: now,
});
}
const shop = (db.settings && db.settings.shopName) || 'カードショップ';
if (sendMail) queueEmail({ event: 'lotteryResult', to: member.email, subject: '' + subject, text: body});
}
function lotteryParcelSize(l, src) {
const product = src || db.products.find((x) => x.id === l.productId);
return parcelSizeOf(l.parcelSize) || (product ? productParcelSize(product) : '60');
}
function lotteryStockOf(l, prod) {
if (l.productId) return Number((prod || db.products.find((x) => x.id === l.productId) || {}).stock || 0);
return Number.isInteger(l.stock) ? l.stock : Number(l.winnerCount) || 0;
}
function createLotteryPrizeProduct(l, entry) {
const src = db.products.find((x) => x.id === l.productId) || {};
const parcelSize = lotteryParcelSize(l, src.id ? src : null);
const prod = {
id: uid(), name: l.title + '（当選分）', category: src.category || '', price: yen(l.price), salePrice: null, stock: 1,
condition: src.condition || '', description: l.description || src.description || '', newBadge: false,
noSmallDelivery: parcelSize !== 'small', parcelSize, active: true,
taxMode: productTaxModeOf(src.taxMode) || taxModeOf(db.settings.taxMode),
maxQtyPerOrder: 0, maxQtyPerMember: 0, minRank: '', smallDeliveryQtyThreshold: 0,
packingFeeMode: productPackingModeOf(src.packingFeeMode), packingFee: packingFeeOf(src.packingFee, 0),
allowedDeliveryMethodIds: productAllowedMethodIds(src),
pointsOnly: false, requiredPoints: 0,
image: imageUrlOrEmpty(l.image) || imageUrlOrEmpty(src.image), createdAt: new Date().toISOString(),
barcode: nextProductBarcode(),
prizeFor: 'lottery:' + l.id, prizeWinnerId: entry.memberId,
lotteryFor: l.id, lotteryEntryId: entry.id,
};
db.products.push(prod);
entry.prizeProductId = prod.id;
entry.deadlineAt = new Date(Date.now() + (Number(l.purchaseDeadlineHours) || 48) * 60 * 60 * 1000).toISOString();
return prod;
}
function promoteLotteryWaitlist(l) {
const next = (l.entries || []).filter((e) => e.status === 'waitlist')
.sort((a, b) => (a.drawOrder || 0) - (b.drawOrder || 0))[0];
if (!next) {
const prod = db.products.find((x) => x.id === l.productId);
if (prod) adjustVariantStock(prod, '', 1); // 枠が空いた分は通常販売へ戻す（先頭状態へ）
else if (Number.isInteger(l.remainingStock)) l.remainingStock = Math.min(lotteryStockOf(l), l.remainingStock + 1);
return null;
}
next.status = 'winner'; next.promoted = true; next.wonAt = new Date().toISOString();
createLotteryPrizeProduct(l, next);
const member = db.members.find((x) => x.id === next.memberId);
lotteryNotify(member, '抽選繰り上げ当選のお知らせ',
`「${l.title}」の抽選で繰り上げ当選しました。\n購入期限：${new Date(next.deadlineAt).toLocaleString('ja-JP')} まで\nマイページの抽選欄から購入手続きにお進みください。`);
return next;
}
function releaseLotteryWinner(l, entry, newStatus) {
entry.status = newStatus;
if (entry.prizeProductId) {
db.products = db.products.filter((x) => x.id!== entry.prizeProductId);
entry.prizeProductId = null;
}
promoteLotteryWaitlist(l);
}
function drawLottery(l) {
if (l.drawnAt || l.cancelledAt) return false; // 二重抽選防止（冪等）
l.drawnAt = new Date().toISOString();
const entries = (l.entries || []).filter((e) => e.status === 'entered');
// 暗号論的乱数でシャッフル（Fisher-Yates）
for (let i = entries.length - 1; i > 0; i--) {
const j = crypto.randomInt(i + 1);
[entries[i], entries[j]] = [entries[j], entries[i]];
}
const winners = entries.slice(0, Math.min(Number(l.winnerCount) || 0, entries.length));
entries.forEach((e, i) => { e.drawOrder = i + 1;});
winners.forEach((e) => { e.status = 'winner'; e.wonAt = l.drawnAt; createLotteryPrizeProduct(l, e);});
entries.slice(winners.length).forEach((e) => { e.status = 'waitlist';});
// 当選者数だけ対象商品の在庫を減らす（残りは通常販売に戻る）。
// 単独抽選は抽選自体の残り在庫だけを減らす（通常販売の商品は作らない）
const prod = db.products.find((x) => x.id === l.productId);
if (prod) adjustVariantStock(prod, '', -winners.length);
else l.remainingStock = Math.max(0, lotteryStockOf(l) - winners.length);
for (const e of entries) {
const member = db.members.find((x) => x.id === e.memberId);
if (e.status === 'winner') {
lotteryNotify(member, '抽選当選のお知らせ',
`「${l.title}」の抽選に当選しました。\n購入期限：${new Date(e.deadlineAt).toLocaleString('ja-JP')} まで\nマイページの抽選欄から購入手続きにお進みください。期限を過ぎると当選は無効になり、補欠の方へ繰り上がります。`);
} else {
lotteryNotify(member, '抽選結果のお知らせ',
`「${l.title}」の抽選結果は落選でした。ご応募ありがとうございました。当選者の辞退・期限切れがあった場合は、補欠から繰り上げ当選となり、改めてお知らせします。`, false); // 落選はサイト内メッセージのみ（メールは当選・繰り上げのみ）
}
}
return true;
}
/* 締切を過ぎた抽選の確定と、当選者の購入期限切れ処理（遅延実行方式＋定期タイマー） */
function processLotteries() {
let changed = false;
for (const l of ensureLotteries()) {
if (l.cancelledAt) continue;
if (!l.drawnAt && Date.now() >= new Date(l.endsAt).getTime()) {
if (drawLottery(l)) changed = true;
continue;
}
if (l.drawnAt) {
for (const e of [...(l.entries || [])]) {
if (e.status === 'winner' && e.deadlineAt && Date.now() >= new Date(e.deadlineAt).getTime()
&&!lotteryEntryOrder(e)) {
releaseLotteryWinner(l, e, 'expired');
changed = true;
}
}
}
}
if (changed) saveDB();
return changed;
}
function lotteryCombineAllowed(l) { return !l || l.combineAllowed !== false; } // 未設定の旧抽選は同梱可（新規初期値ON）
function lotteryPublic(l) {
const prod = db.products.find((x) => x.id === l.productId);
return {
id: l.id, productId: l.productId || '', standalone: !l.productId, title: l.title, description: l.description || '',
image: imageUrlOrEmpty(l.image) || (prod ? imageUrlOrEmpty(prod.image) : ''), ownImage: imageUrlOrEmpty(l.image), price: yen(l.price),
taxMode: prod? productTaxModeOf(prod.taxMode): '',
stock: lotteryStockOf(l, prod),
remainingStock: l.productId ? null : (Number.isInteger(l.remainingStock) ? l.remainingStock : lotteryStockOf(l)),
parcelSize: lotteryParcelSize(l, prod), parcelSizeSetting: parcelSizeOf(l.parcelSize) || '',
winnerCount: Number(l.winnerCount) || 0,
entryCount: (l.entries || []).filter((e) => e.status!== 'cancelled').length,
startsAt: l.startsAt, endsAt: l.endsAt, drawnAt: l.drawnAt || null,
purchaseDeadlineHours: Number(l.purchaseDeadlineHours) || 48,
minRank: l.minRank || '', status: lotteryStatus(l), combineAllowed: lotteryCombineAllowed(l),
};
}
function lotteryAdmin(l) {
return {
...lotteryPublic(l),
entries: (l.entries || []).map((e) => {
const m = db.members.find((x) => x.id === e.memberId);
return {
id: e.id, memberId: e.memberId, name: m? m.name: '(退会済み)', email: m? m.email: '',
rank: m? rankDisplayName(rankForMember(m.id).tier): '',
status: e.status, enteredAt: e.enteredAt, drawOrder: e.drawOrder || null,
promoted:!!e.promoted, deadlineAt: e.deadlineAt || null,
ordered:!!lotteryEntryOrder(e),
};
}),
};
}
function validateLottery(l, isNew) {
const prod = l.productId ? db.products.find((x) => x.id === l.productId) : null;
if (l.productId && (!prod || prod.prizeFor)) return '対象商品を選択してください';
if (prod && prod.pointsOnly) return 'ポイント限定商品は抽選販売の対象にできません';
if (!String(l.title || '').trim()) return 'タイトルを入力してください';
if (!Number.isInteger(l.price) || l.price < 0) return '価格は0以上の整数で入力してください';
if (l.parcelSize && !parcelSizeOf(l.parcelSize)) return '送料サイズが不正です';
if (!Number.isInteger(l.winnerCount) || l.winnerCount < 1) return '当選人数は1以上の整数で入力してください';
if (!l.productId && (!Number.isInteger(l.stock) || l.stock < 1)) return '在庫は1以上の整数で入力してください';
const stock = lotteryStockOf(l, prod);
if (isNew && l.winnerCount > stock) return `当選人数は在庫（${stock}点）以下にしてください`;
if (!isNew && !l.productId && l.winnerCount > stock) return `当選人数は在庫（${stock}点）以下にしてください`;
if (isNaN(new Date(l.startsAt).getTime()) || isNaN(new Date(l.endsAt).getTime())) return '応募開始・終了日時が不正です';
if (new Date(l.endsAt).getTime() <= new Date(l.startsAt).getTime()) return '応募終了日時は開始日時より後に設定してください';
if (!Number.isInteger(l.purchaseDeadlineHours) || l.purchaseDeadlineHours < 1 || l.purchaseDeadlineHours > 24 * 30) return '購入期限は1〜720時間で入力してください';
if (l.minRank && !rankTiersView().some((t) => t.id === l.minRank)) return '最低ランクが不正です';
if (l.productId) {
const dup = ensureLotteries().find((x) => x.id !== l.id && x.productId === l.productId && !x.cancelledAt && !x.drawnAt);
if (dup) return 'この商品には受付前・受付中の抽選が既にあります';
}
return null;
}

/* ---- Star CloudPRNT（レシート／ラベルプリンター連携） ----
   プリンター（mC-Print3＝receipt／mC-Label3＝label）が設定されたURL
   /cloudprnt/:role/:token を定期的にポーリングし、印刷ジョブを取りに来る方式
   （Star CloudPRNT プロトコル。サーバーからプリンターへ接続はしない）。
   - POST（ポーリング）: {printerMAC,statusCode,...} を受け、ジョブがあれば
     {jobReady:true,mediaTypes:['application/vnd.star.starprnt'],jobToken:ジョブID}、
     無ければ {jobReady:false} を返す
   - GET ?mac=&type=&token=ジョブID: StarPRNT コマンド列を返す（1回だけ。二重取得は410）
   - DELETE ?mac=&code=200%20OK&token=ジョブID: 印刷完了（codeが200始まり）／失敗の確認
   token はURLに含まれる秘密（48桁hex）で、定数時間比較で照合する。
   トークン・ジョブ内容は公開API・お客様画面には決して出さない（管理APIのみ）。
   ジョブ本文は StarPRNT コマンド（UTF-8テキスト＋配置・太字・Code128・カット）で組み立てる */
const CLOUDPRNT_ROLES = ['receipt', 'label'];
const CLOUDPRNT_MEDIA_TYPE = 'application/vnd.star.starprnt';
function defaultCloudPrntRole() {
  return { enabled: false, token: '', lastPollAt: null, mac: '', model: '', statusCode: '' };
}
function defaultCloudPrntSettings() {
  return { drawerKickOnCashSale: true, receipt: defaultCloudPrntRole(), label: defaultCloudPrntRole() };
}
/* 旧DB・部分的な設定を正規化する（遅延実行：読み込み時と各入口で呼ぶ）。
   何か補完・修正したら true を返す */
function ensureCloudPrnt() {
  if (!db.settings || typeof db.settings !== 'object') db.settings = {};
  let changed = false;
  if (!db.settings.cloudPrnt || typeof db.settings.cloudPrnt !== 'object') {
    db.settings.cloudPrnt = defaultCloudPrntSettings(); changed = true;
  }
  if (typeof db.settings.cloudPrnt.drawerKickOnCashSale !== 'boolean') { db.settings.cloudPrnt.drawerKickOnCashSale = true; changed = true; }
  for (const role of ['receipt', 'label']) { // loadDB実行時点では下のconstが未初期化のためリテラルで書く
    const cur = db.settings.cloudPrnt[role];
    if (!cur || typeof cur !== 'object') { db.settings.cloudPrnt[role] = defaultCloudPrntRole(); changed = true; continue; }
    if (typeof cur.enabled !== 'boolean') { cur.enabled = false; changed = true; }
    if (typeof cur.token !== 'string') { cur.token = ''; changed = true; }
    if (cur.lastPollAt !== null && typeof cur.lastPollAt !== 'string') { cur.lastPollAt = null; changed = true; }
    for (const k of ['mac', 'model', 'statusCode']) {
      if (typeof cur[k] !== 'string') { cur[k] = cur[k] == null ? '' : String(cur[k]); changed = true; }
    }
  }
  if (!Array.isArray(db.printJobs)) { db.printJobs = []; changed = true; }
  if (!Number.isInteger(db.settings.printJobSeq) || db.settings.printJobSeq < 0) {
    db.settings.printJobSeq = db.printJobs.reduce((m, j) => Math.max(m, Number(j && j.seq) || 0), 0);
    changed = true;
  }
  return changed;
}
function cloudPrntRole(role) {
  ensureCloudPrnt();
  return CLOUDPRNT_ROLES.includes(role) ? db.settings.cloudPrnt[role] : null;
}
/* 期限切れジョブの掃除：未取得（queued）が24時間、取得後未確認（sent）が10分を過ぎたら失敗にする。
   プリンターが来ないまま溜まったジョブが、後日まとめて印刷されるのを防ぐ */
function expirePrintJobs() {
  ensureCloudPrnt();
  const now = Date.now();
  let changed = false;
  for (const j of db.printJobs) {
    if (j.status === 'queued' && now - new Date(j.createdAt).getTime() > 24 * 60 * 60 * 1000) {
      j.status = 'failed'; j.error = '期限切れ'; j.completedAt = new Date(now).toISOString(); changed = true;
    } else if (j.status === 'sent' && j.sentAt && now - new Date(j.sentAt).getTime() > 10 * 60 * 1000) {
      j.status = 'failed'; j.error = '完了確認なし'; j.completedAt = new Date(now).toISOString(); changed = true;
    }
  }
  if (changed) saveDB();
  return changed;
}
/* 印刷ジョブをキューへ入れる。対象プリンターが無効なら null を返す（呼び出し側で判断する）。
   本文は base64 で保存し、管理画面向けの textPreview（プレーンテキスト）も残す。
   ジョブは直近200件だけ保持する */
function enqueuePrintJob(role, kind, title, buf, textPreview) {
  const r = cloudPrntRole(role);
  if (!r || !r.enabled) return null;
  db.settings.printJobSeq += 1;
  const job = {
    id: crypto.randomBytes(16).toString('hex'),
    seq: db.settings.printJobSeq,
    role, kind: String(kind || ''), title: String(title || ''),
    status: 'queued',
    contentB64: Buffer.isBuffer(buf) ? buf.toString('base64') : Buffer.from(String(buf || ''), 'utf8').toString('base64'),
    textPreview: String(textPreview || ''),
    createdAt: new Date().toISOString(), sentAt: null, completedAt: null, error: '',
  };
  db.printJobs.push(job);
  if (db.printJobs.length > 200) db.printJobs = db.printJobs.slice(-200);
  saveDB();
  return job;
}
/* 管理画面向けジョブ表現（本文バイナリは含めない） */
function printJobView(j) {
  const { contentB64, ...rest } = j;
  return rest;
}

/* レジ（キャッシュドロア）を開くジョブ（§131・買取§126と同じ）：
   レシートプリンターのDK端子に繋いだドロアへ StarPRNT の外部機器駆動コマンド
   ESC BEL 11 55 BEL（1B 07 0B 37 07、駆動回路1）を送る。紙は出さない */
function buildDrawerKick() {
  return {
    buffer: Buffer.from([0x1b, 0x40, 0x1b, 0x1d, 0x29, 0x55, 0x02, 0x00, 0x30, 0x01, 0x1b, 0x07, 0x0b, 0x37, 0x07]),
    textPreview: '[レジを開く]',
  };
}
function enqueueDrawerKick(title) {
  ensureCloudPrnt();
  if (!db.settings.cloudPrnt.receipt.enabled) return null;
  const built = buildDrawerKick();
  return enqueuePrintJob('receipt', 'drawer', title || 'レジを開く（ドロア）', built.buffer, built.textPreview);
}
/* 現金店頭販売の完了でレジを開く（§131）。現金・合計>0 のときだけ。
   カード・電子マネー・QR・ポイントのみ（0円）では開けない。失敗しても会計を止めない */
function maybeKickDrawerForCashSale(order) {
  try {
    ensureCloudPrnt();
    if (!db.settings.cloudPrnt.drawerKickOnCashSale) return null;
    if (!order || order.channel !== 'store' || order.paymentMethod !== '現金') return null;
    if (!(yen(order.total) > 0)) return null;
    return enqueueDrawerKick('レジを開く（現金販売 ' + order.number + '）');
  } catch { return null; }
}

/* ---- レジ現金の金種記録（§131・店舗管理のみ・買取§129と同じ考え方） ----
   ドロア自体は開くだけで記録しないため、サイト側で金種を記録する。
   店頭現金販売（注文に紐付け・入る）・補充（入れる）・引き出し（出す）を
   金種ごとの枚数で残し、残高と金種別残高を出す。
   現金販売完了後の金種入力画面は設定でON/OFFでき、初期値はOFF */
const CASH_DENOMINATIONS = [10000, 5000, 1000, 500, 100, 50, 10, 5, 1];
function ensureCashRegister() {
  let changed = false;
  if (!db.settings || typeof db.settings !== 'object') { db.settings = {}; changed = true; }
  if (!db.settings.cashRegister || typeof db.settings.cashRegister !== 'object') {
    db.settings.cashRegister = { denominationPromptOnCashSale: false }; changed = true;
  }
  if (typeof db.settings.cashRegister.denominationPromptOnCashSale !== 'boolean') {
    db.settings.cashRegister.denominationPromptOnCashSale = false; changed = true;
  }
  if (!Array.isArray(db.cashEntries)) { db.cashEntries = []; changed = true; }
  return changed;
}
function normalizeDenominations(v) {
  if (!v || typeof v !== 'object' || Array.isArray(v)) return { error: '金種の枚数が不正です' };
  const denominations = {};
  let total = 0;
  for (const d of CASH_DENOMINATIONS) {
    const raw = v[d] != null ? v[d] : v[String(d)];
    const n = raw == null || raw === '' ? 0 : Number(raw);
    if (!Number.isInteger(n) || n < 0 || n > 9999) return { error: `${d}円の枚数が不正です（0〜9999の整数で入力してください）` };
    denominations[d] = n;
    total += d * n;
  }
  if (total <= 0) return { error: '金種を1枚以上入力してください' };
  return { denominations, total };
}
function cashRegisterState() {
  ensureCashRegister();
  const denominationBalance = {};
  for (const d of CASH_DENOMINATIONS) denominationBalance[d] = 0;
  let balance = 0;
  for (const e of db.cashEntries) {
    const sign = e.direction === 'out' ? -1 : 1;
    balance += sign * (Number(e.amount) || 0);
    for (const d of CASH_DENOMINATIONS) denominationBalance[d] += sign * (Number(e.denominations && e.denominations[d]) || 0);
  }
  const entries = [...db.cashEntries]
    .sort((x, y) => String(y.createdAt || '').localeCompare(String(x.createdAt || '')))
    .slice(0, 100);
  return {
    denominationPromptOnCashSale: !!db.settings.cashRegister.denominationPromptOnCashSale,
    denominations: CASH_DENOMINATIONS,
    balance, denominationBalance, entries,
  };
}
function cloudPrntAdminView(actor) {
  ensureCloudPrnt();
  expirePrintJobs();
  const roles = {};
  for (const role of CLOUDPRNT_ROLES) {
    const r = db.settings.cloudPrnt[role];
    roles[role] = {
      enabled: !!r.enabled,
      /* プリンターURLのトークンはオーナーだけ（印刷・レジ権限のスタッフにも出さない） */
      token: actor && actor.role === 'owner' ? (r.token || '') : '',
      urlPath: actor && actor.role === 'owner' && r.token ? '/cloudprnt/' + role + '/' + r.token : '',
      lastPollAt: r.lastPollAt || null,
      mac: r.mac || '', model: r.model || '', statusCode: r.statusCode || '',
      pending: db.printJobs.filter((j) => j.role === role && (j.status === 'queued' || j.status === 'sent')).length,
    };
  }
  const jobs = [...db.printJobs].slice(-50).reverse().map(printJobView);
  return { roles, jobs, drawerKickOnCashSale: db.settings.cloudPrnt.drawerKickOnCashSale !== false };
}
/* プリンターURLのレート制限（IPごと・1分窓）：失敗60回超／合計600回超で429。
   トークン総当たりと異常なポーリングから守る（メモリ上のみ） */
const cloudPrntRate = new Map();
function cloudPrntRateCheck(req) {
  const ip = (req.socket && req.socket.remoteAddress) || 'unknown';
  const now = Date.now();
  let e = cloudPrntRate.get(ip);
  if (!e || now - e.windowStart >= 60000) { e = { windowStart: now, total: 0, failed: 0 }; cloudPrntRate.set(ip, e); }
  e.total += 1;
  if (cloudPrntRate.size > 10000) cloudPrntRate.clear();
  return e.total > 600 || e.failed > 60;
}
function cloudPrntRateFail(req) {
  const ip = (req.socket && req.socket.remoteAddress) || 'unknown';
  const e = cloudPrntRate.get(ip);
  if (e) e.failed += 1;
}
/* プリンター認証：役割が正しく、有効で、トークンが一致するときだけ通す。
   比較は両方を sha256 化してから timingSafeEqual（長さ・内容で時間が変わらない）。
   失敗は理由を明かさず一律404（無効・トークン違い・役割違いを区別しない） */
function cloudPrntAuth(req, res, role, token) {
  if (cloudPrntRateCheck(req)) { send(res, 429, { ok: false, error: 'too many requests' }); return null; }
  const r = cloudPrntRole(role);
  const ok = !!(r && r.enabled && r.token && token &&
    crypto.timingSafeEqual(
      crypto.createHash('sha256').update(String(token)).digest(),
      crypto.createHash('sha256').update(String(r.token)).digest()));
  if (!ok) {
    cloudPrntRateFail(req);
    send(res, 404, { ok: false, error: 'not found' });
    return null;
  }
  return r;
}

/* ---- StarPRNT コマンド組み立て ----
   初期化 ESC @ の後、ESC GS ) U（fn48・m=1）でUTF-8を有効化して日本語を送る。
   配置 ESC GS a n（0=左／1=中央／2=右）、太字 ESC E／解除 ESC F、
   Code128 は ESC b 6 2 2 80 <データ> RS（バー下にFontAで番号＋改行、モジュール3ドット、高さ80）、
   カットは数行送ってから ESC d 3（カット位置まで送ってパーシャルカット）。
   レシート幅は48文字（全角=2）として折り返し・右寄せを計算する */
const STAR_WIDTH = 48;
function starDisplayWidth(str) {
  let w = 0;
  for (const ch of String(str || '')) {
    const cp = ch.codePointAt(0);
    w += (cp >= 0x1100 && (cp <= 0x115f || cp === 0x2329 || cp === 0x232a ||
      (cp >= 0x2e80 && cp <= 0xa4cf) || (cp >= 0xac00 && cp <= 0xd7a3) ||
      (cp >= 0xf900 && cp <= 0xfaff) || (cp >= 0xfe30 && cp <= 0xfe6f) ||
      (cp >= 0xff00 && cp <= 0xff60) || (cp >= 0xffe0 && cp <= 0xffe6))) ? 2 : 1;
  }
  return w;
}
function starWrap(text, width) {
  const w = width || STAR_WIDTH;
  const lines = [];
  for (const raw of String(text == null ? '' : text).replace(/[\u0000-\u001f\u007f]/g, ' ').split('\n')) {
    let cur = '', curW = 0;
    for (const ch of raw) {
      const cw = starDisplayWidth(ch);
      if (cur && curW + cw > w) { lines.push(cur); cur = ''; curW = 0; }
      cur += ch; curW += cw;
    }
    lines.push(cur);
  }
  return lines;
}
const starYen = (n) => '¥' + yen(n).toLocaleString('ja-JP');
function createStarBuilder() {
  const parts = [Buffer.from([0x1b, 0x40, 0x1b, 0x1d, 0x29, 0x55, 0x02, 0x00, 0x30, 0x01])];
  const preview = [];
  const raw = (bytes) => parts.push(Buffer.isBuffer(bytes) ? bytes : Buffer.from(bytes));
  const builder = {
    line(text, opts) {
      const o = opts || {};
      const align = o.align === 'center' ? 1 : (o.align === 'right' ? 2 : 0);
      raw([0x1b, 0x1d, 0x61, align]);
      if (o.bold) raw([0x1b, 0x45]);
      for (const l of starWrap(text)) {
        parts.push(Buffer.from(l + '\n', 'utf8'));
        preview.push(l);
      }
      if (o.bold) raw([0x1b, 0x46]);
      raw([0x1b, 0x1d, 0x61, 0]);
      return builder;
    },
    blank(n) {
      const count = n || 1;
      parts.push(Buffer.from('\n'.repeat(count), 'utf8'));
      for (let i = 0; i < count; i++) preview.push('');
      return builder;
    },
    rule() { return builder.line('-'.repeat(STAR_WIDTH)); },
    /* 「ラベル        ¥1,000」形式。収まらない場合はラベルを折り返して金額を右寄せの次行にする */
    amount(label, amountText, opts) {
      const o = opts || {};
      const amt = String(amountText);
      const labelLines = starWrap(label, Math.max(8, STAR_WIDTH - starDisplayWidth(amt) - 1));
      if (labelLines.length === 1 && starDisplayWidth(labelLines[0]) + 1 + starDisplayWidth(amt) <= STAR_WIDTH) {
        const pad = STAR_WIDTH - starDisplayWidth(labelLines[0]) - starDisplayWidth(amt);
        return builder.line(labelLines[0] + ' '.repeat(pad) + amt, o);
      }
      for (const l of labelLines) builder.line(l, o);
      return builder.line(amt, { ...o, align: 'right' });
    },
    barcode(code) {
      const data = String(code || '').replace(/[^\x20-\x7e]/g, '');
      if (!data) return builder;
      raw([0x1b, 0x1d, 0x61, 1]); // 中央寄せ
      raw(Buffer.concat([
        Buffer.from([0x1b, 0x62, 0x06, 0x02, 0x02, 0x50]),
        Buffer.from(data, 'ascii'),
        Buffer.from([0x1e, 0x0a]),
      ]));
      raw([0x1b, 0x1d, 0x61, 0]);
      preview.push('[バーコード ' + data + ']');
      return builder;
    },
    cut() {
      parts.push(Buffer.from('\n\n\n', 'utf8'));
      raw([0x1b, 0x64, 0x03]); // カット位置まで送ってパーシャルカット
      return builder;
    },
    build() {
      return { buffer: Buffer.concat(parts), textPreview: preview.join('\n') };
    },
  };
  return builder;
}
/* 日時を日本時間（Asia/Tokyo）で YYYY/MM/DD HH:MM:SS にする */
function formatJstDateTime(iso) {
  const d = iso ? new Date(iso) : new Date();
  if (isNaN(d.getTime())) return '';
  const parts = new Intl.DateTimeFormat('ja-JP', {
    timeZone: 'Asia/Tokyo', year: 'numeric', month: '2-digit', day: '2-digit',
    hour: '2-digit', minute: '2-digit', second: '2-digit', hour12: false,
  }).formatToParts(d);
  const get = (t) => (parts.find((x) => x.type === t) || {}).value || '';
  return `${get('year')}/${get('month')}/${get('day')} ${get('hour')}:${get('minute')}:${get('second')}`;
}
function orderPaymentLabel(o) {
  if (o.channel === 'store') return o.paymentMethod || '現金';
  if (o.payMethod === 'points') return 'ポイント払い';
  if (o.payMethod === 'coupon') return 'クーポン割引で0円';
  return ['stripe', 'square'].includes(o.payMethod) ? 'クレジットカード払い' : '銀行振込等';
}
function orderMemberNumberOf(o) {
  if (o.memberNumber) return o.memberNumber;
  if (o.memberId) {
    const m = db.members.find((x) => x.id === o.memberId);
    if (m && m.memberNumber) return m.memberNumber;
  }
  return '';
}
/* §180 店頭レジ価格変更の明細表示（元の単価・変更方法・割引額）。
   unitPrice は変更後の単価で、合計・税・クーポンは変更後で計算する */
function priceAdjustmentLabel(it) {
  const a = it && it.priceAdjustment;
  if (!a) return '';
  if (a.type === 'percent') return yen(a.value) + '%引き';
  if (a.type === 'yen') return starYen(a.value) + '引き';
  if (a.type === 'unit') return yen(a.discountPerUnit) >= 0 ? '値下げ' : '値上げ';
  return '価格変更';
}
/* §212 表示は商品行の注記1か所にまとめる（合計欄の変更前小計／レジ値引き行は出さない） */
function priceAdjustmentReceiptLine(it) {
  const a = it && it.priceAdjustment;
  if (!a) return '';
  return '  通常' + starYen(a.originalUnitPrice) + ' → ' + starYen(it.unitPrice)
    + '（' + priceAdjustmentLabel(it) + '）';
}
/* レシート本文（店頭販売・オンライン注文共通）。
   opts: {pointsGranted, pointBalance} が分かるときだけポイント行を出す */
function buildOrderReceipt(order, opts) {
  const o = order || {};
  const s = db.settings;
  const b = createStarBuilder();
  b.line(s.shopName || 'カードショップ', { align: 'center', bold: true });
  if (s.address) b.line(s.address, { align: 'center' });
  if (s.phone) b.line('電話番号：' + s.phone, { align: 'center' });
  if (s.invoiceNumber) b.line('登録番号：' + s.invoiceNumber, { align: 'center' }); // §182
  b.line('レシート', { align: 'center', bold: true });
  if (opts && opts.copyLabel) b.line('（' + opts.copyLabel + '）', { align: 'center', bold: true });
  b.line(formatJstDateTime(o.createdAt));
  b.line((o.channel === 'store' ? '店頭販売 ' : '注文番号 ') + (o.number || ''));
  if (o.status === 'キャンセル') b.line('※取消済み', { bold: true });
  b.rule();
  for (const it of o.items || []) {
    b.line(String(it.name || '') + (it.pointsOnly ? '（ポイント限定）' : (it.taxMode === 'excl' ? '（税別）' : '')));
    if (it.pointsOnly) b.amount('  ' + yen(it.requiredPoints).toLocaleString('ja-JP') + 'ポイント x ' + yen(it.qty), (yen(it.requiredPoints) * yen(it.qty)).toLocaleString('ja-JP') + 'ポイント');
    else {
      b.amount('  ' + starYen(it.unitPrice) + ' x ' + yen(it.qty), starYen(yen(it.unitPrice) * yen(it.qty)));
      const adjLine = priceAdjustmentReceiptLine(it);
      if (adjLine) b.line(adjLine);
    }
  }
  b.rule();
  b.amount('小計', starYen(o.subtotal));
  if (orderPointsOnlyPoints(o) > 0) b.amount('ポイント限定商品（交換）', orderPointsOnlyPoints(o).toLocaleString('ja-JP') + 'ポイント');
  if (yen(o.shippingFee) > 0) b.amount('送料' + (o.deliveryMethodName ? '（' + o.deliveryMethodName + '）' : ''), starYen(o.shippingFee));
  if (deliveryTimeSlotText(o)) b.line(deliveryTimeSlotText(o), { bold: true }); // 送り状作成時の見落とし防止（明細レシートのみ）
  if (yen(o.packingFee) > 0) b.amount('梱包料金', starYen(o.packingFee));
  if (orderCouponDiscount(o) > 0) b.amount('クーポン割引' + (o.coupon && o.coupon.name ? '（' + o.coupon.name + '）' : ''), '-' + starYen(orderCouponDiscount(o)));
  if (orderPointsUsed(o) > 0) b.amount(`ポイント利用（${orderPointsUsed(o).toLocaleString('ja-JP')}ポイント）`, '-' + starYen(orderPointsUsed(o)));
  // 支払い済みの追加請求（送料差額等）も明細と合計に含める
  const paidChargesR = additionalChargesOfOrder(o.id).filter((c) => c.status === 'paid');
  for (const c of paidChargesR) b.amount('追加請求（' + (c.reason || '追加分') + '）', starYen(c.amount));
  if (o.taxMode === 'excl' || o.taxMode === 'mixed') {
    if (o.taxableBase !== undefined && o.taxableBase !== null) b.amount('税別対象', starYen(o.taxableBase));
    b.amount('消費税（10%）', starYen(o.taxAmount));
  } else {
    b.amount('内消費税（10%）', starYen(Math.floor((yen(o.total) + additionalChargePaidTotal(o.id)) * 10 / 110)));
  }
  b.amount('合計', starYen(yen(o.total) + additionalChargePaidTotal(o.id)), { bold: true });
  b.line('支払い方法：' + orderPaymentLabel(o));
  if (o.channel === 'store') b.line('担当：' + (o.registerHandler && o.registerHandler.name ? handlerSurname(o.registerHandler) : '担当者未記録')); /* §218 レシートは苗字だけ（記録はフルネーム） */
  const granted = opts && opts.pointsGranted != null ? yen(opts.pointsGranted) : yen(o.pointsGranted);
  const balance = opts && opts.pointBalance != null ? opts.pointBalance
    : (o.memberId ? pointBalanceOf(o.memberId) : null);
  const memberNumber = orderMemberNumberOf(o);
  if (memberNumber) {
    b.rule();
    b.line('会員番号：' + memberNumber);
    if (orderTotalPointsDeducted(o) > 0) b.line('利用ポイント：' + orderTotalPointsDeducted(o).toLocaleString('ja-JP') + 'ポイント');
    if (granted > 0 && !o.pointsGrantRevokedAt) b.line('付与ポイント：' + granted.toLocaleString('ja-JP') + 'ポイント');
    if (balance != null && (o.channel === 'store' || granted > 0 || orderTotalPointsDeducted(o) > 0)) {
      b.line('ポイント残高：' + yen(balance).toLocaleString('ja-JP') + 'ポイント');
    }
  }
  const thanks = thankYouMessage();
  if (thanks) {
    b.blank(1);
    for (const line of thanks.split('\n')) b.line(line, { align: 'center' });
  }
  /* §181 店頭レシートにレシート番号のバーコード（読み取ると抽選の当選・交換画面が出る）。
     バー下に番号も印字される。オンライン注文の明細レシートには付けない */
  if (o.channel === 'store' && o.number) {
    b.rule();
    b.line('レシート番号', { align: 'center' });
    b.barcode(o.number);
  }
  b.cut();
  return b.build();
}
/* §215 領収書の宛名：発行時に入力した宛名（order.receiptName）を優先し、
   無ければお客様名（会員名・注文者名）、店頭の匿名客（店頭のお客様）や名前が無い場合は「上様」 */
function receiptNameOf(o) {
  const entered = String((o && o.receiptName) || '').trim();
  if (entered) return entered;
  const cust = String((o && o.customer && o.customer.name) || '').trim();
  if (cust && cust !== '店頭のお客様') return cust;
  return '上様';
}
/* 領収書の宛名行：「上様」や、入力した宛名に既に「様」「御中」が付いている場合は
   「様」を付け足さない（「上様 様」にならない）。通常の名前には「様」を付ける */
function receiptNameLineOf(o) {
  const name = receiptNameOf(o);
  return /(様|御中)$/.test(name) ? name : name + ' 様';
}
function normalizeReceiptName(v) {
  if (typeof v !== 'string') return null;
  const s = v.replace(/[\r\n\t]+/g, ' ').trim();
  return s.length > 100 ? null : s;
}
/* 領収書本文（支払い済み・キャンセル以外の注文用。判定は呼び出し側）。
   opts.copyLabel（店用控え）があるとタイトル下に（店用控え）と印字する */
function buildOrderInvoice(order, opts) {
  const o = order || {};
  const s = db.settings;
  const b = createStarBuilder();
  b.line('領収書', { align: 'center', bold: true });
  if (opts && opts.copyLabel) b.line('（' + opts.copyLabel + '）', { align: 'center', bold: true });
  b.blank(1);
  b.line(receiptNameLineOf(o), { bold: true });
  b.blank(1);
  b.amount('金額', starYen(yen(o.total) + additionalChargePaidTotal(o.id)) + '（税込）', { bold: true });
  b.line('但しお品代として（注文番号 ' + (o.number || '') + '）');
  b.line('上記正に領収いたしました。');
  b.blank(1);
  b.line('発行日：' + formatJstDateTime(o.paidAt || o.createdAt).slice(0, 10));
  b.line('領収書番号：' + (o.number || ''));
  b.rule();
  for (const it of o.items || []) {
    b.line(String(it.name || '') + (it.pointsOnly ? '（ポイント限定）' : (it.taxMode === 'excl' ? '（税別）' : '')));
    if (it.pointsOnly) b.amount('  ' + yen(it.requiredPoints).toLocaleString('ja-JP') + 'ポイント x ' + yen(it.qty), (yen(it.requiredPoints) * yen(it.qty)).toLocaleString('ja-JP') + 'ポイント');
    else {
      b.amount('  ' + starYen(it.unitPrice) + ' x ' + yen(it.qty), starYen(yen(it.unitPrice) * yen(it.qty)));
      const adjLine = priceAdjustmentReceiptLine(it);
      if (adjLine) b.line(adjLine);
    }
  }
  if (orderPointsOnlyPoints(o) > 0) b.amount('ポイント限定商品（交換）', orderPointsOnlyPoints(o).toLocaleString('ja-JP') + 'ポイント');
  if (yen(o.shippingFee) > 0) b.amount('送料' + (o.deliveryMethodName ? '（' + o.deliveryMethodName + '）' : ''), starYen(o.shippingFee));
  if (yen(o.packingFee) > 0) b.amount('梱包料金', starYen(o.packingFee));
  if (orderCouponDiscount(o) > 0) b.amount('クーポン割引' + (o.coupon && o.coupon.name ? '（' + o.coupon.name + '）' : ''), '-' + starYen(orderCouponDiscount(o)));
  if (orderPointsUsed(o) > 0) b.amount(`ポイント利用（${orderPointsUsed(o).toLocaleString('ja-JP')}ポイント）`, '-' + starYen(orderPointsUsed(o)));
  // 支払い済みの追加請求（送料差額等）も明細と合計に含める（金額は税込として扱う）
  const paidChargesI = additionalChargesOfOrder(o.id).filter((c) => c.status === 'paid');
  for (const c of paidChargesI) b.amount('追加請求（' + (c.reason || '追加分') + '）', starYen(c.amount));
  if (o.taxMode === 'excl' || o.taxMode === 'mixed') {
    if (o.taxableBase !== undefined && o.taxableBase !== null) b.amount('税別対象', starYen(o.taxableBase));
    b.amount('消費税（10%）', starYen(o.taxAmount));
    if (paidChargesI.length) b.amount('追加請求分の内消費税（10%）', starYen(Math.floor(additionalChargePaidTotal(o.id) * 10 / 110)));
  } else {
    b.amount('内消費税（10%）', starYen(Math.floor((yen(o.total) + additionalChargePaidTotal(o.id)) * 10 / 110)));
  }
  b.amount('合計（税込）', starYen(yen(o.total) + additionalChargePaidTotal(o.id)), { bold: true });
  b.line('支払い方法：' + orderPaymentLabel(o));
  b.rule();
  b.line(s.shopName || 'カードショップ', { bold: true });
  if (s.address) b.line(s.address);
  if (s.phone) b.line('電話番号：' + s.phone);
  if (s.invoiceNumber) b.line('登録番号：' + s.invoiceNumber);
  const thanks = thankYouMessage();
  if (thanks) {
    b.blank(1);
    for (const line of thanks.split('\n')) b.line(line, { align: 'center' });
  }
  b.cut();
  return b.build();
}
/* 商品ラベル本文（mC-Label3想定）：商品名・価格（セール優先・税別表示）・Code128（番号はバー下印字）。
   ラベル用紙・カット位置は実機の用紙設定に依存するため、末尾はカットコマンドで終える */
function buildProductLabel(product, variant) {
  const p = product || {};
  const v = variant || defaultVariant(p);
  const b = createStarBuilder();
  const excl = effectiveTaxMode(p, db.settings.taxMode) === 'excl';
  b.line(orderItemName(p, v), { align: 'center', bold: true });
    b.line(p.pointsOnly ? (yen(p.requiredPoints).toLocaleString('ja-JP') + 'ポイント限定') : (starYen(variantEffectivePrice(v)) + (excl ? '（税別）' : '')), { align: 'center', bold: true });
  b.barcode((v && v.barcode) || p.barcode || '');
  b.cut();
  return b.build();
}
function buildCloudPrntTest(role) {
  const s = db.settings;
  const b = createStarBuilder();
  b.line(s.shopName || 'カードショップ', { align: 'center', bold: true });
  b.line('CloudPRNT テスト印刷', { align: 'center', bold: true });
  b.line(role === 'label' ? 'ラベルプリンター（mC-Label3）' : 'レシートプリンター（mC-Print3）', { align: 'center' });
  b.line(formatJstDateTime(new Date().toISOString()), { align: 'center' });
  b.line('日本語テスト：あいうえお漢字カタカナ', { align: 'center' });
  b.barcode('P0000019');
  b.cut();
  return b.build();
}

/* ---- クーポン（§163）：バーコード（K＋6桁連番＋チェックデジット）で使う割引 ----
   名刺・チラシに印刷して店頭で見せる／レジでスキャンするのが主で、オンラインは
   バーコード番号の入力でも使える。割引は対象商品の小計に対して金額または％。
   計算順序：商品小計 → クーポン割引 → ポイント利用（上限％はクーポン後の小計基準）
   → 送料・梱包料金（クーポン・ポイントの対象外）→ 消費税（割引後の税別分）。
   送料無料の判定は従来どおり割引前の商品小計で行う。合計はマイナスにならない。
   使用は注文確定時に確保し（未払いでも回数を数える）、キャンセル・店頭取消で戻す */
function ensureCoupons() {
  if (!Array.isArray(db.coupons)) db.coupons = [];
  if (!Array.isArray(db.couponUsages)) db.couponUsages = [];
  if (!Number.isInteger(db.settings.couponBarcodeSeq) || db.settings.couponBarcodeSeq < 0) db.settings.couponBarcodeSeq = 0;
  return db.coupons;
}
function formatCouponBarcode(seq) {
  const digits = String(seq).padStart(6, '0');
  return 'K' + digits + memberNumberCheckDigit(digits);
}
function isValidCouponBarcode(v) {
  if (typeof v !== 'string' || !/^K\d{7,}$/.test(v)) return false;
  return v.slice(-1) === memberNumberCheckDigit(v.slice(1, -1));
}
function nextCouponBarcode() {
  ensureCoupons();
  let num;
  do {
    db.settings.couponBarcodeSeq += 1;
    num = formatCouponBarcode(db.settings.couponBarcodeSeq);
  } while (db.coupons.some((c) => c.barcode === num));
  return num;
}
function findCouponByBarcode(raw) {
  ensureCoupons();
  const code = normalizeScanCode(raw);
  if (!code) return null;
  return db.coupons.find((c) => c.barcode === code) || null;
}
function couponUsageCount(couponId, memberId) {
  ensureCoupons();
  return db.couponUsages.filter((u) => u.couponId === couponId && u.status === 'used'
    && (memberId === undefined || u.memberId === memberId)).length;
}
function couponDiscountLabel(c) {
  return c.discountType === 'percent' ? c.discountValue + '%引き' : yen(c.discountValue).toLocaleString('ja-JP') + '円引き';
}
function couponAudienceLabel(c) {
  if (c.audience === 'member') return '会員のみ';
  if (c.audience === 'rankMin' || c.audience === 'rankOnly') {
    const t = rankTiersView().find((x) => x.id === c.rankTierId);
    const name = t ? rankDisplayName(t) : '指定ランク';
    return c.audience === 'rankMin' ? name + '以上' : name + 'のみ';
  }
  return '全員';
}
function couponTargetLabel(c) {
  if (c.targetType === 'category') return 'カテゴリ「' + (c.targetCategory || '') + '」の商品';
  if (c.targetType === 'product') {
    const names = (c.targetProductIds || []).map((id) => {
      const pr = db.products.find((x) => x.id === id);
      return pr ? pr.name : null;
    }).filter(Boolean);
    return names.length ? '対象商品（' + names.join('・') + '）' : '対象商品';
  }
  return '全商品';
}
/* §219 会員別の使用回数（紙クーポンでも会員コードで数える）。
   使用中（取消で戻っていない）分だけを会員ごとに集計する */
function couponMemberUsageSummary(couponId) {
  ensureCoupons();
  const byMember = new Map();
  for (const u of db.couponUsages) {
    if (u.couponId !== couponId || u.status !== 'used' || !u.memberId) continue;
    const cur = byMember.get(u.memberId) || { memberId: u.memberId, memberNumber: u.memberNumber || '',
      customerName: u.customerName || '', count: 0, lastUsedAt: '' };
    cur.count += 1;
    if (!cur.customerName && u.customerName) cur.customerName = u.customerName;
    if (!cur.memberNumber && u.memberNumber) cur.memberNumber = u.memberNumber;
    if (String(u.usedAt || '') > cur.lastUsedAt) cur.lastUsedAt = u.usedAt || '';
    byMember.set(u.memberId, cur);
  }
  return [...byMember.values()].sort((a, b) => b.count - a.count
    || String(b.lastUsedAt).localeCompare(String(a.lastUsedAt)));
}
function couponAdminView(c) {
  const usages = ensureCoupons() && db.couponUsages.filter((u) => u.couponId === c.id);
  return { ...c, usedCount: couponUsageCount(c.id),
    discountLabel: couponDiscountLabel(c), audienceLabel: couponAudienceLabel(c), targetLabel: couponTargetLabel(c),
    memberUsageSummary: couponMemberUsageSummary(c.id),
    usages: usages.slice().sort((a, b) => String(b.usedAt).localeCompare(String(a.usedAt))).slice(0, 200) };
}
/* クーポン入力の検証・正規化。base があれば部分更新（未指定は既存値） */
function parseCouponBody(b, base) {
  const pick = (k, dflt) => (b[k] !== undefined ? b[k] : (base ? base[k] : dflt));
  const name = String(pick('name', '') || '').trim().slice(0, 60);
  if (!name) return { error: 'クーポン名を入力してください（例：オープン記念10%引き）' };
  const discountType = pick('discountType', 'amount') === 'percent' ? 'percent' : 'amount';
  const discountValue = Number(pick('discountValue', 0));
  if (!Number.isInteger(discountValue) || discountValue < 1
    || (discountType === 'percent' && discountValue > 100) || discountValue > 9999999) {
    return { error: discountType === 'percent' ? '割引率は1〜100%の整数で入力してください' : '割引額は1円以上の整数で入力してください' };
  }
  const intOr0 = (k, max) => {
    const v = pick(k, 0);
    if (v === '' || v === null || v === undefined) return 0;
    const n = Number(v);
    return Number.isInteger(n) && n >= 0 && n <= max ? n : -1;
  };
  const maxDiscount = intOr0('maxDiscount', 9999999);
  const usageLimitTotal = intOr0('usageLimitTotal', 999999);
  const usageLimitPerMember = intOr0('usageLimitPerMember', 9999);
  const minSubtotal = intOr0('minSubtotal', 99999999);
  if (maxDiscount < 0 || usageLimitTotal < 0 || usageLimitPerMember < 0 || minSubtotal < 0) {
    return { error: '上限・最低購入金額は0以上の整数で入力してください（0＝制限なし）' };
  }
  const dateOrEmpty = (k) => {
    const v = String(pick(k, '') || '').trim();
    if (!v) return '';
    return /^\d{4}-\d{2}-\d{2}$/.test(v) && !Number.isNaN(Date.parse(v + 'T00:00:00+09:00')) ? v : null;
  };
  const startsAt = dateOrEmpty('startsAt'), expiresAt = dateOrEmpty('expiresAt');
  if (startsAt === null || expiresAt === null) return { error: '有効期間の日付が不正です' };
  if (startsAt && expiresAt && startsAt > expiresAt) return { error: '有効期間の開始日が終了日より後になっています' };
  const audience = ['all', 'member', 'rankMin', 'rankOnly'].includes(pick('audience', 'all')) ? pick('audience', 'all') : 'all';
  let rankTierId = String(pick('rankTierId', '') || '');
  if (audience === 'rankMin' || audience === 'rankOnly') {
    if (!rankTiersView().some((t) => t.id === rankTierId)) return { error: '対象ランクを選んでください' };
  } else rankTierId = '';
  const targetType = ['all', 'category', 'product'].includes(pick('targetType', 'all')) ? pick('targetType', 'all') : 'all';
  const targetCategory = targetType === 'category' ? String(pick('targetCategory', '') || '').trim().slice(0, 60) : '';
  if (targetType === 'category' && !targetCategory) return { error: '対象カテゴリを入力してください' };
  let targetProductIds = [];
  if (targetType === 'product') {
    const raw = pick('targetProductIds', []);
    if (!Array.isArray(raw) || !raw.length) return { error: '対象商品を選んでください' };
    targetProductIds = [...new Set(raw.filter((id) => typeof id === 'string' && db.products.some((x) => x.id === id)))].slice(0, 200);
    if (!targetProductIds.length) return { error: '対象商品が見つかりません' };
  }
  const channels = ['both', 'online', 'store'].includes(pick('channels', 'both')) ? pick('channels', 'both') : 'both';
  /* 配布方法（§163）：紙・画像で配るか、アプリ（マイページ）配信か、どちらか一方だけ。
     作成後に変更できない（紙で配ったものがアプリにも出て二重に使える形にしない） */
  const distribution = base ? (['app','prize'].includes(base.distribution) ? base.distribution : 'paper')
    : (pick('distribution', 'paper') === 'app' ? 'app' : 'paper');
  return { fields: { name, discountType, discountValue, maxDiscount, startsAt, expiresAt,
    usageLimitTotal, usageLimitPerMember, minSubtotal, audience, rankTierId,
    targetType, targetCategory, targetProductIds, channels, distribution,
    active: pick('active', true) !== false } };
}
/* 対象明細の小計（税別／税込の内訳付き）。items は注文明細形式
   [{productId, qty, unitPrice, taxMode, pointsOnly}]。ポイント限定商品は対象外 */
function couponEligibleBase(c, items) {
  let total = 0, excl = 0;
  for (const it of items || []) {
    if (it.pointsOnly) continue;
    if (c.targetType === 'category' || c.targetType === 'product') {
      const pr = db.products.find((x) => x.id === it.productId);
      if (!pr) continue;
      if (c.targetType === 'category' && (pr.category || '') !== c.targetCategory) continue;
      if (c.targetType === 'product' && !(c.targetProductIds || []).includes(pr.id)) continue;
    }
    const amt = yen(it.unitPrice) * (parseInt(it.qty, 10) || 0);
    total += amt;
    if (it.taxMode === 'excl') excl += amt;
  }
  return { total, excl, incl: total - excl };
}
/* クーポンが使えるか判定し、割引額を返す。使えない場合は理由を返す。
   ctx: {member, channel:'online'|'store', items, excludeOrderId}
   excludeOrderId はキャンセルから戻す注文など、その注文自身の使用を数えない場合 */
function evaluateCoupon(c, ctx) {
  if (!c) return { error: 'このクーポンバーコードは見つかりませんでした' };
  if (c.active === false) return { error: 'このクーポンは現在使えません（停止中）' };
  const todayJst = new Intl.DateTimeFormat('en-CA', { timeZone: 'Asia/Tokyo', year: 'numeric', month: '2-digit', day: '2-digit' }).format(new Date());
  if (c.startsAt && todayJst < c.startsAt) return { error: 'このクーポンは ' + c.startsAt + ' から使えます' };
  if (c.expiresAt && todayJst > c.expiresAt) return { error: 'このクーポンは期限切れです（' + c.expiresAt + ' まで）' };
  if (c.channels && c.channels !== 'both' && c.channels !== ctx.channel) {
    return { error: c.channels === 'store' ? 'このクーポンは店頭でのみ使えます' : 'このクーポンはオンライン注文でのみ使えます' };
  }
  const member = ctx.member && !ctx.member.withdrawn ? ctx.member : null;
  if (c.audience === 'member' && !member) {
    return { error: ctx.channel === 'store' ? 'このクーポンは会員のみ使えます。会員証を読み取ってください' : 'このクーポンは会員のみ使えます。ログインしてからご注文ください' };
  }
  if (c.audience === 'rankMin' || c.audience === 'rankOnly') {
    const tiers = rankTiersView();
    const needIdx = tiers.findIndex((t) => t.id === c.rankTierId);
    const needName = needIdx >= 0 ? rankDisplayName(tiers[needIdx]) : '指定ランク';
    if (!member) {
      return { error: 'このクーポンは' + needName + (c.audience === 'rankMin' ? '以上' : 'のみ') + '使えます。'
        + (ctx.channel === 'store' ? '会員証を読み取ってください' : 'ログインしてからご注文ください') };
    }
    const level = rankForMember(member.id, ctx.excludeOrderId).level;
    if (c.audience === 'rankMin' && needIdx >= 0 && level < needIdx) {
      return { error: 'このクーポンは' + needName + '以上が対象です（現在のランク：' + rankDisplayName(tiers[level]) + '）' };
    }
    if (c.audience === 'rankOnly' && level !== needIdx) {
      return { error: 'このクーポンは' + needName + 'のみが対象です（現在のランク：' + rankDisplayName(tiers[level]) + '）' };
    }
  }
  const usedTotal = db.couponUsages.filter((u) => u.couponId === c.id && u.status === 'used'
    && u.orderId !== ctx.excludeOrderId).length;
  if (c.usageLimitTotal > 0 && usedTotal >= c.usageLimitTotal) {
    return { error: 'このクーポンは使用上限（' + c.usageLimitTotal + '回）に達しています' };
  }
  if (c.usageLimitPerMember > 0) {
    if (!member) {
      return { error: 'このクーポンはお一人様 ' + c.usageLimitPerMember + ' 回までのため、'
        + (ctx.channel === 'store' ? '会員証を読み取ってください' : 'ログインしてからご注文ください') };
    }
    const mine = db.couponUsages.filter((u) => u.couponId === c.id && u.status === 'used'
      && u.memberId === member.id && u.orderId !== ctx.excludeOrderId).length;
    if (mine >= c.usageLimitPerMember) {
      return { error: 'このクーポンはお一人様 ' + c.usageLimitPerMember + ' 回までです（すでに ' + mine + ' 回使っています）' };
    }
  }
  const base = couponEligibleBase(c, ctx.items);
  if (base.total <= 0) {
    return { error: c.targetType === 'all'
      ? 'クーポンの対象になる商品がありません'
      : 'このクーポンの対象商品（' + couponTargetLabel(c) + '）が含まれていません' };
  }
  if (c.minSubtotal > 0 && base.total < c.minSubtotal) {
    return { error: 'このクーポンは対象商品 ' + yen(c.minSubtotal).toLocaleString('ja-JP') + '円以上で使えます（現在 '
      + base.total.toLocaleString('ja-JP') + '円）' };
  }
  let discount = c.discountType === 'percent'
    ? Math.floor(base.total * c.discountValue / 100)
    : Math.min(yen(c.discountValue), base.total);
  if (c.maxDiscount > 0) discount = Math.min(discount, c.maxDiscount);
  discount = Math.max(0, Math.min(discount, base.total));
  if (discount < 1) return { error: 'このクーポンの割引額が0円になるため使えません' };
  const discountOnExcl = base.total > 0 ? Math.round(discount * base.excl / base.total) : 0;
  return { coupon: c, discount, discountOnExcl, eligibleBase: base.total };
}
function couponSnapshot(c, discount) {
  return { id: c.id, barcode: c.barcode, name: c.name, discountType: c.discountType,
    discountValue: c.discountValue, discount: yen(discount), distribution: c.distribution === 'app' ? 'app' : 'paper' };
}
function recordCouponUsage(c, order, member, discount, channel) {
  ensureCoupons();
  const u = { id: uid(), couponId: c.id, barcode: c.barcode, couponName: c.name,
    orderId: order.id, orderNumber: order.number,
    memberId: member ? member.id : null, memberNumber: member ? (member.memberNumber || '') : '',
    memberName: member ? (member.name || '') : '', distribution: c.distribution || 'paper',
    customerName: (order.customer && order.customer.name) || (member ? (member.name || '') : ''),
    discount: yen(discount), channel, status: 'used', usedAt: new Date().toISOString(), cancelledAt: null };
  db.couponUsages.push(u);
  return u;
}
/* 注文キャンセル・店頭取消でクーポン使用を戻す（回数を数え直せるようにする） */
function releaseCouponUsage(order) {
  ensureCoupons();
  let n = 0;
  for (const u of db.couponUsages) {
    if (u.orderId === order.id && u.status === 'used') {
      u.status = 'cancelled'; u.cancelledAt = new Date().toISOString(); n++;
    }
  }
  return n;
}
/* キャンセルから戻した注文のクーポン使用を再度確保する。上限に達していたら false */
function reReserveCouponUsage(order) {
  ensureCoupons();
  const mine = db.couponUsages.filter((u) => u.orderId === order.id && u.status === 'cancelled');
  if (!mine.length) return true;
  for (const u of mine) {
    const c = db.coupons.find((x) => x.id === u.couponId);
    if (!c) continue;
    if (c.usageLimitTotal > 0 && couponUsageCount(c.id) >= c.usageLimitTotal) return false;
    if (c.usageLimitPerMember > 0 && u.memberId
      && couponUsageCount(c.id, u.memberId) >= c.usageLimitPerMember) return false;
  }
  for (const u of mine) { u.status = 'used'; u.cancelledAt = null; }
  return true;
}
const orderCouponDiscount = (o) => Math.max(0, parseInt(o && o.couponDiscount, 10) || 0);


const routes = [];
function route(method, pattern, handler) {
const keys = [];
const re = new RegExp('^' + pattern.replace(/:[^/]+/g, (m) => { keys.push(m.slice(1)); return '([^/]+)';}) + '$');
routes.push({ method, re, keys, handler});
}

/* ---- メール通知（Resend） ----
注文・申込・メッセージ等の出来事をお客様（と任意で店舗）へメールで知らせる。
送信は Resend API（https://api.resend.com/emails）のみ。SMTPは使わない
（追加の依存パッケージを持ち込まないため）。
APIキーは Stripe キーと同じ扱い：サーバー側（DB）にのみ保存し、管理画面には
設定済みかどうかと末尾4文字だけを返す。公開API・お客様画面には一切出さず、
譲渡用リセットで必ず消去する。
送信は非同期キュー＋再試行（最大3回）で、失敗しても注文・申込・メッセージ等の
本処理は止めない。結果は送信ログ（直近20件）に残し管理画面で確認できる。
テスト用に RESEND_API_BASE_URL で送信先ベースURLを差し替えられる */
const EMAIL_EVENTS = [
{ key: 'orderReceived', label: '注文受付'},
{ key: 'orderPaid', label: '支払い完了'},
{ key: 'orderShipped', label: '発送済み'},
{ key: 'shopMessage', label: '店舗からのメッセージ'},
{ key: 'additionalCharge', label: '追加請求の作成'},
{ key: 'orderAutoCancelled', label: '強制キャンセル'},
{ key: 'lotteryResult', label: '抽選結果'},
{ key: 'memberRegistered', label: '会員登録完了'},
{ key: 'auctionOutbid', label: 'オークションで抜かれた時'},
{ key: 'auctionWon', label: 'オークション落札'},
];
const EMAIL_EVENT_KEYS = EMAIL_EVENTS.map((e) => e.key);
function defaultEmailSettings() {
const events = {};
for (const k of EMAIL_EVENT_KEYS) events[k] = true; // 有効化した時点で全イベント初期ON
return {
enabled: false, apiKey: '', fromName: '', fromAddress: '',
adminEmail: '', // 店舗宛て新着通知の宛先（任意。空なら店舗宛ては送らない）
siteUrl: '', // メール内のリンク用サイトURL（空ならアクセス時のオリジンを自動で使う）
events,
};
}
function normalizeEmailSettings() {
if (!db.settings || typeof db.settings!== 'object') db.settings = {};
const cur = (db.settings.email && typeof db.settings.email === 'object')? db.settings.email: {};
const s = Object.assign(defaultEmailSettings(), cur);
s.enabled = s.enabled === true;
for (const k of ['apiKey', 'fromName', 'fromAddress', 'adminEmail', 'siteUrl']) {
s[k] = typeof s[k] === 'string'? s[k]: '';
}
const ev = (cur.events && typeof cur.events === 'object')? cur.events: {};
s.events = {};
for (const k of EMAIL_EVENT_KEYS) s.events[k] = ev[k]!== false;
db.settings.email = s;
if (!Array.isArray(db.emailLog)) db.emailLog = [];
return s;
}
function emailSettingsView() {
const s = normalizeEmailSettings();
return {
enabled: s.enabled,
configured:!!s.apiKey,
last4: s.apiKey? s.apiKey.slice(-4): null,
fromName: s.fromName, fromAddress: s.fromAddress,
adminEmail: s.adminEmail, siteUrl: s.siteUrl,
events: {...s.events},
eventDefs: EMAIL_EVENTS,
log: (db.emailLog || []).slice(0, 20),
registerVerifyEnabled: regVerifySettingEnabled(), // 会員登録時のメール認証の設定
registerVerifyActive: regVerifyActive(), // 実際に認証コードを送る状態か
registerVerifyBypassed: regVerifyBypassed(), // ONだがメール未設定で認証なし登録になっている状態
};
}
function resetEmailSettings() {
db.settings.email = defaultEmailSettings();
db.emailLog = [];
emailQueue.length = 0;
// 会員登録の仮登録と認証設定も所有者に紐付くため、譲渡用リセットで消去・初期値に戻す
db.pendingRegistrations = [];
db.settings.emailVerifyOnRegister = true;
}
const EMAIL_RE = /^[^\s@]+@[^\s@]+\.[^\s@]+$/;
const emailAddrOk = (v) => typeof v === 'string' && v.length <= 254 && EMAIL_RE.test(v.trim());
let emailLastOrigin = '';
function emailCaptureOrigin(req) {
try {
const host = req && req.headers && req.headers.host;
if (!host) return;
const proto = String((req.headers['x-forwarded-proto'] || 'http')).split(',')[0].trim() || 'http';
emailLastOrigin = proto + '://' + host;
} catch {}
}
function emailSiteUrl() {
const s = normalizeEmailSettings();
const u = (s.siteUrl || '').trim().replace(/\/+$/, '');
if (/^https?:\/\/[^\s]+$/.test(u)) return u;
return emailLastOrigin || '';
}
function emailEsc(s) {
return String(s == null? '': s).replace(/[&<>"']/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;'}[c]));
}
/* Resend へ1通送る。成功したら {id}、失敗したら例外（理由付き） */
function resendSendOnce(payload) {
return new Promise((resolve, reject) => {
const s = normalizeEmailSettings();
const base = (process.env.RESEND_API_BASE_URL || 'https://api.resend.com').replace(/\/+$/, '');
let url;
try { url = new URL(base + '/emails');} catch { return reject(new Error('送信先URLが不正です'));}
const body = JSON.stringify(payload);
const lib = url.protocol === 'http:'? http: https;
const req = lib.request({
method: 'POST', hostname: url.hostname, port: url.port || (url.protocol === 'http:'? 80: 443),
path: url.pathname + url.search, timeout: 15000,
headers: {
'Content-Type': 'application/json', 'Content-Length': Buffer.byteLength(body),
Authorization: 'Bearer ' + s.apiKey,
},
}, (resp) => {
let data = '';
resp.on('data', (c) => { data += c; if (data.length > 100000) req.destroy();});
resp.on('end', () => {
let j = null;
try { j = JSON.parse(data);} catch {}
if (resp.statusCode >= 200 && resp.statusCode < 300) return resolve({ id: (j && j.id) || ''});
const reason = (j && (j.message || j.name)) || data.slice(0, 200) || ('HTTP ' + resp.statusCode);
reject(new Error('Resendエラー（HTTP ' + resp.statusCode + '）：' + reason));
});
});
req.on('timeout', () => req.destroy(new Error('送信がタイムアウトしました')));
req.on('error', reject);
req.end(body);
});
}
const emailQueue = [];
let emailSending = false;
let emailSentWindow = []; // 直近1分の送信数（暴走防止のレートガード）
function emailLogPush(entry) {
if (!Array.isArray(db.emailLog)) db.emailLog = [];
db.emailLog.unshift(entry);
db.emailLog = db.emailLog.slice(0, 20);
try { saveDB();} catch {}
}
async function emailProcessQueue() {
if (emailSending) return;
emailSending = true;
try {
while (emailQueue.length) {
const job = emailQueue.shift();
// レートガード：1分に60通を超えたら少し待つ（Resendのレート制限対策）
const nowMs = Date.now();
emailSentWindow = emailSentWindow.filter((t) => nowMs - t < 60000);
if (emailSentWindow.length >= 60) {
await new Promise((r) => setTimeout(r, 5000));
emailSentWindow = emailSentWindow.filter((t) => Date.now() - t < 60000);
}
let lastErr = null;
let sentId = '';
for (let attempt = 1; attempt <= 3; attempt++) {
try {
const r = await resendSendOnce(job.payload);
sentId = r.id; lastErr = null; break;
} catch (e) {
lastErr = e;
if (attempt < 3) {
const wait = Number(process.env.EMAIL_RETRY_DELAY_MS) >= 0 && process.env.EMAIL_RETRY_DELAY_MS!== undefined
? Number(process.env.EMAIL_RETRY_DELAY_MS) * attempt: 1000 * attempt;
await new Promise((r) => setTimeout(r, wait));
}
}
}
emailSentWindow.push(Date.now());
emailLogPush({
at: new Date().toISOString(), event: job.event, to: job.to, subject: job.subject,
ok:!lastErr, id: sentId || '', error: lastErr? String(lastErr.message || lastErr): '',
});
if (job.onDone) { try { job.onDone(!lastErr, lastErr);} catch {}}
}
} finally { emailSending = false;}
}
/* メール1通をキューへ入れる。無効・イベントOFF・宛先不正・未設定なら何もしない。
本処理を止めないため、呼び出し側は戻り値を待たない（テスト送信だけ onDone で結果を受ける） */
function queueEmail({ event, to, subject, text, force, onDone}) {
try {
const s = normalizeEmailSettings();
if (!force) {
if (!s.enabled ||!s.apiKey ||!s.fromAddress) return false;
if (event && s.events[event] === false) return false;
}
const dest = String(to || '').trim();
if (!emailAddrOk(dest)) return false;
const shop = (db.settings && db.settings.shopName) || 'カードショップ';
const fromName = (s.fromName || shop).replace(/[<>"\r\n]/g, '').trim() || shop;
const siteUrl = emailSiteUrl();
const fullText = String(text || '') + (siteUrl? '\n\nサイトはこちら：' + siteUrl + '\n': '\n')
+ '\n――\n' + shop + (siteUrl? '\n' + siteUrl: '') + '\n※このメールは送信専用です。返信はサイト内のメッセージからお願いいたします。\n';
const html = '<div style="font-family:sans-serif;line-height:1.7;color:#222">'
+ emailEsc(fullText).replace(/\n/g, '<br>') + '</div>';
emailQueue.push({
event: event || 'test', to: dest, subject: String(subject || ''),
payload: { from: fromName + ' <' + s.fromAddress.trim() + '>', to: [dest], subject: String(subject || ''), text: fullText, html},
onDone: onDone || null,
});
setImmediate(() => { emailProcessQueue().catch(() => {});});
return true;
} catch { return false;}
}
/* 店舗宛て新着通知（adminEmail 設定時のみ。イベントのON/OFFはお客様宛てと共通） */
function queueAdminEmail(event, subject, text) {
const s = normalizeEmailSettings();
if (!s.adminEmail) return false;
return queueEmail({ event, to: s.adminEmail, subject: '\u3010\u5e97\u8217\u901a\u77e5\u3011' + subject, text});
}

/* ---- 会員登録時のメール認証コード ----
登録フォーム送信時に6桁コードをメールで送り、正しいコード入力で初めて会員を作成する。
設定「会員登録時のメール認証」（settings.emailVerifyOnRegister、初期値ON）がONでも、
Resendが未設定／無効／送信元未設定の間は自動でバイパスし、従来どおり認証なしで
登録できる（複製先でメール設定が無いまま登録が止まらないため）。その状態は管理画面の
メール通知カードに注意表示する。ログイン時のコード（2段階認証）は従来どおり無し。
コードはハッシュのみ保存し、メール本文・送信ログ・公開API・管理画面には出さない。
仮登録（pendingRegistrations）はパスワードをハッシュ化した状態で30分だけ保持する */
function regVerifySettingEnabled() {
return!(db && db.settings) || db.settings.emailVerifyOnRegister!== false;
}
function regVerifyActive() {
if (!regVerifySettingEnabled()) return false;
const s = normalizeEmailSettings();
return!!(s.enabled && s.apiKey && s.fromAddress);
}
function regVerifyBypassed() {
return regVerifySettingEnabled() &&!regVerifyActive();
}
function regVerifyCodeTtlMs() {
const v = Number(process.env.REG_VERIFY_CODE_TTL_MS);
return Number.isFinite(v) && v > 0? v: 10 * 60 * 1000; // コード有効期限10分（環境変数はテスト用）
}
function regVerifyPendingTtlMs() {
const v = Number(process.env.REG_VERIFY_PENDING_TTL_MS);
return Number.isFinite(v) && v > 0? v: 30 * 60 * 1000; // 仮登録の保持30分（環境変数はテスト用）
}
function regVerifyResendCooldownMs() {
const v = Number(process.env.REG_VERIFY_RESEND_COOLDOWN_MS);
return Number.isFinite(v) && v >= 0 && process.env.REG_VERIFY_RESEND_COOLDOWN_MS!== undefined? v: 60 * 1000; // 再送は60秒間隔（環境変数はテスト用）
}
const REG_VERIFY_MAX_ATTEMPTS = 5; // コード入力は5回まで
const REG_VERIFY_MAX_SENDS = 5; // 1つの仮登録への送信は5通まで
function ensurePendingRegistrations() {
if (!Array.isArray(db.pendingRegistrations)) db.pendingRegistrations = [];
const now = Date.now();
db.pendingRegistrations = db.pendingRegistrations.filter((p) =>
p && typeof p === 'object' && typeof p.id === 'string' && typeof p.email === 'string'
&& p.profile && typeof p.profile === 'object' && typeof p.profile.passHash === 'string'
&& typeof p.codeHash === 'string' && Number(p.expiresAt) > now);
return db.pendingRegistrations;
}
function regVerifyCodeHash(pendingId, code) {
return crypto.createHash('sha256').update(String(pendingId) + ':' + String(code)).digest('hex');
}
/* コード送信のレート制限（メールアドレスごと1時間5通／IPごと1時間20通）。
記録はメモリ上のみで、コード自体は記録しない */
const regVerifySendLog = new Map();
function regVerifyRateLimited(req, email) {
const now = Date.now();
const fwd = String((req && req.headers && req.headers['x-forwarded-for']) || '').split(',')[0].trim();
const ip = fwd || String((req && req.socket && req.socket.remoteAddress) || 'unknown');
const keys = [['mail:' + String(email).toLowerCase(), 5], ['ip:' + ip, 20]];
for (const [key, limit] of keys) {
const arr = (regVerifySendLog.get(key) || []).filter((t) => now - t < 60 * 60 * 1000);
regVerifySendLog.set(key, arr);
if (arr.length >= limit) return true;
}
for (const [key] of keys) regVerifySendLog.get(key).push(now);
return false;
}
/* 認証コードを1通送る。結果をその場で返し、失敗したら登録を進めない。
送信ログには宛先・件名・成否だけを残し、コードは絶対に入れない */
async function sendRegisterVerifyCode(email, code) {
const s = normalizeEmailSettings();
const shop = (db.settings && db.settings.shopName) || 'カードショップ';
const fromName = (s.fromName || shop).replace(/[<>"\r\n]/g, '').trim() || shop;
const minutes = Math.max(1, Math.round(regVerifyCodeTtlMs() / 60000));
const subject = '会員登録の認証コード';
const text = shop + ' の会員登録ありがとうございます。\n\n'
+ '認証コード：' + code + '\n\n'
+ 'サイトの登録画面にこの6桁のコードを入力してください。\n'
+ 'コードの有効期限は' + minutes + '分です。期限を過ぎた場合は、登録画面の「コードを再送する」から新しいコードを受け取ってください。\n\n'
+ '※このメールに心当たりがない場合は、無視してください。登録は完了しません。\n'
+ '※認証コードを他の人に教えないでください。\n\n――\n' + shop + '\n※このメールは送信専用です。\n';
const html = '<div style="font-family:sans-serif;line-height:1.7;color:#222">'
+ emailEsc(text).replace(/\n/g, '<br>') + '</div>';
try {
const r = await resendSendOnce({
from: fromName + ' <' + s.fromAddress.trim() + '>', to: [email], subject, text, html,
});
emailLogPush({ at: new Date().toISOString(), event: 'registerVerify', to: email, subject, ok: true, id: r.id || '', error: ''});
return { ok: true};
} catch (e) {
const error = String((e && e.message) || e);
emailLogPush({ at: new Date().toISOString(), event: 'registerVerify', to: email, subject, ok: false, id: '', error});
return { ok: false, error};
}
}
/* 仮登録へ新しいコードを発行して送る。送信できたときだけコード・送信回数を確定する */
async function issueRegisterVerifyCode(req, pending) {
if (regVerifyRateLimited(req, pending.email)) {
return { ok: false, status: 429, error: '認証コードの送信回数が上限に達しました。時間をおいて再度お試しください'};
}
const code = String(crypto.randomInt(0, 1000000)).padStart(6, '0');
const sent = await sendRegisterVerifyCode(pending.email, code);
if (!sent.ok) {
return { ok: false, status: 502, error: '認証コードの送信に失敗しました。メールアドレスをご確認のうえ、再度お試しください'};
}
pending.codeHash = regVerifyCodeHash(pending.id, code);
pending.codeExpiresAt = Date.now() + regVerifyCodeTtlMs();
pending.lastSentAt = Date.now();
pending.sendCount = (Number(pending.sendCount) || 0) + 1;
pending.attempts = 0;
return { ok: true};
}
function regVerifyWaitSeconds(pending) {
const wait = Math.ceil((Number(pending.lastSentAt || 0) + regVerifyResendCooldownMs() - Date.now()) / 1000);
return wait > 0? wait: 0;
}
/* 登録の開始：認証が有効なら仮登録を作ってコードを送り、無効・バイパス時はその場で登録する */
async function startRegistration(req, res, profile) {
if (!regVerifyActive()) {
const m = completeRegistration(profile, null);
return send(res, 200, { ok: true, token: createSession('member', m.id), member: memberPublic(m)});
}
if (!emailAddrOk(profile.email)) {
return send(res, 400, { ok: false, error: 'メールアドレスの形式が正しくありません'});
}
const pendings = ensurePendingRegistrations();
let pending = pendings.find((p) => p.email === profile.email) || null;
if (pending) {
const wait = regVerifyWaitSeconds(pending);
if (wait > 0) {
return send(res, 429, { ok: false, error: '認証コードを送信済みです。' + wait + '秒ほど待ってから再送してください', verificationRequired: true, email: profile.email, retryAfterSeconds: wait});
}
if ((Number(pending.sendCount) || 0) >= REG_VERIFY_MAX_SENDS) {
return send(res, 429, { ok: false, error: '認証コードの送信回数が上限に達しました。時間をおいて最初から登録し直してください'});
}
pending.profile = profile; // 入力し直した内容で仮登録を更新する
pending.expiresAt = Date.now() + regVerifyPendingTtlMs();
} else {
pending = {
id: uid(), email: profile.email, profile, codeHash: '', codeExpiresAt: 0,
attempts: 0, sendCount: 0, lastSentAt: 0,
createdAt: new Date().toISOString(), expiresAt: Date.now() + regVerifyPendingTtlMs(),
};
pendings.push(pending);
}
const issued = await issueRegisterVerifyCode(req, pending);
if (!issued.ok) {
// 送れなかった仮登録は残さない（再送で使える既存の仮登録は、旧コードのまま残す）
if (!pending.sendCount) db.pendingRegistrations = pendings.filter((p) => p!== pending);
saveDB();
return send(res, issued.status, { ok: false, error: issued.error});
}
saveDB();
return send(res, 200, {
ok: true, verificationRequired: true, email: profile.email,
codeExpiresInMinutes: Math.max(1, Math.round(regVerifyCodeTtlMs() / 60000)),
resendAfterSeconds: Math.round(regVerifyResendCooldownMs() / 1000),
});
}
route('POST', '/api/member/register/verify', async (req, res) => {
const b = await readBody(req);
const email = String(b.email || '').trim();
const code = String(b.code || '').trim();
const pendings = ensurePendingRegistrations();
const pending = pendings.find((p) => p.email === email) || null;
if (!pending) {
saveDB();
return send(res, 400, { ok: false, error: '登録手続きが見つかりません（有効期限切れの可能性があります）。最初から登録し直してください'});
}
if (!/^\d{6}$/.test(code)) return send(res, 400, { ok: false, error: '6桁の認証コードを入力してください'});
if (Date.now() > Number(pending.codeExpiresAt || 0)) {
return send(res, 400, { ok: false, error: '認証コードの有効期限が切れています。「コードを再送する」から新しいコードを受け取ってください'});
}
const expected = Buffer.from(pending.codeHash, 'hex');
const actual = Buffer.from(regVerifyCodeHash(pending.id, code), 'hex');
const match = expected.length === actual.length && crypto.timingSafeEqual(expected, actual);
if (!match) {
pending.attempts = (Number(pending.attempts) || 0) + 1;
if (pending.attempts >= REG_VERIFY_MAX_ATTEMPTS) {
db.pendingRegistrations = pendings.filter((p) => p!== pending);
saveDB();
return send(res, 400, { ok: false, error: '認証コードの入力回数が上限に達しました。最初から登録し直してください'});
}
saveDB();
return send(res, 400, { ok: false, error: '認証コードが違います。あと' + (REG_VERIFY_MAX_ATTEMPTS - pending.attempts) + '回入力できます'});
}
if (memberEmailTaken(pending.email)) {
db.pendingRegistrations = pendings.filter((p) => p!== pending);
saveDB();
return send(res, 400, { ok: false, error: 'そのメールアドレスは登録済みです'});
}
const profile = pending.profile;
db.pendingRegistrations = pendings.filter((p) => p!== pending); // コードは1回だけ使える
const m = completeRegistration(profile, new Date().toISOString());
send(res, 200, { ok: true, token: createSession('member', m.id), member: memberPublic(m)});
});
route('POST', '/api/member/register/resend', async (req, res) => {
const b = await readBody(req);
const email = String(b.email || '').trim();
const pendings = ensurePendingRegistrations();
const pending = pendings.find((p) => p.email === email) || null;
if (!pending) {
saveDB();
return send(res, 400, { ok: false, error: '登録手続きが見つかりません（有効期限切れの可能性があります）。最初から登録し直してください'});
}
const wait = regVerifyWaitSeconds(pending);
if (wait > 0) {
return send(res, 429, { ok: false, error: '再送は' + wait + '秒後にできます', retryAfterSeconds: wait});
}
if ((Number(pending.sendCount) || 0) >= REG_VERIFY_MAX_SENDS) {
return send(res, 429, { ok: false, error: '認証コードの送信回数が上限に達しました。時間をおいて最初から登録し直してください'});
}
pending.expiresAt = Date.now() + regVerifyPendingTtlMs();
const issued = await issueRegisterVerifyCode(req, pending);
if (!issued.ok) { saveDB(); return send(res, issued.status, { ok: false, error: issued.error});}
saveDB();
send(res, 200, {
ok: true, verificationRequired: true, email,
codeExpiresInMinutes: Math.max(1, Math.round(regVerifyCodeTtlMs() / 60000)),
resendAfterSeconds: Math.round(regVerifyResendCooldownMs() / 1000),
});
});

const emailYen = (n) => '¥' + yen(n).toLocaleString('ja-JP');

/* メール通知設定 API（店舗管理のみ）。キーは再表示しない */
route('GET', '/api/admin/email', async (req, res) => {
if (!needAdmin(req, res)) return;
send(res, 200, { ok: true, email: emailSettingsView()});
});
route('PUT', '/api/admin/email', async (req, res) => {
if (!needAdmin(req, res)) return;
const b = await readBody(req);
const s = normalizeEmailSettings();
if (b.clearKey === true) s.apiKey = '';
else if (b.apiKey!== undefined && String(b.apiKey).trim()!== '') {
const key = String(b.apiKey).trim();
if (!/^re_[A-Za-z0-9_-]+$/.test(key)) return send(res, 400, { ok: false, error: 'ResendのAPIキー（re_…）を入力してください'});
s.apiKey = key;
}
if (b.enabled!== undefined) s.enabled =!!b.enabled;
if (b.registerVerifyEnabled!== undefined) db.settings.emailVerifyOnRegister =!!b.registerVerifyEnabled; // 会員登録時のメール認証
if (b.fromName!== undefined) s.fromName = String(b.fromName).replace(/[<>"\r\n]/g, '').trim().slice(0, 60);
if (b.fromAddress!== undefined) {
const v = String(b.fromAddress).trim();
if (v &&!emailAddrOk(v)) return send(res, 400, { ok: false, error: '送信元メールアドレスの形式が正しくありません'});
s.fromAddress = v;
}
if (b.adminEmail!== undefined) {
const v = String(b.adminEmail).trim();
if (v &&!emailAddrOk(v)) return send(res, 400, { ok: false, error: '店舗宛て通知先メールアドレスの形式が正しくありません'});
s.adminEmail = v;
}
if (b.siteUrl!== undefined) {
const v = String(b.siteUrl).trim().replace(/\/+$/, '');
if (v &&!/^https?:\/\/[^\s]+$/.test(v)) return send(res, 400, { ok: false, error: 'サイトURLは https:// から始まるURLで入力してください'});
s.siteUrl = v;
}
if (b.events!== undefined) {
if (!b.events || typeof b.events!== 'object') return send(res, 400, { ok: false, error: 'イベント設定が不正です'});
for (const k of EMAIL_EVENT_KEYS) if (b.events[k]!== undefined) s.events[k] =!!b.events[k];
}
if (s.enabled && (!s.apiKey ||!s.fromAddress)) {
return send(res, 400, { ok: false, error: '有効にするには、ResendのAPIキーと送信元メールアドレスの設定が必要です'});
}
saveDB();
send(res, 200, { ok: true, email: emailSettingsView()});
});
/* テスト送信：保存済み設定で指定アドレスへ1通送り、結果をその場で返す（無効中でも送れる） */
route('POST', '/api/admin/email/test', async (req, res) => {
if (!needAdmin(req, res)) return;
const b = await readBody(req);
const s = normalizeEmailSettings();
const to = String(b.to || s.adminEmail || '').trim();
if (!emailAddrOk(to)) return send(res, 400, { ok: false, error: 'テスト送信先のメールアドレスを入力してください'});
if (!s.apiKey) return send(res, 400, { ok: false, error: '先にResendのAPIキーを保存してください'});
if (!s.fromAddress) return send(res, 400, { ok: false, error: '先に送信元メールアドレスを保存してください'});
const shop = (db.settings && db.settings.shopName) || 'カードショップ';
const result = await new Promise((resolve) => {
const queued = queueEmail({
event: 'test', to, force: true,
subject: '\u3010' + shop + '\u3011メール通知のテスト送信',
text: shop + ' のメール通知テストです。\nこのメールが届いていれば、送信設定は正しくできています。',
onDone: (ok, err) => resolve({ ok, error: err? String(err.message || err): ''}),
});
if (!queued) resolve({ ok: false, error: '送信キューに入れられませんでした'});
});
if (!result.ok) return send(res, 400, { ok: false, sent: false, error: 'テスト送信に失敗しました：' + result.error, email: emailSettingsView()});
send(res, 200, { ok: true, sent: true, email: emailSettingsView()});
});

/* ---- メール通知：販売サイトのイベント ---- */
function orderCustomerEmail(order) {
const member = order && order.memberId? db.members.find((x) => x.id === order.memberId): null;
if (member) return member.withdrawn? '': String(member.email || '');
return String((order && order.customer && order.customer.email) || '');
}
function orderItemsText(order) {
return (order.items || []).map((it) => '・' + it.name + ' ×' + it.qty + '（' + emailYen(it.unitPrice) + '）').join('\n');
}
/* 会員登録完了（登録ありがとう）メール。completeRegistration 経由の本登録のみで送り、
相手サイトからの自動作成（会員同期）では送らない（二重送信防止）。
パスワード等の機密情報は含めない。サイトURLは queueEmail のフッターで付く */
function emailMemberRegistered(member) {
const shop = db.settings.shopName || 'カードショップ';
queueEmail({
event: 'memberRegistered', to: member.email,
subject: '会員登録ありがとうございます（' + shop + '）',
text: (member.name ? member.name + ' 様\n\n' : '') + '会員登録ありがとうございます。登録が完了しました。\n\n'
+ '会員番号：' + (member.memberNumber || '') + '\n'
+ '\nお買い物でポイントが貯まり、購入実績に応じてランクが上がります。ランクが上がるほどお得になります。'
+ '\nポイント残高・ランク・注文状況はサイトのマイページからご確認いただけます。'
+ '\n\n今後ともよろしくお願いいたします。',
});
}
function emailOrderReceived(order) {
const shop = db.settings.shopName || 'カードショップ';
const text = 'ご注文ありがとうございます。\n\n注文番号：' + order.number + '\n'
+ orderItemsText(order) + '\n合計：' + emailYen(order.total)
+ (deliveryTimeSlotText(order)? '\n' + deliveryTimeSlotText(order): '')
+ (order.paid? '\nお支払い：完了しています。': '\nお支払いが完了するまで在庫は確保されません。お早めにお支払いください。')
+ '\n\n注文状況はサイトのマイページ、または「注文状況確認」（注文番号＋電話番号）からご確認いただけます。';
queueEmail({ event: 'orderReceived', to: orderCustomerEmail(order), subject: '\u3010' + shop + '\u3011ご注文を受け付けました（' + order.number + '）', text});
queueAdminEmail('orderReceived', '新しい注文 ' + order.number,
'新しい注文が入りました。\n\n注文番号：' + order.number + '\nお客様：' + ((order.customer && order.customer.name) || '') + ' 様\n'
+ orderItemsText(order) + '\n合計：' + emailYen(order.total)
+ (deliveryTimeSlotText(order)? '\n' + deliveryTimeSlotText(order): '')
+ '\n管理画面でご確認ください。');
}
/* 支払い完了メール（購入明細）。ポイント付与・ランクアップは別メールにせず
この明細に同梱する（メールが増えすぎるため）。呼び出し側は全て
grantOnlineOrderPoints の後に呼ぶので、付与分・残高は確定後の値。
ランクアップは「この注文を除いたランク」と現在のランクの比較で判定する。
ゲスト・付与なしの場合はポイント行を出さない */
function emailOrderPaid(order) {
const shop = db.settings.shopName || 'カードショップ';
let pointText = '';
const member = orderMember(order);
if (member) {
const granted = (!order.pointsGrantRevokedAt && Number(order.pointsGranted) > 0) ? Number(order.pointsGranted) : 0;
if (granted > 0) {
pointText += '\n今回付与されたポイント：' + granted.toLocaleString('ja-JP') + ' pt'
+ '\n現在のポイント残高：' + pointBalanceOf(member.id).toLocaleString('ja-JP') + ' pt';
}
const before = rankForMember(member.id, order.id);
const after = rankForMember(member.id);
if (after.level > before.level) {
pointText += '\n\nおめでとうございます！会員ランクが「' + rankDisplayName(after.tier) + '」に上がりました。';
}
}
queueEmail({
event: 'orderPaid', to: orderCustomerEmail(order),
subject: '\u3010' + shop + '\u3011お支払いを確認しました（' + order.number + '）',
text: 'お支払いありがとうございます。入金を確認しました。\n\n注文番号：' + order.number + '\n'
+ orderItemsText(order) + '\n合計：' + emailYen(order.total)
+ (pointText ? '\n' + pointText : '')
+ '\n\n発送の準備ができましたら、あらためてお知らせいたします。',
});
}
function emailOrderShipped(order) {
const shop = db.settings.shopName || 'カードショップ';
queueEmail({
event: 'orderShipped', to: orderCustomerEmail(order),
subject: '\u3010' + shop + '\u3011商品を発送しました（' + order.number + '）',
text: 'ご注文の商品を発送しました。\n\n注文番号：' + order.number
+ '\n配送方法：' + (order.deliveryMethodName || '')
+ (deliveryTimeSlotText(order)? '\n' + deliveryTimeSlotText(order): '')
+ (order.trackingNumber? '\n追跡番号：' + order.trackingNumber: '')
+ '\n\n到着まで今しばらくお待ちください。',
});
}
function emailOrderAutoCancelled(order, body) {
const shop = db.settings.shopName || 'カードショップ';
queueEmail({
event: 'orderAutoCancelled', to: orderCustomerEmail(order),
subject: '\u3010' + shop + '\u3011注文キャンセルのお知らせ（' + order.number + '）',
text: String(body || ('注文 ' + order.number + ' は自動的にキャンセルとなりました。')),
});
}
function emailAdditionalCharge(order, charge) {
const shop = db.settings.shopName || 'カードショップ';
queueEmail({
event: 'additionalCharge', to: orderCustomerEmail(order),
subject: '\u3010' + shop + '\u3011追加請求のお願い（注文番号 ' + order.number + '）',
text: 'ご注文ありがとうございます。\n注文番号 ' + order.number + ' につきまして、' + charge.reason + 'として '
+ emailYen(charge.amount) + ' の追加請求をお願いいたします。\n\n'
+ 'お支払いは、注文詳細（マイページ、または注文状況の確認）の「追加分を支払う」ボタンからお願いいたします。\n'
+ 'サイト内にメッセージも送っておりますので、あわせてご確認ください。',
});
}
/* 店舗からのメッセージ（自動送信分＝追加請求・強制キャンセルは専用イベントで送るため、
ここでは店舗が手で送った分だけを対象にする） */
function emailShopMessage(thread, body) {
const shop = db.settings.shopName || 'カードショップ';
const member = thread.memberId? db.members.find((x) => x.id === thread.memberId): null;
const to = member? (member.withdrawn? '': member.email): thread.email;
queueEmail({
event: 'shopMessage', to,
subject: '\u3010' + shop + '\u3011' + (thread.subject || '店舗からのメッセージ'),
text: shop + ' からメッセージが届いています。\n\n' + String(body || '')
+ '\n\n返信はサイト内のメッセージ（マイページ、または注文状況の確認）からお願いいたします。',
});
}
/* オークション：最高額入札者が抜かれた時／即決で終了した時に前の最高額入札者へ。
入札者の実名・入札額の内訳は出さない（現在価格と終了時刻だけ） */
function auctionDateText(iso) {
const d = new Date(iso);
if (isNaN(d.getTime())) return '';
return d.toLocaleString('ja-JP', { timeZone: 'Asia/Tokyo', month: 'numeric', day: 'numeric', hour: '2-digit', minute: '2-digit' });
}
function emailAuctionOutbid(a, prevTop, ended) {
const member = db.members.find((x) => x.id === prevTop.memberId);
if (!member || member.withdrawn) return;
const shop = db.settings.shopName || 'カードショップ';
queueEmail({
event: 'auctionOutbid', to: member.email,
subject: '【' + shop + '】オークションで入札額を上回られました（' + a.title + '）',
text: (member.name ? member.name + ' 様\n\n' : '')
+ 'ご入札中のオークションで、他の方の入札があなたの入札額を上回りました。\n\n'
+ '商品：' + a.title + '\n'
+ '現在価格：' + emailYen(auctionCurrentPrice(a)) + '\n'
+ (ended
? '\nこのオークションは即決により終了しました。ご入札ありがとうございました。'
: '終了予定：' + auctionDateText(a.endsAt) + '\n\n再入札はサイトのオークション画面からお願いいたします。'),
});
}
/* オークション落札（確定時に一度だけ）。購入手続きはマイページから、期限は確定から7日 */
function emailAuctionWon(a, top) {
const member = db.members.find((x) => x.id === top.memberId);
if (!member || member.withdrawn) return;
const shop = db.settings.shopName || 'カードショップ';
queueEmail({
event: 'auctionWon', to: member.email,
subject: '【' + shop + '】オークション落札のお知らせ（' + a.title + '）',
text: (member.name ? member.name + ' 様\n\n' : '')
+ 'おめでとうございます。オークションを落札しました。\n\n'
+ '商品：' + a.title + '\n'
+ '落札価格：' + emailYen(top.amount) + '\n'
+ (a.prizeExpiresAt ? '購入手続き期限：' + auctionDateText(a.prizeExpiresAt) + ' まで\n' : '')
+ '\n購入手続きはサイトのマイページ「入札・落札一覧」からお願いいたします。'
+ '\n送料等は購入手続きの画面でご確認ください。',
});
}



/* ---- サイト連携（買取⇔販売：在庫・会員ランク・ポイント） ----
   相手サイトと共有秘密トークンで認証し、イベントを送り合う。
   送信は永続アウトボックス経由で、相手が落ちていても業務（会計・査定・支払い）は止まらず、
   復旧後に自動再送される。受信はイベントIDで冪等化し、二重在庫・二重ポイント・二重実績を防ぐ。
   会員連携ON時は会員アカウント統一のためパスワードハッシュ（平文は決して送らない）だけを
   共有秘密で認証した相手サイトへ同期する。本人確認書類・口座情報は絶対に同期しない。 */
const LINK_SITE = 'ec';
function defaultLinkSettings() {
  return {
    peerUrl: '', secret: '', inventoryEnabled: false, memberEnabled: false,
    markupPercent: 130, // EC: 買取原価に対する推奨販売価格の倍率（%）
    buybackPointsEnabled: false, buybackPointEarnAmount: 100, buybackPointEarnPoints: 1, // 買取: 支払い完了時のポイント付与
    lastSyncAt: null, lastError: '', peerName: '',
  };
}
function ensureLink() {
  if (!db.settings || typeof db.settings !== 'object') db.settings = {};
  const cur = (db.settings.link && typeof db.settings.link === 'object') ? db.settings.link : {};
  db.settings.link = Object.assign(defaultLinkSettings(), cur);
  const L = db.settings.link;
  if (typeof L.peerUrl !== 'string') L.peerUrl = '';
  if (typeof L.secret !== 'string') L.secret = '';
  L.inventoryEnabled = L.inventoryEnabled === true;
  L.memberEnabled = L.memberEnabled === true;
  if (!Number.isInteger(L.markupPercent) || L.markupPercent < 1 || L.markupPercent > 10000) L.markupPercent = 130;
  L.buybackPointsEnabled = L.buybackPointsEnabled === true;
  if (!Number.isInteger(L.buybackPointEarnAmount) || L.buybackPointEarnAmount < 1) L.buybackPointEarnAmount = 100;
  if (!Number.isInteger(L.buybackPointEarnPoints) || L.buybackPointEarnPoints < 1) L.buybackPointEarnPoints = 1;
  if (!Array.isArray(db.linkOutbox)) db.linkOutbox = [];
  if (!Array.isArray(db.linkInboxIds)) db.linkInboxIds = [];
  if (!Array.isArray(db.linkSentIds)) db.linkSentIds = [];
  if (!Array.isArray(db.linkActivity)) db.linkActivity = [];
  if (!Array.isArray(db.linkStockMirror)) db.linkStockMirror = [];
  if (!Array.isArray(db.linkSsoTokens)) db.linkSsoTokens = [];
  if (!Array.isArray(db.pointLedger)) db.pointLedger = [];
  return L;
}
function linkSettings() { return ensureLink(); }
function linkConfigured() { const L = linkSettings(); return !!(L.peerUrl && L.secret); }
function linkPeerUrlValid(raw) {
  try {
    const u = new URL(String(raw || '').trim());
    const local = ['localhost', '127.0.0.1', '::1'].includes(u.hostname);
    if (u.protocol !== 'https:' && !(u.protocol === 'http:' && local)) return null;
    if (u.username || u.password) return null;
    return (u.origin + u.pathname).replace(/\/+$/, '');
  } catch { return null; }
}
function linkAdminView() {
  const L = linkSettings();
  return {
    site: LINK_SITE, peerUrl: L.peerUrl, secretSet: !!L.secret,
    secretLast4: L.secret ? L.secret.slice(-4) : '',
    inventoryEnabled: L.inventoryEnabled, memberEnabled: L.memberEnabled,
    markupPercent: L.markupPercent,
    buybackPointsEnabled: L.buybackPointsEnabled,
    buybackPointEarnAmount: L.buybackPointEarnAmount, buybackPointEarnPoints: L.buybackPointEarnPoints,
    lastSyncAt: L.lastSyncAt, lastError: L.lastError, peerName: L.peerName,
    pending: db.linkOutbox.length,
    pendingEvents: db.linkOutbox.slice(0, 50).map((e) => ({ eventId: e.eventId, type: e.type, attempts: e.attempts, lastError: e.lastError || '', createdAt: e.createdAt })),
    stockMirror: LINK_SITE === 'buyback' ? db.linkStockMirror : undefined,
  };
}
const LINK_MEMBER_TYPES = ['activity', 'points', 'profile', 'withdrawn', 'member-upsert'];
const LINK_INVENTORY_TYPES = ['inventory-in', 'inventory-reversal', 'inventory-reduce', 'stock-update', 'inventory-shelf'];
function linkTypeEnabled(type) {
  const L = linkSettings();
  if (LINK_MEMBER_TYPES.includes(type)) return L.memberEnabled;
  if (LINK_INVENTORY_TYPES.includes(type)) return L.inventoryEnabled;
  return false;
}
function enqueueLinkEvent(type, payload, eventId) {
  try {
    ensureLink();
    if (!linkConfigured() || !linkTypeEnabled(type)) return null;
    const id = String(eventId || (LINK_SITE + '-' + type + '-' + uid()));
    if (db.linkSentIds.includes(id)) return null;
    if (db.linkOutbox.some((e) => e.eventId === id)) return null;
    const ev = { eventId: id, type, payload: payload || {}, attempts: 0, nextRetryAt: 0, lastError: '', createdAt: new Date().toISOString() };
    db.linkOutbox.push(ev);
    saveDB();
    setImmediate(() => { processLinkOutbox().catch(() => {}); });
    return ev;
  } catch (e) { console.error('連携イベントのキュー投入に失敗しました:', e); return null; }
}
function linkHttpPost(urlStr, secret, bodyObj) {
  return new Promise((resolve, reject) => {
    let u;
    try { u = new URL(urlStr); } catch (e) { return reject(e); }
    const body = JSON.stringify(bodyObj);
    const lib = u.protocol === 'https:' ? https : http;
    const req = lib.request({
      hostname: u.hostname, port: u.port ? Number(u.port) : (u.protocol === 'https:' ? 443 : 80),
      path: u.pathname + u.search, method: 'POST', timeout: 8000,
      headers: { 'Content-Type': 'application/json', 'Content-Length': Buffer.byteLength(body), 'x-link-secret': secret },
    }, (res) => {
      let data = '';
      res.on('data', (c) => { data += c; if (data.length > 200000) req.destroy(); });
      res.on('end', () => {
        let parsed = null;
        try { parsed = JSON.parse(data); } catch {}
        if (res.statusCode >= 200 && res.statusCode < 300 && parsed && parsed.ok) resolve(parsed);
        else reject(new Error((parsed && parsed.error) || ('相手サイトがエラー（' + res.statusCode + '）を返しました')));
      });
    });
    req.on('timeout', () => req.destroy(new Error('相手サイトへの接続がタイムアウトしました')));
    req.on('error', reject);
    req.end(body);
  });
}
let linkProcessing = false;
async function processLinkOutbox(force) {
  if (linkProcessing) return;
  ensureLink();
  if (!linkConfigured()) return;
  linkProcessing = true;
  try {
    const L = linkSettings();
    const base = linkPeerUrlValid(L.peerUrl);
    if (!base) { L.lastError = '相手サイトURLが不正です（httpsのみ。localhostのみhttp可）'; saveDB(); return; }
    for (const ev of [...db.linkOutbox]) {
      if (!force && ev.nextRetryAt && ev.nextRetryAt > Date.now()) continue;
      try {
        await linkHttpPost(base + '/api/link/event', L.secret, { eventId: ev.eventId, type: ev.type, payload: ev.payload, source: LINK_SITE });
        db.linkOutbox = db.linkOutbox.filter((e) => e.eventId !== ev.eventId);
        db.linkSentIds.push(ev.eventId);
        if (db.linkSentIds.length > 2000) db.linkSentIds = db.linkSentIds.slice(-2000);
        L.lastSyncAt = new Date().toISOString(); L.lastError = '';
      } catch (e) {
        ev.attempts = (ev.attempts || 0) + 1;
        ev.lastError = String(e && e.message || e).slice(0, 300);
        ev.nextRetryAt = Date.now() + Math.min(300, 5 * Math.pow(2, Math.min(ev.attempts, 6))) * 1000;
        L.lastError = ev.lastError;
      }
      saveDB();
    }
  } finally { linkProcessing = false; }
}
const linkTimer = setInterval(() => { processLinkOutbox().catch(() => {}); }, 15000);
if (linkTimer.unref) linkTimer.unref();
const linkRate = new Map();
function linkAuth(req, res) {
  ensureLink();
  const ip = String(req.socket && req.socket.remoteAddress || 'unknown');
  const now = Date.now();
  const bucket = linkRate.get(ip) || { start: now, count: 0, fails: 0 };
  if (now - bucket.start > 60000) { bucket.start = now; bucket.count = 0; bucket.fails = 0; }
  bucket.count += 1;
  linkRate.set(ip, bucket);
  if (bucket.count > 600 || bucket.fails > 60) { send(res, 429, { ok: false, error: '連携リクエストが多すぎます' }); return false; }
  const secret = linkSettings().secret;
  const given = String(req.headers['x-link-secret'] || '');
  const ok = !!secret && !!given && crypto.timingSafeEqual(
    crypto.createHash('sha256').update(given).digest(),
    crypto.createHash('sha256').update(secret).digest());
  if (!ok) { bucket.fails += 1; send(res, 401, { ok: false, error: '連携トークンが正しくありません' }); return false; }
  return true;
}
function linkEmailKey(email) { return String(email || '').trim().toLowerCase(); }
function linkPeerActivity(email) {
  ensureLink();
  const key = linkEmailKey(email);
  let count = 0, amount = 0;
  if (!key) return { count, amount };
  for (const a of db.linkActivity) {
    if (linkEmailKey(a.email) === key) { count += Number(a.countDelta) || 0; amount += Number(a.amountDelta) || 0; }
  }
  return { count: Math.max(0, count), amount: Math.max(0, amount) };
}
function linkEnqueueActivity(member, countDelta, amountDelta, refId) {
  if (!member || !member.email) return;
  enqueueLinkEvent('activity', { email: member.email, countDelta, amountDelta, source: LINK_SITE, refId },
    LINK_SITE + '-activity-' + refId + (countDelta < 0 ? '-reversal' : ''));
}
function linkEnqueueProfile(member) {
  if (!member || !member.email || member.withdrawn) return;
  enqueueLinkEvent('profile', {
    email: member.email, name: member.name || '', phone: member.phone || '',
    address: member.address || '', postal: member.postal || '', prefecture: member.prefecture || '',
  }, LINK_SITE + '-profile-' + member.id + '-' + Date.now());
}
function linkEnqueueWithdrawn(email) {
  if (!email) return;
  enqueueLinkEvent('withdrawn', { email }, LINK_SITE + '-withdrawn-' + sha256(linkEmailKey(email)).slice(0, 24) + '-' + Date.now());
}
/* ---- 会員アカウント統一（member-upsert / SSO） ----
   会員連携ON＋相手設定済みのときだけ有効。登録・ログイン・プロフィール変更で
   会員レコード（パスワードハッシュ含む）を相手サイトへ送り、相手側で作成／更新する。
   本人確認書類・口座情報は含めない。受信側は絶対に再送しない（ループ防止）。 */
function linkMemberPayload(member, reason) {
  const carry = rankCarryOf(member);
  return {
    email: member.email, passHash: member.passHash,
    name: member.name || '', phone: member.phone || '',
    postal: member.postal || '', prefecture: member.prefecture || '',
    address: member.address || '', nickname: member.nickname || '',
    // メール認証状態は実態を送る（相手に作成される場合に未認証会員を認証済みにしない）
    emailVerified: !!member.emailVerifiedAt, reason, updatedAt: new Date().toISOString(),
    // ランク繰越（複製用リセットで引き継いだ実績分）。受信側は会員を新規作成するときだけ
    // 設定し、既存会員には適用しない（linkApplyMemberUpsert のコメント参照）
    rankCarryCount: carry.count, rankCarryAmount: carry.amount,
  };
}
function linkEnqueueMemberUpsert(member, reason) {
  if (!member || !member.email || member.withdrawn || !member.passHash) return null;
  if (!linkConfigured() || !linkSettings().memberEnabled) return null;
  const payload = linkMemberPayload(member, reason);
  const ev = enqueueLinkEvent('member-upsert', payload,
    LINK_SITE + '-member-upsert-' + member.id + '-' + Date.now() + '-' + uid());
  if (ev) {
    // 送信済みマーカー：ログインのたびに送り直さない。連携OFF中は付けないので、
    // 後から連携を有効化したときのログインで初回同期される
    member.linkSyncHash = member.passHash;
    member.linkUpdatedAt = payload.updatedAt;
    saveDB();
  }
  return ev;
}
function linkPruneSsoTokens() {
  ensureLink();
  const now = Date.now();
  db.linkSsoTokens = db.linkSsoTokens.filter((t) => t && !t.used && Number(t.expiresAt) > now);
}
/* 退会時の匿名化（本人の退会と、相手サイトからの withdrawn 受信で共通）。
   注文・メッセージ・ポイント台帳の取引記録は残し、個人情報だけ消す。
   メールアドレス自体は消すが、相手サイトからの member-upsert で退会済み会員が
   復活しないよう、メールのハッシュだけを linkWithdrawnEmailHash に残す。
   ここでは連携イベントを一切送らない（送信は呼び出し側の責務）。 */
function anonymizeWithdrawnMember(m) {
  const emailKey = linkEmailKey(m.email);
  for (const o of db.orders) {
    if (o.memberId !== m.id) continue;
    o.customer = { name: WITHDRAWN_NAME, email: '', phone: '', postal: '', prefecture: '', address: '', note: '' };
    o.memberWithdrawn = true;
  }
  const myOrderIds = new Set(db.orders.filter((o) => o.memberId === m.id).map((o) => o.id));
  for (const t of ensureInquiries()) {
    if (t.memberId !== m.id && !(t.orderId && myOrderIds.has(t.orderId))) continue;
    t.name = WITHDRAWN_NAME; t.email = ''; t.phone = '';
    t.customerUnread = false; t.withdrawn = true;
  }
  // ポイントは退会で失効させる。失効分は points 連携イベントで送らない
  // （相手サイトは withdrawn 受信時に自サイト分を失効させるため、二重失効を防ぐ）
  const pointBalance = pointBalanceOf(m.id);
  if (pointBalance > 0) addPointEntry(m, 'void', -pointBalance, null, '退会により失効', null, { noLink: true });
  for (const e of db.pointLedger) if (e.memberId === m.id && e.type !== 'void') e.memo = '';
  m.name = WITHDRAWN_NAME;
  m.nickname = '';
  m.rankingHidden = false;
  for (const a of db.auctions) for (const bid of (a.bids || [])) if (bid.memberId === m.id) bid.nickname = '';
  if (emailKey) m.linkWithdrawnEmailHash = sha256(emailKey);
  m.email = ''; m.phone = ''; m.postal = ''; m.prefecture = ''; m.address = '';
  m.emailVerifiedAt = null;
  m.passHash = null;
  m.linkSyncHash = null; // パスワードハッシュのコピーも必ず破棄する
  m.withdrawn = true; m.withdrawnAt = new Date().toISOString();
  db.sessions = db.sessions.filter((s) => !(s.kind === 'member' && s.ownerId === m.id));
  ensureLink();
  if (emailKey) db.linkSsoTokens = db.linkSsoTokens.filter((t) => linkEmailKey(t.email) !== emailKey);
}
/* member-upsert 受信（SSO発行時の取り込みと共通）。検証に失敗したら例外、
   退会済み・古いデータは applied:false で返す。ここから連携イベントは送らない。 */
function linkApplyMemberUpsert(payload) {
  const emailRaw = String((payload && payload.email) || '').trim();
  const email = linkEmailKey(emailRaw);
  if (!email || email.length > 200 || !/^[^\s@]+@[^\s@]+$/.test(email)) throw new Error('メールアドレスが不正です');
  const passHash = payload.passHash;
  if (passHash !== undefined && passHash !== null && !/^[0-9a-f]+:[0-9a-f]{128}$/i.test(String(passHash))) {
    throw new Error('パスワード情報が不正です');
  }
  const nick = validateNickname(payload.nickname);
  if (nick.error) throw new Error(nick.error);
  const str = (v, n) => String(v == null ? '' : v).slice(0, n);
  // ランク繰越は不正値なら0として扱い、会員同期自体は止めない（上限は現実的な範囲で頭打ち）
  const carryCount = Number.isInteger(payload.rankCarryCount) && payload.rankCarryCount > 0
    ? Math.min(payload.rankCarryCount, 1000000) : 0;
  const carryAmount = Number.isInteger(payload.rankCarryAmount) && payload.rankCarryAmount > 0
    ? Math.min(payload.rankCarryAmount, 1000000000000) : 0;
  const updatedAt = (typeof payload.updatedAt === 'string' && payload.updatedAt) ? payload.updatedAt : new Date().toISOString();
  const member = db.members.find((m) => !m.withdrawn && linkEmailKey(m.email) === email);
  if (!member) {
    const withdrawnExists = db.members.some((x) => x.withdrawn && x.linkWithdrawnEmailHash && x.linkWithdrawnEmailHash === sha256(email));
    if (withdrawnExists) return { applied: false, reason: 'withdrawn' }; // 退会済み会員は復活させない
    if (!passHash) throw new Error('パスワード情報がありません');
    const now = new Date().toISOString();
    const created = {
      id: uid(), memberNumber: nextMemberNumber(),
      name: str(payload.name, 100), nickname: nick.value || '', email: emailRaw,
      phone: str(payload.phone, 50), postal: str(payload.postal, 20),
      prefecture: PREFECTURES.includes(payload.prefecture) ? payload.prefecture : '',
      address: str(payload.address, 300),
      passHash: String(passHash), createdAt: now, agreedAt: now,
      emailVerifiedAt: payload.emailVerified === false ? null : now,
      rankingHidden: false, withdrawn: false, withdrawnAt: null,
      rankCarryCount: carryCount, rankCarryAmount: carryAmount, // 新規作成時だけ繰越を設定する
      linkCreated: true, linkUpdatedAt: updatedAt, linkSyncHash: String(passHash),
    };
    db.members.push(created);
    return { applied: true, created: true };
  }
  // 一括同期（reason='bulk-sync'＋keepExistingPassword:true。買取側と共通の形式）：
  // 相手に既にある会員はプロフィール更新のみでパスワードは上書きしない
  // （このサイトの現行パスワードを保持する。パスワードの統一は従来どおり
  // 本人がログインしたときの member-upsert で行う）。
  // 管理者が明示的に実行した同期なので、古いデータ判定（stale）でも止めない。
  // ランク繰越（rankCarryCount/rankCarryAmount）は既存会員には適用しない：
  // 既にある会員は相手側の注文・連携実績（linkActivity）で同じ履歴を既に数えている
  // 可能性が高く、上書き・最大値採用のどちらでも二重計上になり得るため。
  // 繰越が効くのは相手に会員が無く新規作成される場合（複製先への一括同期など）だけ
  const bulkSync = payload.reason === 'bulk-sync';
  const keepExistingPassword = bulkSync || payload.keepExistingPassword === true;
  if (!bulkSync && payload.updatedAt && member.linkUpdatedAt && String(payload.updatedAt) < String(member.linkUpdatedAt)) {
    return { applied: false, reason: 'stale' };
  }
  if (passHash && !keepExistingPassword) member.passHash = String(passHash);
  if (payload.name !== undefined) member.name = str(payload.name, 100);
  if (payload.phone !== undefined) member.phone = str(payload.phone, 50);
  if (payload.postal !== undefined) member.postal = str(payload.postal, 20);
  if (payload.prefecture !== undefined) member.prefecture = PREFECTURES.includes(payload.prefecture) ? payload.prefecture : '';
  if (payload.address !== undefined) member.address = str(payload.address, 300);
  if (nick.value !== undefined) member.nickname = nick.value;
  if (payload.emailVerified === true && !member.emailVerifiedAt) member.emailVerifiedAt = new Date().toISOString();
  member.linkUpdatedAt = updatedAt;
  member.linkSyncHash = member.passHash;
  return { applied: true, created: false };
}
function linkApplyMemberEvent(type, payload) {
  if (type === 'member-upsert') return linkApplyMemberUpsert(payload || {});
  const email = linkEmailKey(payload && payload.email);
  if (!email || email.length > 200) throw new Error('メールアドレスが不正です');
  const member = db.members.find((m) => !m.withdrawn && linkEmailKey(m.email) === email);
  if (type === 'activity') {
    const countDelta = Number(payload.countDelta), amountDelta = Number(payload.amountDelta);
    if (!Number.isInteger(countDelta) || Math.abs(countDelta) > 1000 || !Number.isInteger(amountDelta) || Math.abs(amountDelta) > 1000000000) throw new Error('実績データが不正です');
    db.linkActivity.push({ email, countDelta, amountDelta, source: String(payload.source || '').slice(0, 20), refId: String(payload.refId || '').slice(0, 100), createdAt: new Date().toISOString() });
    return { applied: true };
  }
  if (type === 'points') {
    const points = Number(payload.points);
    if (!Number.isInteger(points) || points === 0 || Math.abs(points) > 10000000) throw new Error('ポイントデータが不正です');
    const entry = {
      id: uid(), memberId: member ? member.id : null, email,
      memberNumber: member ? (member.memberNumber || '') : '',
      type: ['grant', 'use', 'adjust', 'void'].includes(payload.pointType) ? payload.pointType : 'adjust',
      points, purchaseAmount: payload.purchaseAmount == null ? null : Number(payload.purchaseAmount),
      earnAmount: null, earnPoints: null,
      memo: String(payload.memo || '連携ポイント').slice(0, 200),
      balanceAfter: 0, createdAt: new Date().toISOString(),
      linkOrigin: String(payload.source || 'peer'), linkEventId: String(payload.refEventId || ''),
    };
    db.pointLedger.push(entry);
    entry.balanceAfter = member ? pointBalanceOf(member.id) : db.pointLedger.filter((e) => linkEmailKey(e.email) === email).reduce((s, e) => s + (Number(e.points) || 0), 0);
    return { applied: true, balance: entry.balanceAfter };
  }
  if (type === 'profile') {
    if (!member) return { applied: false, reason: '相手サイトに同じメールの会員がいません' };
    if (payload.name) member.name = String(payload.name).slice(0, 100);
    if (payload.phone) member.phone = String(payload.phone).slice(0, 50);
    if (payload.address !== undefined) member.address = String(payload.address || '').slice(0, 300);
    if (payload.postal !== undefined && 'postal' in member) member.postal = String(payload.postal || '').slice(0, 20);
    if (payload.prefecture !== undefined && 'prefecture' in member) member.prefecture = String(payload.prefecture || '').slice(0, 20);
    return { applied: true };
  }
  if (type === 'withdrawn') {
    if (!member) return { applied: false };
    // 相手サイトで退会したらこちらでも同じ匿名化を行う（注文・ポイント・セッション含む）。
    // 進行中注文があっても退会自体は相手側で確定済みのため、こちらでは止めない
    member.linkWithdrawnPeer = true; member.linkWithdrawnPeerAt = new Date().toISOString();
    anonymizeWithdrawnMember(member);
    return { applied: true };
  }
  throw new Error('不明な連携イベントです');
}
route('POST', '/api/link/ping', async (req, res) => {
  if (!linkAuth(req, res)) return;
  send(res, 200, { ok: true, site: LINK_SITE, shopName: db.settings.shopName || '' });
});
route('POST', '/api/link/event', async (req, res) => {
  if (!linkAuth(req, res)) return;
  const b = await readBody(req);
  const eventId = String(b.eventId || '').slice(0, 200);
  const type = String(b.type || '');
  if (!eventId || ![...LINK_MEMBER_TYPES, ...LINK_INVENTORY_TYPES].includes(type)) {
    return send(res, 400, { ok: false, error: '連携イベントが不正です' });
  }
  ensureLink();
  if (db.linkInboxIds.includes(eventId)) return send(res, 200, { ok: true, duplicate: true });
  if (!linkTypeEnabled(type)) return send(res, 400, { ok: false, error: 'この連携は相手サイトで無効です（在庫連携／会員連携を有効にしてください）' });
  try {
    const result = LINK_MEMBER_TYPES.includes(type)
      ? linkApplyMemberEvent(type, b.payload || {})
      : handleLinkInventoryEvent(type, b.payload || {});
    db.linkInboxIds.push(eventId);
    if (db.linkInboxIds.length > 5000) db.linkInboxIds = db.linkInboxIds.slice(-5000);
    const L = linkSettings();
    L.lastSyncAt = new Date().toISOString(); L.lastError = '';
    saveDB();
    send(res, 200, { ok: true, ...result });
  } catch (e) {
    send(res, 400, { ok: false, error: String(e && e.message || e).slice(0, 300) });
  }
});
/* SSOワンタイムトークン発行（相手サイト専用）：会員を取り込んでから60秒有効・1回限りの
   トークンを返す。トークン自体は保存せず SHA-256 ハッシュだけを残す */
route('POST', '/api/link/sso-issue', async (req, res) => {
  if (!linkAuth(req, res)) return;
  if (!linkSettings().memberEnabled) return send(res, 400, { ok: false, error: '会員連携が無効です' });
  const b = await readBody(req);
  let result;
  try { result = linkApplyMemberUpsert(b || {}); }
  catch (e) { return send(res, 400, { ok: false, error: String(e && e.message || e).slice(0, 300) }); }
  if (!result.applied && result.reason === 'withdrawn') {
    return send(res, 400, { ok: false, error: '退会済みの会員です' });
  }
  const email = linkEmailKey(b && b.email);
  const member = db.members.find((m) => !m.withdrawn && linkEmailKey(m.email) === email);
  if (!member) return send(res, 400, { ok: false, error: '会員を取り込めませんでした' });
  linkPruneSsoTokens();
  const token = crypto.randomBytes(32).toString('hex');
  db.linkSsoTokens.push({ tokenHash: sha256(token), email: member.email, expiresAt: Date.now() + 60000, used: false });
  saveDB();
  send(res, 200, { ok: true, token });
});
/* ログイン中の会員が相手サイトへ自動ログイン付きで移動するためのURLを発行する。
   相手に届かない場合は 502 を返し、画面側は通常のリンク移動にフォールバックする */
route('POST', '/api/member/sso-link', async (req, res) => {
  const m = needMember(req, res);
  if (!m) return;
  if (!linkConfigured() || !linkSettings().memberEnabled) {
    return send(res, 400, { ok: false, error: '会員連携が有効ではありません' });
  }
  const base = linkPeerUrlValid(linkSettings().peerUrl);
  if (!base) return send(res, 400, { ok: false, error: '相手サイトURLが不正です' });
  const payload = linkMemberPayload(m, 'sso');
  try {
    const r = await linkHttpPost(base + '/api/link/sso-issue', linkSettings().secret, payload);
    if (!r || !/^[0-9a-f]{64}$/.test(String(r.token || ''))) throw new Error('相手サイトからトークンを受け取れませんでした');
    m.linkSyncHash = m.passHash; m.linkUpdatedAt = payload.updatedAt; saveDB();
    send(res, 200, { ok: true, url: base + '/#sso=' + r.token });
  } catch (e) {
    send(res, 502, { ok: false, error: '相手サイトへ接続できませんでした：' + String(e && e.message || e).slice(0, 200) });
  }
});
const ssoLoginRate = new Map();
/* SSOトークンでのログイン。エラーは理由を問わず汎用文にし、会員有無を漏らさない。
   トークンはセッション発行前に使用済みにして、失敗しても再利用できないようにする */
route('POST', '/api/member/sso-login', async (req, res) => {
  const ip = String(req.socket && req.socket.remoteAddress || 'unknown');
  const now = Date.now();
  const bucket = ssoLoginRate.get(ip) || { start: now, count: 0 };
  if (now - bucket.start > 60000) { bucket.start = now; bucket.count = 0; }
  bucket.count += 1;
  ssoLoginRate.set(ip, bucket);
  if (bucket.count > 30) return send(res, 429, { ok: false, error: 'リクエストが多すぎます。時間をおいて再度お試しください' });
  const b = await readBody(req);
  const token = String((b && b.token) || '');
  const generic = () => send(res, 401, { ok: false, error: '自動ログインできませんでした。ログイン画面からログインしてください' });
  if (!/^[0-9a-f]{64}$/.test(token)) return generic();
  ensureLink();
  const givenHash = Buffer.from(sha256(token), 'hex');
  const entry = db.linkSsoTokens.find((t) => {
    try {
      const stored = Buffer.from(String(t.tokenHash || ''), 'hex');
      return stored.length === givenHash.length && crypto.timingSafeEqual(stored, givenHash);
    } catch { return false; }
  }) || null;
  if (!entry || entry.used || Number(entry.expiresAt) <= now) { linkPruneSsoTokens(); saveDB(); return generic(); }
  entry.used = true;
  saveDB();
  const email = linkEmailKey(entry.email);
  const m = db.members.find((x) => !x.withdrawn && linkEmailKey(x.email) === email);
  if (!m) return generic();
  send(res, 200, { ok: true, token: createSession('member', m.id), member: memberPublic(m) });
});
route('GET', '/api/admin/link', async (req, res) => {
  if (!needAdmin(req, res)) return;
  send(res, 200, { ok: true, link: linkAdminView() });
});
route('PUT', '/api/admin/link', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  const L = linkSettings();
  if (b.peerUrl !== undefined) {
    const raw = String(b.peerUrl || '').trim();
    if (raw && !linkPeerUrlValid(raw)) return send(res, 400, { ok: false, error: '相手サイトURLは https:// で始まるURLを入力してください（localhostのみ http 可）' });
    L.peerUrl = raw ? linkPeerUrlValid(raw) : '';
  }
  if (b.secret !== undefined && String(b.secret).trim()) {
    const secret = String(b.secret).trim();
    if (secret.length < 16 || secret.length > 200) return send(res, 400, { ok: false, error: '連携トークンは16〜200文字で入力してください' });
    L.secret = secret;
  }
  if (b.inventoryEnabled !== undefined) L.inventoryEnabled = b.inventoryEnabled === true;
  if (b.memberEnabled !== undefined) L.memberEnabled = b.memberEnabled === true;
  if (b.markupPercent !== undefined) {
    const v = Number(b.markupPercent);
    if (!Number.isInteger(v) || v < 1 || v > 10000) return send(res, 400, { ok: false, error: '推奨価格の倍率は1〜10000%の整数で入力してください' });
    L.markupPercent = v;
  }
  if (b.buybackPointsEnabled !== undefined) L.buybackPointsEnabled = b.buybackPointsEnabled === true;
  if (b.buybackPointEarnAmount !== undefined) {
    const v = Number(b.buybackPointEarnAmount);
    if (!Number.isInteger(v) || v < 1) return send(res, 400, { ok: false, error: 'ポイント付与の金額は1円以上の整数で入力してください' });
    L.buybackPointEarnAmount = v;
  }
  if (b.buybackPointEarnPoints !== undefined) {
    const v = Number(b.buybackPointEarnPoints);
    if (!Number.isInteger(v) || v < 1) return send(res, 400, { ok: false, error: '付与ポイントは1以上の整数で入力してください' });
    L.buybackPointEarnPoints = v;
  }
  saveDB();
  setImmediate(() => { processLinkOutbox().catch(() => {}); });
  send(res, 200, { ok: true, link: linkAdminView() });
});
route('POST', '/api/admin/link/generate-secret', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const L = linkSettings();
  L.secret = crypto.randomBytes(24).toString('hex');
  saveDB();
  // 生成直後の1回だけ平文を返す（相手サイトへ貼り付けるため）。以降は末尾4文字のみ表示
  send(res, 200, { ok: true, secret: L.secret, link: linkAdminView() });
});
route('POST', '/api/admin/link/test', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const L = linkSettings();
  const base = linkPeerUrlValid(L.peerUrl);
  if (!base || !L.secret) return send(res, 400, { ok: false, error: '相手サイトURLと連携トークンを設定してください' });
  try {
    const r = await linkHttpPost(base + '/api/link/ping', L.secret, { source: LINK_SITE });
    L.peerName = String(r.shopName || ''); L.lastSyncAt = new Date().toISOString(); L.lastError = '';
    saveDB();
    send(res, 200, { ok: true, peerSite: r.site, peerName: L.peerName, link: linkAdminView() });
  } catch (e) {
    L.lastError = String(e && e.message || e).slice(0, 300); saveDB();
    send(res, 502, { ok: false, error: '接続できませんでした：' + L.lastError, link: linkAdminView() });
  }
});
route('POST', '/api/admin/link/retry', async (req, res) => {
  if (!needAdmin(req, res)) return;
  for (const ev of db.linkOutbox) ev.nextRetryAt = 0;
  saveDB();
  await processLinkOutbox(true);
  send(res, 200, { ok: true, link: linkAdminView() });
});
/* 既存会員の一括同期（店舗管理のみ・会員連携ON時のみ）：ログインしない既存会員は
   通常の member-upsert では相手に作られないため、管理者が明示的に全会員
   （退会除く）を相手サイトへ送る。既存の連携イベント形式（member-upsert）を
   そのまま使い、reason='bulk-sync'＋keepExistingPassword:true で「相手に無い
   会員はパスワードハッシュ・プロフィール・ニックネーム・メール認証状態・
   ランク繰越で作成／相手に既にある会員はプロフィール更新のみでパスワードと
   ランク繰越は上書きしない（二重計上防止）」ことを表す（受信側
   linkApplyMemberUpsert が解釈する。買取側も同じ形式・同じフラグを使う）。
   作成／更新／失敗の件数を返すためアウトボックス経由ではなく直接送信し、
   失敗分は同じイベントをアウトボックスへ入れて自動再送に回す（部分失敗でも
   継続する）。相手に接続できない場合は全件を失敗として数え、再送キューへ入れる */
route('POST', '/api/admin/link/sync-members', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const L = linkSettings();
  if (!L.memberEnabled) return send(res, 400, { ok: false, error: '会員連携が無効です。会員連携を有効にしてから実行してください' });
  if (!linkConfigured()) return send(res, 400, { ok: false, error: '相手サイトURLと連携トークンを設定してください' });
  const base = linkPeerUrlValid(L.peerUrl);
  if (!base) return send(res, 400, { ok: false, error: '相手サイトURLが不正です' });
  const targets = db.members.filter((m) => !m.withdrawn);
  let created = 0, updated = 0, failed = 0, queued = 0;
  const failures = [];
  const queueForRetry = (member, payload) => {
    ensureLink();
    // 同じ会員の古い一括同期キューは新しい内容で置き換える（連打で溜めない）
    db.linkOutbox = db.linkOutbox.filter((ev) => !(ev.type === 'member-upsert'
      && ev.payload && ev.payload.reason === 'bulk-sync'
      && linkEmailKey(ev.payload.email) === linkEmailKey(member.email)));
    db.linkOutbox.push({
      eventId: LINK_SITE + '-member-upsert-' + member.id + '-' + Date.now() + '-' + uid(),
      type: 'member-upsert', payload, attempts: 0, nextRetryAt: 0, lastError: '',
      createdAt: new Date().toISOString(),
    });
    queued += 1;
  };
  const recordFailure = (member, error) => {
    failed += 1;
    if (failures.length < 50) failures.push({ email: member.email || '', error: String(error || '').slice(0, 300) });
  };
  // 相手ダウン時に会員数×タイムアウトを待たないよう、まず接続確認する
  let peerError = '';
  try { await linkHttpPost(base + '/api/link/ping', L.secret, { source: LINK_SITE }); }
  catch (e) { peerError = String(e && e.message || e).slice(0, 300); }
  for (const member of targets) {
    if (!member.email || !member.passHash) {
      recordFailure(member, 'メールアドレスまたはパスワード情報が無いため同期できません');
      continue;
    }
    const payload = { ...linkMemberPayload(member, 'bulk-sync'), keepExistingPassword: true };
    if (peerError) {
      queueForRetry(member, payload);
      recordFailure(member, '相手サイトへ接続できませんでした：' + peerError);
      continue;
    }
    try {
      const r = await linkHttpPost(base + '/api/link/event', L.secret, {
        eventId: LINK_SITE + '-member-upsert-' + member.id + '-' + Date.now() + '-' + uid(),
        type: 'member-upsert', payload, source: LINK_SITE,
      });
      if (r && r.applied && r.created) {
        created += 1;
        // 作成時はパスワードも同期済み。更新時は相手のパスワードを保持したため
        // 同期済みマーカーは付けず、本人のログイン時に従来どおり統一させる
        member.linkSyncHash = member.passHash; member.linkUpdatedAt = payload.updatedAt;
      } else if (r && r.applied) {
        updated += 1;
      } else if (r && r.duplicate) {
        updated += 1;
      } else if (r && r.reason === 'withdrawn') {
        recordFailure(member, '相手サイトで退会済みのため同期できません');
      } else {
        recordFailure(member, '相手サイトで適用されませんでした' + (r && r.reason ? '（' + r.reason + '）' : ''));
      }
    } catch (e) {
      queueForRetry(member, payload);
      recordFailure(member, String(e && e.message || e));
    }
  }
  if (!peerError && (created || updated)) { L.lastSyncAt = new Date().toISOString(); L.lastError = ''; }
  if (peerError) L.lastError = peerError;
  saveNow();
  send(res, 200, {
    ok: true, total: targets.length, created, updated, failed, queued, failures,
    link: linkAdminView(),
  });
});
/* ---- ランク設定の手動取り込み（自動同期はしない） ----
   共通項目（id・名前・条件・アイコン）だけを相手サイトから取得し、管理者が
   明示的に実行したときだけ上書きする。販売サイト固有のポイント付与レート
   （pointEarnAmount/pointEarnPoints）は、同じIDのランク→同じ順番のランクの順で
   引き継ぎ、どちらも無ければ null（全体レートに従う）にする。
   初期ランク（先頭）のIDは通常保存でも変更できないため、相手の先頭IDが違っても
   このサイトの先頭IDを保持し、名前・条件・アイコンだけを相手に合わせる。
   取り込みで消えるランクが商品のランク制限（minRank）に使われている場合は、
   部分適用せず全体を中止する。会員連携ON＋相手設定済みのときだけ使える */
route('POST', '/api/link/rank-settings', async (req, res) => {
  if (!linkAuth(req, res)) return;
  if (!linkConfigured() || !linkSettings().memberEnabled) {
    return send(res, 400, { ok: false, error: '会員連携が有効ではありません' });
  }
  send(res, 200, {
    ok: true, site: LINK_SITE,
    tiers: rankTiersView().map((t) => ({
      id: t.id, name: t.name, minCount: t.minCount, minAmount: t.minAmount, icon: imageUrlOrEmpty(t.icon),
    })),
  });
});
/* 相手サイトのランクアイコンを取得して自サイトの uploads に保存する。
   相手URL＋アイコンパス（/uploads/...）へのGETのみ（リダイレクトは追わない）。
   JPEG/PNGのみ・5MBまで・タイムアウト8秒。Content-Typeだけでなく
   ファイル先頭のマジックバイトも照合し、食い違うものは受け付けない */
function linkDownloadRankIcon(base, iconPath, tierId) {
  return new Promise((resolve, reject) => {
    if (typeof iconPath !== 'string' || !/^\/uploads\/[A-Za-z0-9][A-Za-z0-9._-]*$/.test(iconPath)
      || iconPath.includes('..') || !/\.(jpe?g|png)$/i.test(iconPath)) {
      return reject(new Error('アイコンのパスが不正です'));
    }
    let peer, url;
    try { peer = new URL(base); url = new URL(base + iconPath); } catch { return reject(new Error('アイコンのURLが不正です')); }
    if (url.origin !== peer.origin) return reject(new Error('アイコンのURLが相手サイト外を指しています'));
    const lib = url.protocol === 'https:' ? https : http;
    const req = lib.request({
      hostname: url.hostname, port: url.port ? Number(url.port) : (url.protocol === 'https:' ? 443 : 80),
      path: url.pathname + url.search, method: 'GET', timeout: 8000,
      headers: { Accept: 'image/jpeg,image/png' },
    }, (res) => {
      if (res.statusCode !== 200) { res.resume(); return reject(new Error('相手サイトがエラー（' + res.statusCode + '）を返しました')); }
      const contentType = String(res.headers['content-type'] || '').split(';')[0].trim().toLowerCase();
      if (contentType !== 'image/jpeg' && contentType !== 'image/png') {
        res.resume(); return reject(new Error('JPEG/PNG画像ではありません'));
      }
      const chunks = [];
      let total = 0;
      res.on('data', (c) => {
        total += c.length;
        if (total > 5 * 1024 * 1024) { req.destroy(new Error('画像サイズが大きすぎます（5MBまで）')); return; }
        chunks.push(c);
      });
      res.on('end', () => {
        const buf = Buffer.concat(chunks);
        const isJpeg = buf.length >= 3 && buf[0] === 0xff && buf[1] === 0xd8 && buf[2] === 0xff;
        const isPng = buf.length >= 8 && buf[0] === 0x89 && buf[1] === 0x50 && buf[2] === 0x4e && buf[3] === 0x47
          && buf[4] === 0x0d && buf[5] === 0x0a && buf[6] === 0x1a && buf[7] === 0x0a;
        if ((contentType === 'image/jpeg' && !isJpeg) || (contentType === 'image/png' && !isPng)) {
          return reject(new Error('画像データが不正です'));
        }
        const ext = contentType === 'image/jpeg' ? 'jpg' : 'png';
        const fname = `rank-icon-${String(tierId).replace(/[^A-Za-z0-9_-]/g, '-')}-${Date.now()}-${crypto.randomBytes(8).toString('hex')}.${ext}`;
        try { fs.writeFileSync(path.join(UPLOAD_DIR, fname), buf); }
        catch { return reject(new Error('アイコン画像の保存に失敗しました')); }
        resolve('/uploads/' + fname);
      });
      res.on('error', reject);
    });
    req.on('timeout', () => req.destroy(new Error('相手サイトへの接続がタイムアウトしました')));
    req.on('error', reject);
    req.end();
  });
}
route('POST', '/api/admin/link/import-ranks', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  if (!b || b.confirm !== true) {
    return send(res, 400, { ok: false, error: 'ランク設定の取り込みには確認が必要です' });
  }
  const L = linkSettings();
  if (!linkConfigured() || !L.memberEnabled) {
    return send(res, 400, { ok: false, error: 'ランク設定の取り込みは、相手サイトを設定し会員連携を有効にすると使えます' });
  }
  const base = linkPeerUrlValid(L.peerUrl);
  if (!base) return send(res, 400, { ok: false, error: '相手サイトURLが不正です' });
  let peer;
  try {
    peer = await linkHttpPost(base + '/api/link/rank-settings', L.secret, { source: LINK_SITE });
  } catch (e) {
    L.lastError = String(e && e.message || e).slice(0, 300); saveDB();
    return send(res, 502, { ok: false, error: '相手サイトからランク設定を取得できませんでした：' + L.lastError });
  }
  const invalid = (msg) => send(res, 400, { ok: false, error: '相手サイトのランク設定が不正なため取り込めません：' + msg });
  const peerTiers = peer && peer.tiers;
  if (!Array.isArray(peerTiers) || peerTiers.length < RANK_TIER_MIN || peerTiers.length > RANK_TIER_MAX) {
    return invalid(`ランクは${RANK_TIER_MIN}〜${RANK_TIER_MAX}段階で設定してください`);
  }
  const current = normalizeRankTiers(db.rankTiers);
  const currentById = new Map(current.map((t) => [t.id, t]));
  const peerIds = new Set();
  const tiers = [];
  for (let i = 0; i < peerTiers.length; i++) {
    const t = peerTiers[i];
    if (!t || typeof t !== 'object' || !isValidRankTierId(t.id)) return invalid('ランクIDが不正です');
    if (peerIds.has(t.id)) return invalid('ランクIDが重複しています');
    peerIds.add(t.id);
    const name = typeof t.name === 'string' ? t.name.trim() : '';
    if (!name || name.length > 20) return invalid('ランク名は1〜20文字で入力してください');
    if (!Number.isInteger(t.minCount) || t.minCount < 0 || t.minCount > RANK_MIN_COUNT_MAX) {
      return invalid('ランク条件の購入回数は0〜100,000の整数で入力してください');
    }
    if (!Number.isInteger(t.minAmount) || t.minAmount < 0 || t.minAmount > RANK_MIN_AMOUNT_MAX) {
      return invalid('ランク条件の累計金額は0〜100,000,000の整数で入力してください');
    }
    // 先頭IDはこのサイトのものを保持する（通常のランク保存でも先頭は変更・削除できない）
    const id = i === 0 ? current[0].id : t.id;
    if (tiers.some((x) => x.id === id)) return invalid('ランクIDが重複しています');
    // サイト固有項目（ポイント付与レート）：同じID→同じ順番の順で引き継ぐ
    const preserved = currentById.get(id) || current[i] || null;
    tiers.push({
      id, name,
      minCount: i === 0 ? 0 : t.minCount, minAmount: i === 0 ? 0 : t.minAmount,
      icon: '', peerIcon: typeof t.icon === 'string' ? t.icon : '',
      pointEarnAmount: preserved ? preserved.pointEarnAmount : null,
      pointEarnPoints: preserved ? preserved.pointEarnPoints : null,
    });
  }
  for (let i = 1; i < tiers.length; i++) {
    if (tiers[i].minCount < tiers[i - 1].minCount || tiers[i].minAmount < tiers[i - 1].minAmount) {
      return invalid('上のランクの条件は、下のランクより緩くできません');
    }
  }
  // 消えるランクが商品のランク制限に使われていたら、全体を中止する（部分適用しない）
  const keptIds = new Set(tiers.map((t) => t.id));
  const blockers = current.filter((t) => !keptIds.has(t.id))
    .map((t) => ({ tier: t, used: db.products.filter((p) => p.minRank === t.id).length }))
    .filter((x) => x.used > 0);
  if (blockers.length) {
    return send(res, 400, {
      ok: false,
      error: blockers.map((x) => `「${x.tier.name}」ランクは${x.used}件の商品のランク制限に使われているため削除できません`).join('。')
        + '。先にその商品のランク制限を変更してください（取り込みは行っていません）',
    });
  }
  // アイコン：相手にあれば取得して自サイトへ保存。失敗したら同じIDの既存アイコンを残し警告する。
  // 相手にアイコンが無ければ未設定にする（共通項目は相手に合わせる）
  const warnings = [];
  for (const t of tiers) {
    if (!t.peerIcon) { t.icon = ''; delete t.peerIcon; continue; }
    try {
      t.icon = await linkDownloadRankIcon(base, t.peerIcon, t.id);
    } catch (e) {
      const existing = currentById.get(t.id);
      t.icon = existing ? existing.icon : '';
      warnings.push(`「${t.name}」のアイコンを取得できませんでした（${String(e && e.message || e).slice(0, 200)}）。${t.icon ? '既存のアイコンを残しました' : 'アイコン未設定にしました'}`);
    }
    delete t.peerIcon;
  }
  db.rankTiers = tiers;
  // 使われなくなった旧アイコン画像ファイルは消去する（通常のランク保存と同じ）
  const keptIcons = new Set(tiers.map((t) => t.icon).filter(Boolean));
  for (const t of current) if (t.icon && !keptIcons.has(t.icon)) deleteUploadFile(t.icon);
  L.lastSyncAt = new Date().toISOString(); L.lastError = '';
  saveDB();
  send(res, 200, { ok: true, rankTiers: rankTiersView(), warnings });
});
function resetLinkSettings() {
  ensureLink();
  db.settings.link = defaultLinkSettings();
  db.linkOutbox = []; db.linkInboxIds = []; db.linkSentIds = [];
  db.linkActivity = []; db.linkStockMirror = []; db.linkSsoTokens = [];
}


/* EC側の在庫連携受信：買取成立分を下書き商品として登録／在庫追加する。
   販売価格が未決定の間は必ず下書き（active=false・priceSet=false）で、
   公開API・購入・店頭レジの対象にしない。管理が価格を入れて公開した時だけ公開される。
   画像は買取側から引き継がない（空で作成し、EC管理画面で店舗が設定する。
   在庫追加時もEC側で設定済みの画像・価格・公開状態を上書きしない）。 */
/* §240 連携商品を販売側で削除したら、買取側の連携在庫表示も0点・非公開に更新する
   （買取側の取引記録自体は消さない） */
function linkPushStockDeleted(prod) {
  if (!prod || !prod.linkKey) return;
  enqueueLinkEvent('stock-update', {
    linkKey: prod.linkKey, name: prod.name, stock: 0,
    active: false, draft: true, price: null,
    barcode: prod.barcode || '',
  }, 'ec-stock-del-' + prod.id + '-' + Date.now() + '-' + uid());
}
function linkPushStock(prod) {
  if (!prod || !prod.linkKey) return;
  enqueueLinkEvent('stock-update', {
    linkKey: prod.linkKey, name: prod.name, stock: prod.stock,
    active: !!prod.active, draft: !!prod.linkDraft, price: prod.priceSet ? effectivePrice(prod) : null,
    barcode: prod.barcode || '',
  }, 'ec-stock-' + prod.id + '-' + Date.now() + '-' + uid());
}
function handleLinkInventoryEvent(type, payload) {
  if (type === 'stock-update') throw new Error('販売サイトは在庫状況の受信に対応していません');
  const linkKey = String(payload.linkKey || '').slice(0, 200);
  if (type === 'inventory-shelf') {
    /* 買取側で棚（保管場所）を決めた／変えた通知。商品の保管場所を shelfName にし、
       同名の棚登録が無ければ専用区分つきで新規作成してバーコードも発行する。
       shelfName が空なら保管場所を外す。商品が無ければエラーにせず applied:false */
    if (!linkKey) throw new Error('在庫連携データが不正です');
    const prod0 = db.products.find((p) => p.linkKey === linkKey);
    if (!prod0) return { applied: false, reason: '連携商品が見つかりません' };
    applyLinkedShelf(prod0, payload.shelfName, payload.shelfCategory, payload.shelfBarcode); /* §277 */
    return { applied: true, productId: prod0.id, storageLocation: prod0.storageLocation || '', storageShelfId: prod0.storageShelfId || '' };
  }
  const qty = Number(payload.qty);
  if (!linkKey || !Number.isInteger(qty) || qty < 1 || qty > 9999) throw new Error('在庫連携データが不正です');
  let prod = db.products.find((p) => p.linkKey === linkKey);
  if (type === 'inventory-reduce') {
    /* 買取管理の連携在庫一覧からの手動減算（§150）。商品・注文・取引記録は消さず、
       在庫数だけ減らす。在庫不足・商品なしのときは一切変更せずエラーにする */
    if (!prod) throw new Error('連携商品が見つかりません。在庫は変更されていません');
    const before = prod.stock;
    if (qty > before) throw new Error('在庫が足りません（現在 ' + before + ' 点）。在庫は変更されていません');
    adjustVariantStock(prod, '', -qty);
    linkPushStock(prod);
    // 在庫が減って満たせなくなった未払い注文は強制キャンセルする（返送減算と同じ）
    cancelUnfulfillableUnpaidOrders(null);
    /* 販売側にも操作ログを残す（買取側で操作した人の名前付き。§150） */
    logAdminOperation(
      { role: String(payload.actorRole || 'link').slice(0, 20), id: 'buyback-link', name: String(payload.actorName || '買取サイト').slice(0, 50) },
      'POST', '/api/link/event', 200,
      '連携在庫減算（買取管理から）「' + prod.name + '」' + before + '点→' + prod.stock + '点（-' + qty + '）');
    return { applied: true, productId: prod.id, before, reduced: qty, stock: prod.stock };
  }
  if (type === 'inventory-reversal') {
    if (!prod) return { applied: false, reason: '連携商品が見つかりません' };
    const before = prod.stock;
    adjustVariantStock(prod, '', -qty);
    if (qty > before) prod.linkWarning = '返送分 ' + qty + ' 点のうち ' + (qty - before) + ' 点は既に販売済みのため在庫から引けませんでした';
    linkPushStock(prod);
    // 在庫が減って満たせなくなった未払い注文は強制キャンセルする
    cancelUnfulfillableUnpaidOrders(null);
    return { applied: true, productId: prod.id, stock: prod.stock, warning: prod.linkWarning || '' };
  }
  if (type !== 'inventory-in') throw new Error('不明な在庫連携イベントです');
  const name = String(payload.name || '').trim().slice(0, 200);
  if (!name) throw new Error('商品名がありません');
  const cost = Math.max(0, Math.floor(Number(payload.assessedPrice) || 0));
  const kindLabel = String(payload.kindLabel || '').slice(0, 30);
  const grade = String(payload.grade || '').slice(0, 10);
  if (!prod) {
    const title = name + (kindLabel && kindLabel !== '素体' ? ' ' + kindLabel : '') + (grade ? ' 状態' + grade : '');
    prod = {
      id: uid(), name: title, category: '買取連携',
      price: 0, salePrice: null, stock: qty,
      condition: grade ? '状態' + grade : '', description: '', newBadge: false,
      noSmallDelivery: false, parcelSize: 'small', taxMode: '', maxQtyPerOrder: 0, maxQtyPerMember: 0, // カードは小型が初期値（商品編集で変更可）
      minRank: '', smallDeliveryQtyThreshold: 0, packingFeeMode: '', packingFee: 0,
      allowedDeliveryMethodIds: null, // 連携下書きは配送方法の制限なしから始まる（商品編集で変更可）
      active: false, image: '', // 画像は引き継がない。EC管理画面で店舗が設定する
      createdAt: new Date().toISOString(),
      linkKey, linkSource: 'buyback', linkDraft: true, priceSet: false,
      costPrice: cost, suggestedPrice: Math.round(cost * linkSettings().markupPercent / 100),
      linkBarcode: String(payload.barcode || '').slice(0, 50), linkWarning: '',
    };
    prod.barcode = nextProductBarcode();
    db.products.push(prod);
  } else {
    const before = prod.stock;
    adjustVariantStock(prod, '', qty);
    if (cost > 0) {
      prod.costPrice = before > 0 && prod.costPrice > 0
        ? Math.round((prod.costPrice * before + cost * qty) / (before + qty)) : cost;
    }
    if (!prod.priceSet) prod.suggestedPrice = Math.round((prod.costPrice || 0) * linkSettings().markupPercent / 100);
    // 画像・価格・公開状態は上書きしない
  }
  /* 買取側で決めた棚（保管場所）があれば反映する（新規・既存への在庫追加とも）。
     shelfName 未指定のときは今の保管場所を壊さない */
  if (payload.shelfName !== undefined) applyLinkedShelf(prod, payload.shelfName, payload.shelfCategory, payload.shelfBarcode); /* §277 */
  linkPushStock(prod);
  return { applied: true, productId: prod.id, stock: prod.stock, draft: !!prod.linkDraft, priceSet: !!prod.priceSet };
}
route('GET', '/api/admin/link/products', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const products = db.products.filter((p) => p.linkKey).map((p) => adminProduct(p, null, req.adminActor));
  send(res, 200, { ok: true, products, drafts: products.filter((p) => p.linkDraft || !p.priceSet) });
});
route('POST', '/api/admin/link/products/:id/publish', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const prod = db.products.find((x) => x.id === p.id && x.linkKey);
  if (!prod) return send(res, 404, { ok: false, error: '連携商品が見つかりません' });
  const b = await readBody(req);
  const price = Number(b.price);
  if (!Number.isInteger(price) || price < 1) return send(res, 400, { ok: false, error: '販売価格を1円以上の整数で入力してください' });
  ensureProductVariants(prod);
  prod.variants[0].price = price;
  syncProductAggregates(prod);
  prod.priceSet = true;
  prod.linkDraft = false;
  prod.active = true;
  saveDB();
  linkPushStock(prod);
  send(res, 200, { ok: true, product: adminProduct(prod, null, req.adminActor) });
});
route('POST', '/api/admin/link/products/:id/unpublish', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const prod = db.products.find((x) => x.id === p.id && x.linkKey);
  if (!prod) return send(res, 404, { ok: false, error: '連携商品が見つかりません' });
  prod.active = false;
  prod.linkDraft = true;
  saveDB();
  linkPushStock(prod);
  send(res, 200, { ok: true, product: adminProduct(prod, null, req.adminActor) });
});
function linkOrderPaid(order) {
  try {
    if (!order || !order.paid || order.linkActivitySent) return;
    const member = order.memberId ? db.members.find((m) => m.id === order.memberId) : null;
    const email = (member && member.email) || (order.customer && order.customer.email) || '';
    if (!email) return;
    order.linkActivitySent = true;
    linkEnqueueActivity({ email }, 1, yen(order.total), order.id);
  } catch (e) { console.error('連携実績の送信準備に失敗しました:', e); }
}
function linkOrderReversed(order) {
  try {
    if (!order || !order.linkActivitySent || order.linkActivityReversed) return;
    const member = order.memberId ? db.members.find((m) => m.id === order.memberId) : null;
    const email = (member && member.email) || (order.customer && order.customer.email) || '';
    if (!email) return;
    order.linkActivityReversed = true;
    linkEnqueueActivity({ email }, -1, -yen(order.total), order.id);
  } catch (e) { console.error('連携実績の取消送信準備に失敗しました:', e); }
}
function linkPushOrderStock(order) {
  try {
    for (const it of order.items || []) {
      const prod = db.products.find((p) => p.id === it.productId);
      if (prod) linkPushStock(prod);
    }
  } catch {}
}

/* ---- 公開・会員 API ---- */
route('GET', '/api/public', async (req, res) => {
  processLotteries();
  const s = db.settings;
  send(res, 200, {
    ok: true, maintenance: maintenanceState(),
    shop: { name: s.shopName, icon: imageUrlOrEmpty(s.shopIcon), headerDisplay: headerDisplay(), taxMode: taxModeOf(s.taxMode), address: s.address, hours: s.hours, legal: s.legal, shipFrom: s.shipFrom, originPrefecture: s.originPrefecture || '兵庫県', thankYouMessage: thankYouMessage(), packingNotice: packingNotice(), sisterSiteUrl: linkSettings().peerUrl || '', memberLinkEnabled: linkConfigured() && linkSettings().memberEnabled },
    thankYouMessage: thankYouMessage(), // お礼メッセージ（注文完了画面・注文詳細の表示用）
    packingNotice: packingNotice(), // 梱包についてのお知らせ（注文画面・注文詳細・利用規約・商品詳細の表示用）
    deliveryNotice: deliveryNoticePublic(), // §193 年末年始の配送案内（終了日を過ぎたら空）
    deliveryMethods: activeDeliveryMethods().map(deliveryMethodPublic),
    freeShippingThreshold: yen(s.freeShippingThreshold),
    smallDeliveryTotalQtyThreshold: Number.isInteger(s.smallDeliveryTotalQtyThreshold) ? s.smallDeliveryTotalQtyThreshold : 0,
    sizeUpEnabled: sizeUpEnabled(), // 合算サイズアップ（注文画面の表示計算用）
    unpaidOrderExpiryHours: unpaidOrderExpiryHours(), // 未払い注文の支払い期限（注文画面の注意書き用）
    prefectures: PREFECTURES,
    areas: AREAS,
    stripeEnabled: onlinePaymentEnabled(), // 互換用（選んだ決済方法で判定）
    paymentEnabled: onlinePaymentEnabled(), paymentProvider: paymentProvider(),
    points: pointSettingsView(), // ポイント設定のみ（残高は含めない。獲得予定・利用条件の表示用）
    memberRegisterEmailVerify: regVerifyActive(), // 会員登録時に認証コードを送るか（登録画面の案内表示用）
    rankingEnabled: rankingEnabled(), // ランキングページを表示するか（メニューの表示切替用）
    deliveryTimeSlotEnabled: deliveryTimeSlotEnabled(), // 配送希望時間帯を受け付けるか（注文画面の表示切替用）
    deliveryTimeSlots: DELIVERY_TIME_SLOTS, // 選べる希望時間帯（希望なしは空文字）
    rankTiers: rankTiersView(), // ランク名・条件（商品のランク制限バッジ表示とマイページ表示用）
    // 落札者専用の非公開商品（prizeFor）と店頭専用商品（storeOnly・§179）は
    // 通常の商品一覧・検索・カテゴリに出さない
    products: (() => { const lm = likeCountsMap(); return db.products.filter(isPublicProduct).map((p) => publicProduct(p, lm)); })(),
    categories: [...new Set(db.products.filter(isPublicProduct).map((p) => p.category).filter(Boolean))],
    notices: db.notices.filter((n) => n.published)
      .sort((a, b) => String(b.createdAt).localeCompare(String(a.createdAt)))
      .map((n) => ({ id: n.id, title: n.title, body: n.body, createdAt: n.createdAt, updatedAt: n.updatedAt })),
  });
});
function memberEmailTaken(email) {
  return db.members.some((m) => !m.withdrawn && m.email === email);
}
/* 会員レコードを作成する（認証コード確認後、または認証バイパス時の登録確定）。
   emailVerifiedAt は認証コードを確認できた場合のみ入り、それ以外は null（未認証） */
function completeRegistration(profile, emailVerifiedAt) {
  const m = {
    id: uid(), memberNumber: nextMemberNumber(), name: profile.name, nickname: profile.nickname || '', email: profile.email, phone: profile.phone,
    postal: profile.postal || '', prefecture: profile.prefecture || '', address: profile.address || '',
    passHash: profile.passHash, createdAt: new Date().toISOString(), agreedAt: profile.agreedAt || new Date().toISOString(),
    emailVerifiedAt: emailVerifiedAt || null,
    rankingHidden: false, // ランキング表示は初期値ON（マイページで非表示にできる）
    favoriteProductIds: [], // いいね（お気に入り）した商品ID
    rankCarryCount: 0, rankCarryAmount: 0, // ランク繰越は複製用リセットの引き継ぎ時だけ設定される
    withdrawn: false, withdrawnAt: null,
  };
  db.members.push(m); saveDB();
  emailMemberRegistered(m); // 登録完了メール（認証コード確認後・認証なし登録の両方。相手サイト自動作成では通らない）
  linkEnqueueProfile(m);
  linkEnqueueMemberUpsert(m, 'register'); // 会員アカウント統一（認証コード確認後の登録もここを通る）
  return m;
}
route('POST', '/api/member/register', async (req, res) => {
  const b = await readBody(req);
  if (!b.name || !b.email || !b.phone || !b.password || String(b.password).length < 8) return send(res, 400, { ok: false, error: '名前・メール・電話・8文字以上のパスワードが必要です' });
  // 利用規約・プライバシーポリシーへの同意は必須（サーバー側でも検証する）
  if (b.agreed !== true) return send(res, 400, { ok: false, error: '利用規約とプライバシーポリシーへの同意が必要です' });
  const email = String(b.email).trim();
  if (memberEmailTaken(email)) return send(res, 400, { ok: false, error: 'そのメールアドレスは登録済みです' });
  const nick = validateNickname(b.nickname);
  if (nick.error) return send(res, 400, { ok: false, error: nick.error });
  // パスワードは仮登録の時点ですぐハッシュ化し、平文は保持・送信・記録しない
  const profile = {
    name: b.name, nickname: nick.value || '', email, phone: b.phone,
    postal: typeof b.postal === 'string' ? b.postal.trim() : '',
    prefecture: PREFECTURES.includes(b.prefecture) ? b.prefecture : '',
    address: typeof b.address === 'string' ? b.address.trim() : '',
    passHash: hashPassword(b.password), agreedAt: new Date().toISOString(),
  };
  await startRegistration(req, res, profile);
});
route('POST', '/api/member/login', async (req, res) => {
  const b = await readBody(req);
  const loginId = String(b.email || '').trim().toLowerCase();
  if (authRateLimited(req, res, 'member-login', loginId)) return;
  const m = db.members.find((x) => !x.withdrawn && x.email === b.email);
  /* 会員が居ない場合もダミーハッシュで照合し、時間差で登録有無を漏らさない */
  const passOk = verifyPassword(b.password || '', m ? m.passHash : DUMMY_PASS_HASH);
  if (!m || !passOk) {
    authFailRecord(req, 'member-login', loginId);
    return send(res, 401, { ok: false, error: 'メールアドレスまたはパスワードが違います' });
  }
  authFailClear(req, 'member-login', loginId);
  // 連携開始前の会員・相手とパスワードが違う会員は、ログイン成功時に統一する（最後にログインした側が正）
  if (m.linkSyncHash !== m.passHash) linkEnqueueMemberUpsert(m, 'login');
  send(res, 200, { ok: true, token: createSession('member', m.id), member: memberPublic(m) });
});

/* §177 クーポンが無いお客様には入口・欄を出さないための表示可否。
   アプリ配信で使えるもの、または紙・画像で配布中（有効期間内・停止中でない・
   使用上限に達していない）のものがあるときだけ true。ログイン中は対象ランク・
   1人回数も本人基準で判定し、未ログインはログイン後に使える可能性で判定する。
   店頭抽選の当選クーポン（prize）は入口の表示理由にはしないが、持っている人が
   カートで入力できなくならないよう入力欄の表示理由（inputHasCoupon）にだけ入れる。
   バーコード・クーポン名は返さない */
function couponAvailabilityFor(member) {
  ensureCoupons();
  const todayJst = new Intl.DateTimeFormat('en-CA', { timeZone: 'Asia/Tokyo', year: 'numeric', month: '2-digit', day: '2-digit' }).format(new Date());
  const tiers = rankTiersView();
  const level = member ? rankForMember(member.id).level : -1;
  const potentiallyUsable = (c, channel) => {
    if (c.active === false) return false;
    if (c.startsAt && todayJst < c.startsAt) return false;
    if (c.expiresAt && todayJst > c.expiresAt) return false;
    if (channel && c.channels && c.channels !== 'both' && c.channels !== channel) return false;
    if (c.usageLimitTotal > 0 && couponUsageCount(c.id) >= c.usageLimitTotal) return false;
    if (member) {
      if (c.audience === 'rankMin' || c.audience === 'rankOnly') {
        const needIdx = tiers.findIndex((t) => t.id === c.rankTierId);
        if (c.audience === 'rankMin' && needIdx >= 0 && level < needIdx) return false;
        if (c.audience === 'rankOnly' && level !== needIdx) return false;
      }
      if (c.usageLimitPerMember > 0 && couponUsageCount(c.id, member.id) >= c.usageLimitPerMember) return false;
    }
    return true;
  };
  const summarize = (channel) => {
    const app = db.coupons.filter((c) => c.distribution === 'app' && potentiallyUsable(c, channel));
    const paper = db.coupons.filter((c) => c.distribution === 'paper' && potentiallyUsable(c, channel));
    const prize = db.coupons.filter((c) => c.distribution === 'prize' && potentiallyUsable(c, channel));
    return { hasCoupon: app.length > 0 || paper.length > 0,
      inputHasCoupon: app.length > 0 || paper.length > 0 || prize.length > 0,
      appUsableCount: member ? app.length : 0, paperActive: paper.length > 0 };
  };
  return { ...summarize(null), channels: { store: summarize('store'), online: summarize('online') } };
}
route('GET', '/api/coupons/availability', async (req, res) => {
  const s = getSession(req, 'member');
  const m = s ? db.members.find((x) => x.id === s.ownerId && !x.withdrawn) : null;
  send(res, 200, { ok: true, ...couponAvailabilityFor(m || null) });
});

/* アプリ配信クーポン（§163）：マイページに出るのは distribution='app' のものだけ。
   紙・画像で配るクーポンはここに出ない（排他）。対象ランク・期限・残り回数も返す */
route('GET', '/api/member/coupons', async (req, res) => {
  const m = needMember(req, res);
  if (!m) return;
  ensureCoupons();
  const todayJst = new Intl.DateTimeFormat('en-CA', { timeZone: 'Asia/Tokyo', year: 'numeric', month: '2-digit', day: '2-digit' }).format(new Date());
  const tiers = rankTiersView();
  const level = rankForMember(m.id).level;
  const list = db.coupons.filter((c) => c.distribution === 'app').map((c) => {
    let reason = '';
    if (c.active === false) reason = '現在使えません（停止中）';
    else if (c.startsAt && todayJst < c.startsAt) reason = c.startsAt + ' から使えます';
    else if (c.expiresAt && todayJst > c.expiresAt) reason = '期限切れです（' + c.expiresAt + ' まで）';
    else if (c.audience === 'rankMin' || c.audience === 'rankOnly') {
      const needIdx = tiers.findIndex((t) => t.id === c.rankTierId);
      if (c.audience === 'rankMin' && needIdx >= 0 && level < needIdx) reason = '対象ランクではありません';
      if (c.audience === 'rankOnly' && level !== needIdx) reason = '対象ランクではありません';
    }
    const mine = couponUsageCount(c.id, m.id);
    if (!reason && c.usageLimitTotal > 0 && couponUsageCount(c.id) >= c.usageLimitTotal) reason = '使用上限に達しています';
    if (!reason && c.usageLimitPerMember > 0 && mine >= c.usageLimitPerMember) reason = 'お一人様の使用上限に達しています';
    return { id: c.id, barcode: c.barcode, name: c.name, discountLabel: couponDiscountLabel(c),
      audienceLabel: couponAudienceLabel(c), targetLabel: couponTargetLabel(c),
      minSubtotal: c.minSubtotal || 0, startsAt: c.startsAt || '', expiresAt: c.expiresAt || '',
      channels: c.channels || 'both', myUsedCount: mine,
      remainingPerMember: c.usageLimitPerMember > 0 ? Math.max(0, c.usageLimitPerMember - mine) : null,
      usable: !reason, reason };
  }).filter((c) => c.reason !== '対象ランクではありません');
  send(res, 200, { ok: true, coupons: list });
});
route('GET', '/api/member/me', async (req, res) => {
  const m = needMember(req, res);
  if (!m) return;
  const orders = db.orders.filter((o) => o.memberId === m.id)
    .sort((a, b) => b.createdAt.localeCompare(a.createdAt)).map(orderPublic);
  send(res, 200, {
    ok: true, member: memberPublic(m), orders,
    messageUnreadCount: inquiryCustomerUnreadCount(m.id), // マイページ・下部ナビの未読バッジ用
    points: { balance: pointBalanceOf(m.id), settings: pointSettingsView(m), history: pointHistoryOf(m.id) },
  });
});
/* 会員プロフィールの編集：ログイン中の会員本人だけが、自分の氏名・電話・郵便番号・住所を変更できる（メールは変更対象外） */
route('PUT', '/api/member/profile', async (req, res) => {
  const m = needMember(req, res);
  if (!m) return;
  const b = await readBody(req);
  const nick = validateNickname(b.nickname);
  if (nick.error) return send(res, 400, { ok: false, error: nick.error });
  if (b.name !== undefined) {
    const v = String(b.name).trim();
    if (!v) return send(res, 400, { ok: false, error: '氏名は必須です' });
    m.name = v;
  }
  if (nick.value !== undefined) m.nickname = nick.value;
  if (b.rankingHidden !== undefined) {
    if (typeof b.rankingHidden !== 'boolean') return send(res, 400, { ok: false, error: 'ランキング表示設定が不正です' });
    m.rankingHidden = b.rankingHidden;
  }
  if (b.phone !== undefined) {
    const v = String(b.phone).trim();
    if (!v) return send(res, 400, { ok: false, error: '電話番号は必須です' });
    m.phone = v;
  }
  if (b.postal !== undefined) m.postal = String(b.postal).trim();
  if (b.prefecture !== undefined) m.prefecture = PREFECTURES.includes(b.prefecture) ? b.prefecture : '';
  if (b.address !== undefined) m.address = String(b.address).trim();
  saveDB();
  linkEnqueueProfile(m);
  linkEnqueueMemberUpsert(m, 'profile');
  send(res, 200, { ok: true, member: memberPublic(m) });
});
/* 会員の退会（アカウント削除）：本人のログイン＋現在のパスワード再入力が必須。
   進行中（完了・キャンセル以外）の注文がある会員は退会できない。
   退会時は会員レコードと、その会員の過去の注文に含まれる個人情報を削除／匿名化し、
   パスワードハッシュを破棄してログイン不可にする。セッションは即時無効化する。
   注文の記録自体（商品・金額・ステータス等）は店舗の記録として残す。
   退会済みレコードのメールアドレスは空になるため、同じメールで再登録できる。 */
route('POST', '/api/member/withdraw', async (req, res) => {
  const m = needMember(req, res);
  if (!m) return;
  const withdrawEmail = m.email;
  const b = await readBody(req);
  if (!verifyPassword(b.password || '', m.passHash)) return send(res, 401, { ok: false, error: 'パスワードが違います' });
  const inProgress = db.orders.some((o) => o.memberId === m.id && o.status !== '完了' && o.status !== 'キャンセル');
  if (inProgress) return send(res, 400, { ok: false, error: '進行中の注文があるため退会できません。注文が完了した後に再度お試しください' });
  // 未払いの追加請求がある間も退会できない（請求先が分からなくなるため）
  if (ensureAdditionalCharges().some((c) => c.memberId === m.id && c.status === 'unpaid')) {
    return send(res, 400, { ok: false, error: '未払いの追加請求があるため退会できません。お支払い完了後に再度お試しください' });
  }
  // 開催中オークションで最高額入札者になっている場合も退会できない（落札・入札履歴の整合を保つため）
  finalizeAuctions();
  const leadingLive = db.auctions.some((a) => !a.finalizedAt && auctionTopBid(a) && auctionTopBid(a).memberId === m.id);
  if (leadingLive) return send(res, 400, { ok: false, error: '開催中のオークションで最高額入札者になっているため退会できません。オークション終了後に再度お試しください' });
  anonymizeWithdrawnMember(m); // 注文・メッセージ・ポイント・会員レコード・セッションを匿名化／無効化
  saveDB();
  linkEnqueueWithdrawn(withdrawEmail);
  send(res, 200, { ok: true });
});

/* ---- お問い合わせ・メッセージ（お客様・会員・ゲスト・店舗管理） ---- */
/* お客様→店舗のお問い合わせ作成。会員ログイン中なら会員に紐付け、
   フォーム未入力の項目は会員情報で補う（ゲストでも送信できる）。
   受付番号 TO-000001… を発行し、ゲストは受付番号＋電話番号で返信を読める */
route('POST', '/api/inquiries', async (req, res) => {
  const b = await readBody(req);
  const s = getSession(req, 'member');
  const m = s ? db.members.find((x) => x.id === s.ownerId && !x.withdrawn) : null;
  if (!m && inquiryCreateRateLimited(req)) {
    return send(res, 429, { ok: false, error: 'お問い合わせの送信が多すぎます。時間をおいて再度お試しください' });
  }
  const name = String(b.name || (m && m.name) || '').trim();
  const phone = String(b.phone || (m && m.phone) || '').trim();
  const email = String(b.email || (m && m.email) || '').trim();
  const subject = String(b.subject || '').trim();
  const body = inquiryBodyOf(b);
  if (!name || !phone || !body) return send(res, 400, { ok: false, error: 'お名前・電話番号・お問い合わせ内容は必須です' });
  const vErr = validateInquiryFields({ name, phone, email, subject, body });
  if (vErr) return send(res, 400, { ok: false, error: vErr });
  ensureInquiries();
  /* 注文番号（または注文ID）が指定されたお問い合わせは、その注文のスレッドにまとめる。
     本人確認は会員本人（ログイン）か、注文の電話番号との一致。他人の注文には紐付けない */
  let order = null;
  const orderRef = String(b.orderNumber || b.orderId || '').trim();
  if (orderRef) {
    order = db.orders.find((o) => o.number === orderRef || o.id === orderRef) || null;
    const mine = order && !order.memberWithdrawn && ((m && order.memberId === m.id)
      || phoneMatches(order.customer && order.customer.phone, phone));
    if (!order || !mine) {
      return send(res, 404, { ok: false, error: '指定された注文が見つかりません。注文番号と電話番号をご確認ください' });
    }
    const existing = findOrderThread(order.id);
    if (existing) {
      if (existing.withdrawn) {
        return send(res, 404, { ok: false, error: '指定された注文が見つかりません。注文番号と電話番号をご確認ください' });
      }
      if (!existing.memberId && m) existing.memberId = m.id;
      if (!existing.name) existing.name = name;
      if (!existing.phone) existing.phone = phone;
      if (!existing.email && email) existing.email = email;
      if (!existing.orderNumber) existing.orderNumber = order.number;
      existing.kind = 'inquiry';
      if (!existing.number) {
        // 店舗発信だけのスレッド（受付番号なし）に合流した場合は受付番号を発行する
        db.settings.inquirySeq += 1;
        existing.number = 'TO-' + String(db.settings.inquirySeq).padStart(6, '0');
      }
      customerPostedInquiry(existing, body);
      return send(res, 200, { ok: true, number: existing.number, inquiry: inquiryCustomerView(existing) });
    }
  }
  db.settings.inquirySeq += 1;
  const now = new Date().toISOString();
  const t = {
    id: uid(), number: 'TO-' + String(db.settings.inquirySeq).padStart(6, '0'),
    kind: 'inquiry', memberId: m ? m.id : null,
    orderId: order ? order.id : null, orderNumber: order ? order.number : '',
    name, email, phone,
    subject: subject || (order ? `注文 ${order.number} について` : ''),
    status: '未対応',
    messages: [{ from: 'customer', body, at: now }],
    adminUnread: true, customerUnread: false, withdrawn: false, mergedNumbers: [],
    createdAt: now, updatedAt: now,
  };
  db.inquiries.push(t); saveDB();
  send(res, 200, { ok: true, number: t.number, inquiry: inquiryCustomerView(t) });
});
/* ゲスト：受付番号＋電話番号で自分のスレッドを開く（開いたら店舗返信を既読にする） */
route('POST', '/api/inquiries/lookup', async (req, res) => {
  const b = await readBody(req);
  if (authRateLimited(req, res, 'inquiry-lookup', String(b.number || ''))) return;
  const t = findInquiryByNumberPhone(b.number, b.phone);
  if (!t) { authFailRecord(req, 'inquiry-lookup', String(b.number || '')); return send(res, 404, { ok: false, error: 'お問い合わせが見つかりません。受付番号と電話番号をご確認ください' }); }
  authFailClear(req, 'inquiry-lookup', String(b.number || ''));
  t.customerUnread = false; saveDB();
  send(res, 200, { ok: true, inquiry: inquiryCustomerView(t) });
});
route('POST', '/api/inquiries/lookup/reply', async (req, res) => {
  const b = await readBody(req);
  if (authRateLimited(req, res, 'inquiry-lookup', String(b.number || ''))) return;
  const t = findInquiryByNumberPhone(b.number, b.phone);
  if (!t) { authFailRecord(req, 'inquiry-lookup', String(b.number || '')); return send(res, 404, { ok: false, error: 'お問い合わせが見つかりません' }); }
  authFailClear(req, 'inquiry-lookup', String(b.number || ''));
  const body = inquiryBodyOf(b);
  if (!body) return send(res, 400, { ok: false, error: '返信内容を入力してください' });
  const vErr = validateInquiryFields({ body });
  if (vErr) return send(res, 400, { ok: false, error: vErr });
  customerPostedInquiry(t, body);
  send(res, 200, { ok: true, inquiry: inquiryCustomerView(t) });
});
/* 会員：自分のメッセージ一覧（お問い合わせ＋店舗からのメッセージ。他人のものは読めない） */
function memberInquiryList(req, res) {
  const m = needMember(req, res);
  if (!m) return;
  const list = ensureInquiries().filter((t) => t.memberId === m.id)
    .sort((a, b) => String(b.updatedAt).localeCompare(String(a.updatedAt)))
    .map((t) => inquirySummary(t, false));
  send(res, 200, {
    ok: true, inquiries: list, messages: list,
    unreadCount: list.filter((t) => t.customerUnread).length,
  });
}
route('GET', '/api/member/inquiries', memberInquiryList);
/* いいね（お気に入り）：会員はサーバー保存。{productId, favorite:true/false} で設定、
   favorite省略時はトグル。ゲストは端末保存（localStorage）でこのAPIは使わない */
route('POST', '/api/member/favorites', async (req, res) => {
  const s = getSession(req, 'member');
  const m = s ? db.members.find((x) => x.id === s.ownerId) : null;
  if (!m || m.withdrawn) return send(res, 401, { ok: false, error: 'ログインが必要です' });
  const b = await readBody(req);
  const prod = db.products.find((x) => x.id === b.productId && isPublicProduct(x));
  if (!prod) return send(res, 404, { ok: false, error: '商品が見つかりません' });
  if (!Array.isArray(m.favoriteProductIds)) m.favoriteProductIds = [];
  const has = m.favoriteProductIds.includes(prod.id);
  const want = typeof b.favorite === 'boolean' ? b.favorite : !has;
  if (want && !has) m.favoriteProductIds.push(prod.id);
  if (!want && has) m.favoriteProductIds = m.favoriteProductIds.filter((id) => id !== prod.id);
  saveDB();
  send(res, 200, { ok: true, productId: prod.id, favorite: want,
    favoriteProductIds: [...m.favoriteProductIds], likeCount: likeCountOf(prod.id) });
});
route('GET', '/api/member/favorites', async (req, res) => {
  const s = getSession(req, 'member');
  const m = s ? db.members.find((x) => x.id === s.ownerId) : null;
  if (!m || m.withdrawn) return send(res, 401, { ok: false, error: 'ログインが必要です' });
  const ids = (Array.isArray(m.favoriteProductIds) ? m.favoriteProductIds : [])
    .filter((id) => db.products.some((p) => p.id === id && isPublicProduct(p)));
  send(res, 200, { ok: true, favoriteProductIds: ids });
});
route('GET', '/api/member/messages', memberInquiryList);
function memberInquiryDetail(req, res, p) {
  const m = needMember(req, res);
  if (!m) return;
  const t = ensureInquiries().find((x) => x.id === p.id && x.memberId === m.id);
  if (!t) return send(res, 404, { ok: false, error: 'メッセージが見つかりません' });
  t.customerUnread = false; saveDB(); // 開いたら既読
  send(res, 200, { ok: true, inquiry: inquiryCustomerView(t), unreadCount: inquiryCustomerUnreadCount(m.id) });
}
route('GET', '/api/member/inquiries/:id', memberInquiryDetail);
route('GET', '/api/member/messages/:id', memberInquiryDetail);
async function memberInquiryReply(req, res, p) {
  const m = needMember(req, res);
  if (!m) return;
  const t = ensureInquiries().find((x) => x.id === p.id && x.memberId === m.id);
  if (!t) return send(res, 404, { ok: false, error: 'メッセージが見つかりません' });
  const b = await readBody(req);
  const body = inquiryBodyOf(b);
  if (!body) return send(res, 400, { ok: false, error: '返信内容を入力してください' });
  const vErr = validateInquiryFields({ body });
  if (vErr) return send(res, 400, { ok: false, error: vErr });
  customerPostedInquiry(t, body);
  send(res, 200, { ok: true, inquiry: inquiryCustomerView(t), unreadCount: inquiryCustomerUnreadCount(m.id) });
}
route('POST', '/api/member/inquiries/:id/reply', memberInquiryReply);
route('POST', '/api/member/messages/:id/reply', memberInquiryReply);
/* ゲスト注文に紐付いた店舗メッセージへの返信：注文番号＋電話番号で本人確認する
   （会員本人の注文ならログインでも可。findCustomerOrder と同じ判定） */
route('POST', '/api/orders/lookup/messages/:id/reply', async (req, res, p) => {
  const b = await readBody(req);
  if (authRateLimited(req, res, 'order-lookup', String(b.number || ''))) return;
  const o = findCustomerOrder(req, b.number, b.phone);
  if (!o) { authFailRecord(req, 'order-lookup', String(b.number || '')); return send(res, 404, { ok: false, error: '注文が見つかりません。注文番号と電話番号をご確認ください' }); }
  authFailClear(req, 'order-lookup', String(b.number || ''));
  const t = ensureInquiries().find((x) => x.id === p.id && x.orderId === o.id);
  if (!t) return send(res, 404, { ok: false, error: 'メッセージが見つかりません' });
  const body = inquiryBodyOf(b);
  if (!body) return send(res, 400, { ok: false, error: '返信内容を入力してください' });
  const vErr = validateInquiryFields({ body });
  if (vErr) return send(res, 400, { ok: false, error: vErr });
  customerPostedInquiry(t, body);
  send(res, 200, { ok: true, inquiry: inquiryCustomerView(t) });
});
/* 店舗管理：お問い合わせ・メッセージ一覧（未読数付き） */
function adminInquiryList(req, res) {
  if (!needAdmin(req, res)) return;
  const list = [...ensureInquiries()]
    .sort((a, b) => String(b.updatedAt).localeCompare(String(a.updatedAt)))
    .map((t) => inquirySummary(t, true));
  send(res, 200, { ok: true, inquiries: list, messages: list, unreadCount: inquiryAdminUnreadCount() });
}
route('GET', '/api/admin/inquiries', adminInquiryList);
route('GET', '/api/admin/messages', adminInquiryList);
function adminInquiryDetail(req, res, p) {
  if (!needAdmin(req, res)) return;
  const t = ensureInquiries().find((x) => x.id === p.id);
  if (!t) return send(res, 404, { ok: false, error: 'メッセージが見つかりません' });
  t.adminUnread = false; saveDB(); // 開いたら既読
  send(res, 200, { ok: true, inquiry: inquiryAdminView(t), unreadCount: inquiryAdminUnreadCount() });
}
route('GET', '/api/admin/inquiries/:id', adminInquiryDetail);
route('GET', '/api/admin/messages/:id', adminInquiryDetail);
async function adminInquiryReply(req, res, p) {
  if (!needAdmin(req, res)) return;
  const t = ensureInquiries().find((x) => x.id === p.id);
  if (!t) return send(res, 404, { ok: false, error: 'メッセージが見つかりません' });
  const member = t.memberId ? db.members.find((x) => x.id === t.memberId) : null;
  if (t.withdrawn || (member && member.withdrawn)) {
    return send(res, 400, { ok: false, error: '退会済みのお客様のため、このスレッドには返信できません（連絡先は匿名化されています）' });
  }
  const b = await readBody(req);
  const body = inquiryBodyOf(b);
  if (!body) return send(res, 400, { ok: false, error: '返信内容を入力してください' });
  const vErr = validateInquiryFields({ body });
  if (vErr) return send(res, 400, { ok: false, error: vErr });
   adminPostedInquiry(t, body);
emailShopMessage(t, body); // メール通知（店舗からのメッセージ）
send(res, 200, { ok: true, inquiry: inquiryAdminView(t), unreadCount: inquiryAdminUnreadCount()});
}
route('POST', '/api/admin/inquiries/:id/reply', adminInquiryReply);
route('POST', '/api/admin/messages/:id/reply', adminInquiryReply);
async function adminInquiryStatus(req, res, p) {
  if (!needAdmin(req, res)) return;
  const t = ensureInquiries().find((x) => x.id === p.id);
  if (!t) return send(res, 404, { ok: false, error: 'メッセージが見つかりません' });
  const b = await readBody(req);
  if (!INQUIRY_STATUSES.includes(b.status)) return send(res, 400, { ok: false, error: '不正なステータスです' });
  t.status = b.status;
  t.updatedAt = new Date().toISOString();
  saveDB();
  send(res, 200, { ok: true, inquiry: inquiryAdminView(t), unreadCount: inquiryAdminUnreadCount() });
}
route('POST', '/api/admin/inquiries/:id/status', adminInquiryStatus);
route('POST', '/api/admin/messages/:id/status', adminInquiryStatus);
/* 店舗→お客様の新規メッセージ（会員詳細／注文詳細から送信）。
   memberId か orderId のどちらか（両方でも可）が必須で、注文紐付けは任意。
   会員宛てはマイページ「メッセージ」に、ゲスト注文宛ては注文状況の確認
   （注文番号＋電話番号）に表示される。メールは送信しない */
route('POST', '/api/admin/messages', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  const body = inquiryBodyOf(b);
  const subject = String(b.subject || '').trim();
  if (!body) return send(res, 400, { ok: false, error: 'メッセージ内容を入力してください' });
  const vErr = validateInquiryFields({ subject, body });
  if (vErr) return send(res, 400, { ok: false, error: vErr });
  let order = null;
  if (b.orderId) {
    order = db.orders.find((o) => o.id === String(b.orderId)) || null;
    if (!order) return send(res, 404, { ok: false, error: '注文が見つかりません' });
  }
  let member = null;
  if (b.memberId) {
    member = db.members.find((x) => x.id === String(b.memberId)) || null;
    if (!member) return send(res, 404, { ok: false, error: '会員が見つかりません' });
  }
  if (!member && !order) return send(res, 400, { ok: false, error: '送信先の会員または注文を指定してください' });
  if (order && member && order.memberId && order.memberId !== member.id) {
    return send(res, 400, { ok: false, error: '指定した注文はその会員の注文ではありません' });
  }
  if (order && member && !order.memberId) {
    return send(res, 400, { ok: false, error: '指定した注文はゲスト注文のため、会員には紐付けられません' });
  }
  if (!member && order && order.memberId) member = db.members.find((x) => x.id === order.memberId) || null;
  if (member && member.withdrawn) {
    return send(res, 400, { ok: false, error: '退会済みの会員にはメッセージを送れません' });
  }
  if (order && order.memberWithdrawn) {
    return send(res, 400, { ok: false, error: '退会済みのお客様の注文のため、メッセージを送れません' });
  }
  const name = member ? member.name : String((order.customer && order.customer.name) || '');
  const phone = member ? member.phone : String((order.customer && order.customer.phone) || '');
  const email = member ? member.email : String((order.customer && order.customer.email) || '');
  if (!member && !phone) {
    return send(res, 400, { ok: false, error: 'この注文には電話番号が無いため、お客様がメッセージを確認できません（店頭販売のゲスト注文など）' });
  }
  // 注文番号ごとにスレッドは1つ：注文指定ならその注文の既存スレッドへ、
  // 会員宛ての一般メッセージならその会員の一般スレッドへ追記する（メールは1通だけ）
  const existing = order ? findOrderThread(order.id)
    : (member ? findMemberGeneralThread(member.id) : null);
  if (existing) {
    appendAdminMessage(existing, body);
    if (!existing.memberId && member) existing.memberId = member.id;
    if (!existing.name && name) existing.name = name;
    if (!existing.phone && phone) existing.phone = phone;
    if (!existing.email && email) existing.email = email;
    if (order && !existing.orderNumber) existing.orderNumber = order.number;
    saveDB();
    emailShopMessage(existing, body); // メール通知（店舗からのメッセージ）
    return send(res, 200, { ok: true, inquiry: inquiryAdminView(existing), unreadCount: inquiryAdminUnreadCount() });
  }
  const now = new Date().toISOString();
  const t = {
    id: uid(), number: null, kind: 'shop',
    memberId: member ? member.id : null,
    orderId: order ? order.id : null,
    orderNumber: order ? order.number : '',
    name, email, phone,
    subject: subject || (order ? `注文 ${order.number} について` : '店舗からのメッセージ'),
    status: '対応中',
    messages: [{ from: 'admin', body, at: now }],
    adminUnread: false, customerUnread: true, withdrawn: false, mergedNumbers: [],
    createdAt: now, updatedAt: now,
  };
   ensureInquiries().push(t); saveDB();
emailShopMessage(t, body); // メール通知（店舗からのメッセージ）
send(res, 200, { ok: true, inquiry: inquiryAdminView(t), unreadCount: inquiryAdminUnreadCount()});
});

/* ---- 抽選販売（お客様・会員） ---- */
route('GET', '/api/lotteries', async (req, res) => {
  processLotteries();
  const list = [...ensureLotteries()].sort((a, b) => String(b.createdAt).localeCompare(String(a.createdAt)));
  send(res, 200, { ok: true, lotteries: list.map(lotteryPublic) });
});
route('GET', '/api/lotteries/:id', async (req, res, p) => {
  processLotteries();
  const l = ensureLotteries().find((x) => x.id === p.id);
  if (!l) return send(res, 404, { ok: false, error: '抽選が見つかりません' });
  send(res, 200, { ok: true, lottery: lotteryPublic(l) });
});
route('POST', '/api/member/lotteries/:id/enter', async (req, res, p) => {
  const m = needMember(req, res); if (!m) return;
  processLotteries();
  const l = ensureLotteries().find((x) => x.id === p.id);
  if (!l) return send(res, 404, { ok: false, error: '抽選が見つかりません' });
  if (l.cancelledAt) return send(res, 400, { ok: false, error: 'この抽選は中止になりました' });
  const now = Date.now();
  if (now < new Date(l.startsAt).getTime()) return send(res, 400, { ok: false, error: 'まだ応募受付前です' });
  if (l.drawnAt || now >= new Date(l.endsAt).getTime()) return send(res, 400, { ok: false, error: '応募受付は終了しています' });
  if ((l.entries || []).some((e) => e.memberId === m.id && e.status !== 'cancelled')) {
    return send(res, 400, { ok: false, error: '既に応募済みです（1人1回まで）' });
  }
  const needLevel = minRankLevel(l.minRank);
  if (needLevel > 0 && rankForMember(m.id).level < needLevel) {
    const tierName = rankDisplayName(rankTiersView().find((x) => x.id === l.minRank));
    return send(res, 400, { ok: false, error: `この抽選は${tierName}以上限定です（現在のランク：${rankDisplayName(rankForMember(m.id).tier)}）` });
  }
  // 応募取消後の再応募は同じレコードを復活させる
  let entry = (l.entries || []).find((e) => e.memberId === m.id);
  if (entry) { entry.status = 'entered'; entry.enteredAt = new Date().toISOString(); }
  else {
    entry = { id: uid(), memberId: m.id, status: 'entered', enteredAt: new Date().toISOString(), drawOrder: null, prizeProductId: null, deadlineAt: null, promoted: false };
    if (!Array.isArray(l.entries)) l.entries = [];
    l.entries.push(entry);
  }
  saveDB();
  send(res, 200, { ok: true, lottery: lotteryPublic(l) });
});
route('POST', '/api/member/lotteries/:id/cancel-entry', async (req, res, p) => {
  const m = needMember(req, res); if (!m) return;
  processLotteries();
  const l = ensureLotteries().find((x) => x.id === p.id);
  if (!l) return send(res, 404, { ok: false, error: '抽選が見つかりません' });
  const entry = (l.entries || []).find((e) => e.memberId === m.id);
  if (!entry || entry.status === 'cancelled') return send(res, 404, { ok: false, error: '応募が見つかりません' });
  if (entry.status === 'winner') {
    if (lotteryEntryOrder(entry)) return send(res, 400, { ok: false, error: '購入手続き済みのため辞退できません' });
    releaseLotteryWinner(l, entry, 'declined'); // 辞退→補欠繰り上げ
    saveDB();
    return send(res, 200, { ok: true, lottery: lotteryPublic(l) });
  }
  if (l.drawnAt) return send(res, 400, { ok: false, error: '抽選後の応募取消はできません' });
  entry.status = 'cancelled';
  saveDB();
  send(res, 200, { ok: true, lottery: lotteryPublic(l) });
});
route('GET', '/api/member/lotteries', async (req, res) => {
  const m = needMember(req, res); if (!m) return;
  processLotteries();
  const list = [];
  for (const l of ensureLotteries()) {
    const e = (l.entries || []).find((x) => x.memberId === m.id && x.status !== 'cancelled');
    if (!e) continue;
    const prod = db.products.find((x) => x.id === l.productId);
    const prize = e.prizeProductId ? db.products.find((x) => x.id === e.prizeProductId) : null;
    const order = lotteryEntryOrder(e);
    let statusLabel = '応募中';
    if (l.cancelledAt) statusLabel = '中止';
    else if (e.status === 'winner') statusLabel = order ? '購入手続き済み' : (e.promoted ? '繰り上げ当選' : '当選');
    else if (e.status === 'waitlist') statusLabel = '落選（補欠）';
    else if (e.status === 'declined') statusLabel = '辞退済み';
    else if (e.status === 'expired') statusLabel = '期限切れ';
    list.push({
      id: l.id, title: l.title, image: imageUrlOrEmpty(l.image) || (prod ? imageUrlOrEmpty(prod.image) : ''), price: yen(l.price),
      status: lotteryStatus(l), entryStatus: e.status, statusLabel,
      startsAt: l.startsAt, endsAt: l.endsAt, deadlineAt: e.deadlineAt || null, promoted: !!e.promoted,
      combineAllowed: lotteryCombineAllowed(l),
      // 当選者専用商品の購入手続き（落札分と同じ画面を使う）
      prizeProductId: prize ? prize.id : null,
      prizeName: prize ? prize.name : null, prizePrice: prize ? effectivePrice(prize) : null,
      prizeImage: prize ? imageUrlOrEmpty(prize.image) : '',
      prizeTaxMode: prize ? prize.taxMode : '', prizeParcelSize: prize ? productParcelSize(prize) : '60',
      prizePackingFeeMode: prize ? productPackingModeOf(prize.packingFeeMode) : '',
      prizePackingFee: prize ? packingFeeOf(prize.packingFee, 0) : 0,
      prizeAllowedDeliveryMethodIds: prize ? productAllowedMethodIds(prize) : null,
      prizeExpiresAt: e.deadlineAt || null, prizeLabel: '当選価格',
      orderNumber: order ? order.number : null,
    });
  }
  list.sort((a, b) => String(b.endsAt).localeCompare(String(a.endsAt)));
  send(res, 200, { ok: true, lotteries: list });
});

/* ランキング（お客様向け）：種別×全期間／今月。順位・表示名・値だけを返し、
   ログイン中は自分の順位・値（非表示設定中も本人分だけ）も返す。管理設定OFFでは空を返す */
route('GET', '/api/ranking', async (req, res) => {
  const q = new URL(req.url, 'http://localhost').searchParams;
  const type = q.get('type') || 'purchaseCount';
  const period = q.get('period') || 'all';
  if (!RANKING_TYPES[type]) return send(res, 400, { ok: false, error: 'ランキングの種類が不正です' });
  if (!['all', 'month'].includes(period)) return send(res, 400, { ok: false, error: 'ランキングの期間が不正です' });
  if (!rankingEnabled()) {
    return send(res, 200, { ok: true, enabled: false, type, period, label: RANKING_TYPES[type].label, unit: RANKING_TYPES[type].unit, month: null, entries: [], own: null });
  }
  finalizeAuctions();
  processLotteries();
  const s = getSession(req, 'member');
  const self = s ? db.members.find((x) => x.id === s.ownerId && !x.withdrawn) || null : null;
  const r = rankingResult(type, period, self);
  send(res, 200, {
    ok: true, enabled: true, type, period,
    label: RANKING_TYPES[type].label, unit: RANKING_TYPES[type].unit,
    month: period === 'month' ? rankingCurrentMonth() : null,
    entries: r.entries, own: r.own,
  });
});

/* ---- オークション（お客様・会員） ---- */
route('GET', '/api/auctions', async (req, res) => {
  finalizeAuctions();
  const rank = { '開催中': 0, '開催前': 1 };
  // 期限切れはお客様一覧（上）から消す。履歴はマイページ・管理画面に残る（§167）
  const list = db.auctions.filter((a) => !auctionPrizeExpired(a)).sort((a, b) => {
    const ra = rank[auctionStatus(a)] !== undefined ? rank[auctionStatus(a)] : 2;
    const rb = rank[auctionStatus(b)] !== undefined ? rank[auctionStatus(b)] : 2;
    if (ra !== rb) return ra - rb;
    if (ra === 0) return String(a.endsAt).localeCompare(String(b.endsAt));
    if (ra === 1) return String(a.startsAt).localeCompare(String(b.startsAt));
    return String(b.finalizedAt || b.endsAt).localeCompare(String(a.finalizedAt || a.endsAt));
  });
  send(res, 200, { ok: true, auctions: list.map((a) => auctionPublic(a, false)) });
});
route('GET', '/api/auctions/:id', async (req, res, p) => {
  finalizeAuctions();
  const a = db.auctions.find((x) => x.id === p.id);
  if (!a) return send(res, 404, { ok: false, error: 'オークションが見つかりません' });
  send(res, 200, { ok: true, auction: auctionPublic(a, true) });
});
route('POST', '/api/member/auctions/:id/bid', async (req, res, p) => {
  const m = needMember(req, res);
  if (!m) return;
  finalizeAuctions();
  const a = db.auctions.find((x) => x.id === p.id);
  if (!a) return send(res, 404, { ok: false, error: 'オークションが見つかりません' });
  const b = await readBody(req);
  const err = placeBid(a, m, Number(b.amount));
  if (err) return send(res, 400, { ok: false, error: err });
  saveDB();
  send(res, 200, { ok: true, auction: auctionPublic(a, true) });
});
route('POST', '/api/member/auctions/:id/buy-now', async (req, res, p) => {
  const m = needMember(req, res);
  if (!m) return;
  finalizeAuctions();
  const a = db.auctions.find((x) => x.id === p.id);
  if (!a) return send(res, 404, { ok: false, error: 'オークションが見つかりません' });
  if (!(yen(a.buyNowPrice) > 0)) return send(res, 400, { ok: false, error: 'この出品に即決価格は設定されていません' });
  if (auctionCurrentPrice(a) >= yen(a.buyNowPrice) && a.bids.length) return send(res, 400, { ok: false, error: '現在価格が即決価格に達しているため、即決はできません' });
  const err = placeBid(a, m, yen(a.buyNowPrice));
  if (err) return send(res, 400, { ok: false, error: err });
  saveDB();
  send(res, 200, { ok: true, auction: auctionPublic(a, true) });
});
/* マイページ用：自分の入札・落札一覧。落札分は購入手続き（通常注文フロー）への導線情報を含む */
route('GET', '/api/member/auctions', async (req, res) => {
  const m = needMember(req, res);
  if (!m) return;
  finalizeAuctions();
  const list = db.auctions
    .filter((a) => a.winnerId === m.id || (a.bids || []).some((b) => b.memberId === m.id))
    .map((a) => {
      const myBids = (a.bids || []).filter((b) => b.memberId === m.id);
      const top = auctionTopBid(a);
      const order = auctionActiveOrder(a);
      const prod = a.prizeProductId ? db.products.find((x) => x.id === a.prizeProductId) : null;
      return {
        id: a.id, title: a.title, image: imageUrlOrEmpty(a.image), status: auctionStatus(a),
        startsAt: a.startsAt, endsAt: a.endsAt, finalizedAt: a.finalizedAt || null,
        currentPrice: auctionCurrentPrice(a), bidCount: a.bids ? a.bids.length : 0,
        myMaxBid: myBids.length ? Math.max(...myBids.map((b) => yen(b.amount))) : null,
        leading: !!top && top.memberId === m.id && !a.finalizedAt,
        winner: a.winnerId === m.id,
        prizeProductId: a.prizeProductId || null,
        prizePrice: prod ? effectivePrice(prod) : null,
        prizeTaxMode: prod ? productTaxModeOf(prod.taxMode) : '',
        prizePackingFeeMode: prod ? productPackingModeOf(prod.packingFeeMode) : '',
        prizePackingFee: prod ? packingFeeOf(prod.packingFee, 0) : 0,
        prizeParcelSize: prod ? productParcelSize(prod) : '60',
        prizeAllowedDeliveryMethodIds: prod ? productAllowedMethodIds(prod) : null,
        prizeName: prod ? prod.name : null,
        prizeExpiresAt: auctionPrizeExpiresAt(a),
        expired: auctionPrizeExpired(a),
        orderId: order ? order.id : null, orderNumber: order ? order.number : null,
      };
    })
    .sort((a, b) => String(b.endsAt).localeCompare(String(a.endsAt)));
  send(res, 200, { ok: true, auctions: list });
});

/* ---- 注文 ---- */
function validateOrderItems(items) {
  if (!Array.isArray(items) || !items.length) return '商品が選択されていません';
  for (const it of items) {
    const p = db.products.find((x) => x.id === it.productId);
    if (!p) return '商品が見つかりません';
    if (p.storeOnly) return `「${p.name}」は店頭専用商品のため、オンラインでは購入できません`;
    if (!p.active) return `「${p.name}」は現在販売を停止しています`;
    const v = findVariant(p, it.variantId || '');
    if (!v) return `「${p.name}」の状態が見つかりません`;
    const qty = parseInt(it.qty, 10);
    if (!qty || qty < 1) return `「${orderItemName(p, v)}」の数量が不正です`;
    if (qty > Number(v.stock || 0)) return `「${orderItemName(p, v)}」の在庫が不足しています（在庫 ${v.stock} 点）`;
  }
  return null;
}
/* 注文明細を商品単位に合算した [{product, qty}]（個数・ランク制限／小型配送／梱包／
   サイズアップ／配送方法制限は状態を分けず商品全体で判定する従来ルール） */
function aggregateOrderEntries(mergedItems) {
  const byProduct = new Map();
  for (const it of mergedItems) {
    const cur = byProduct.get(it.productId) || { product: db.products.find((x) => x.id === it.productId), qty: 0 };
    cur.qty += it.qty;
    byProduct.set(it.productId, cur);
  }
  return [...byProduct.values()];
}

/* クーポンの事前確認（お客様用）：バーコード番号とカート明細で割引額・使えない理由を返す。
   ここでは使用回数を消費しない（確定は注文時）。会員ランク判定はログイン中の会員で行う */
/* ---- 店頭抽選キャンペーン（§164・§165）：店に貼ったQRから抽選画面へ直接入る。
   応募方法は作成時に選ぶ：レシート番号（receipt）／レシートなし（none）／
   ランダム発行番号（random、店で配る推測されにくい番号）。
   結果はその場（instant）か、応募期間終了後の発表日（announce）に確認できる。
   レシートは応募期間内の購入だけ有効。表示方法：サイト内表示（public）／
   QRのみの隠し抽選（qr）。QRのみはサイト内一覧・バナーに出さない */
function ensureLotteryCampaigns() {
  if (!Array.isArray(db.lotteryCampaigns)) db.lotteryCampaigns = [];
  if (!Array.isArray(db.lotteryDraws)) db.lotteryDraws = [];
  if (!Array.isArray(db.lotteryTickets)) db.lotteryTickets = [];
  if (!Number.isInteger(db.settings.lotteryPrizeSeq) || db.settings.lotteryPrizeSeq < 0) db.settings.lotteryPrizeSeq = 0;
  return true;
}
function lotteryTodayJst() {
  return new Intl.DateTimeFormat('en-CA', { timeZone: 'Asia/Tokyo', year: 'numeric', month: '2-digit', day: '2-digit' }).format(new Date());
}
function lotteryDateJst(iso) {
  if (!iso) return '';
  const t = Date.parse(iso);
  if (!Number.isFinite(t)) return '';
  return new Intl.DateTimeFormat('en-CA', { timeZone: 'Asia/Tokyo', year: 'numeric', month: '2-digit', day: '2-digit' }).format(new Date(t));
}
function lotteryRandomCode(len) {
  const chars = 'ABCDEFGHJKMNPQRSTUVWXYZ23456789';
  let code = '';
  for (let j = 0; j < len; j++) code += chars[crypto.randomInt(chars.length)];
  return code;
}
function newLotteryCode() {
  ensureLotteryCampaigns();
  for (let i = 0; i < 100; i++) {
    const code = lotteryRandomCode(6);
    if (!db.lotteryCampaigns.some((c) => c.code === code)) return code;
  }
  return uid().slice(0, 6).toUpperCase();
}
/* 応募受付番号（発表日に結果を確認するための番号）。推測されにくい8文字 */
function newLotteryEntryNumber() {
  ensureLotteryCampaigns();
  for (let i = 0; i < 100; i++) {
    const num = 'EN-' + lotteryRandomCode(8);
    if (!db.lotteryDraws.some((d) => d.entryNumber === num)) return num;
  }
  return 'EN-' + uid().slice(0, 8).toUpperCase();
}
/* ランダム発行番号（店で配る抽選券番号）。LT-XXXX-XXXX の8文字＝約1兆通り */
function newLotteryTicketNumber() {
  ensureLotteryCampaigns();
  for (let i = 0; i < 100; i++) {
    const raw = lotteryRandomCode(8);
    const num = 'LT-' + raw.slice(0, 4) + '-' + raw.slice(4);
    if (!db.lotteryTickets.some((t) => t.number === num)) return num;
  }
  return 'LT-' + uid().slice(0, 4).toUpperCase() + '-' + uid().slice(0, 4).toUpperCase();
}
function normalizeLotteryTicketNumber(raw) {
  const s = String(raw || '').trim().toUpperCase().replace(/[\s　-]/g, '');
  const m = /^LT([A-Z0-9]{8})$/.exec(s);
  return m ? 'LT-' + m[1].slice(0, 4) + '-' + m[1].slice(4) : '';
}
function normalizeLotteryEntryNumber(raw) {
  const s = String(raw || '').trim().toUpperCase().replace(/[\s　-]/g, '');
  const m = /^EN([A-Z0-9]{8})$/.exec(s);
  return m ? 'EN-' + m[1] : '';
}
/* §181 当選番号の指定：レシート番号（POS-…／EC-…）・抽選番号（LT-…）・
   応募受付番号（EN-…）のどれでも指定できる。何も指定しなければランダム */
function normalizeManualWinNumber(raw) {
  return normalizeReceiptNumber(raw) || normalizeLotteryTicketNumber(raw)
    || normalizeLotteryEntryNumber(raw) || '';
}
function manualWinNumbersOf(c) {
  return Array.isArray(c && c.manualWinNumbers) ? c.manualWinNumbers : [];
}
/* §205 キャンペーンの種類：抽選（lottery）／先着（first）／全員プレゼント（everyone）。
   既存データは種類なし＝抽選としてそのまま動く */
function lotteryCampaignType(c) {
  return ['first', 'everyone'].includes(c && c.campaignType) ? c.campaignType : 'lottery';
}
function lotteryWinCount(c) {
  ensureLotteryCampaigns();
  return db.lotteryDraws.filter((d) => d.campaignId === c.id && d.result === 'win').length;
}
/* 先着の残り人数（先着以外は null） */
function lotteryRemaining(c) {
  if (lotteryCampaignType(c) !== 'first') return null;
  return Math.max(0, (Number(c.capacity) || 0) - lotteryWinCount(c));
}
function lotteryEntryMethod(c) {
  return ['receipt', 'none', 'random'].includes(c.entryMethod) ? c.entryMethod : 'receipt';
}
function lotteryResultMode(c) {
  return c.resultMode === 'announce' ? 'announce' : 'instant';
}
/* 発表日を過ぎて結果が見られるか（その場発表は常に見られる） */
function lotteryResultOpen(c) {
  if (lotteryResultMode(c) !== 'announce') return true;
  return !!c.announceDate && lotteryTodayJst() >= c.announceDate;
}
function parseLotteryCampaignBody(b, base) {
  const pick = (k, dflt) => (b[k] !== undefined ? b[k] : (base ? base[k] : dflt));
  const name = String(pick('name', '') || '').trim().slice(0, 60);
  if (!name) return { error: '抽選名を入力してください（例：オープン記念抽選）' };
  const prizeName = String(pick('prizeName', '') || '').trim().slice(0, 60);
  if (!prizeName) return { error: '景品名を入力してください（例：500円引きクーポン）' };
  const prizeType = ['item', 'couponAmount', 'couponPercent'].includes(pick('prizeType', 'item')) ? pick('prizeType', 'item') : 'item';
  const prizeValue = Number(pick('prizeValue', 0));
  if (prizeType !== 'item' && (!Number.isInteger(prizeValue) || prizeValue < 1
    || (prizeType === 'couponPercent' && prizeValue > 100) || prizeValue > 9999999)) {
    return { error: prizeType === 'couponPercent' ? 'クーポンの割引率は1〜100%の整数で入力してください' : 'クーポンの割引額は1円以上の整数で入力してください' };
  }
  const winPercent = Number(pick('winPercent', 10));
  if (!Number.isFinite(winPercent) || winPercent < 0 || winPercent > 100) return { error: '当選確率は0〜100%で入力してください' };
  const intOr0 = (k, max) => {
    const v = pick(k, 0);
    if (v === '' || v === null || v === undefined) return 0;
    const n = Number(v);
    return Number.isInteger(n) && n >= 0 && n <= max ? n : -1;
  };
  const maxWinners = intOr0('maxWinners', 999999);
  const capacity = intOr0('capacity', 999999);
  const minPurchase = intOr0('minPurchase', 99999999);
  const couponValidDays = intOr0('couponValidDays', 3650);
  if (maxWinners < 0 || capacity < 0 || minPurchase < 0 || couponValidDays < 0) return { error: '当選数上限・定員・最低購入金額・クーポン有効日数は0以上の整数で入力してください' };
  /* §205 種類：抽選／先着（定員まで全員当選）／全員プレゼント（期間内は全員） */
  const campaignType = ['first', 'everyone'].includes(pick('campaignType', 'lottery'))
    ? pick('campaignType', 'lottery') : 'lottery';
  if (campaignType === 'first' && capacity < 1) return { error: '先着の定員を1人以上で入力してください' };
  const dateOrEmpty = (k) => {
    const v = String(pick(k, '') || '').trim();
    if (!v) return '';
    return /^\d{4}-\d{2}-\d{2}$/.test(v) && !Number.isNaN(Date.parse(v + 'T00:00:00+09:00')) ? v : null;
  };
  const startsAt = dateOrEmpty('startsAt'), expiresAt = dateOrEmpty('expiresAt');
  const announceDate = dateOrEmpty('announceDate');
  if (startsAt === null || expiresAt === null || announceDate === null) return { error: '日付が不正です' };
  if (startsAt && expiresAt && startsAt > expiresAt) return { error: '応募開始日が応募終了日より後になっています' };
  if (campaignType === 'everyone' && !expiresAt) return { error: '全員プレゼントは終了日（何日まで）を選んでください' };
  /* 応募方法：レシート番号／レシートなし／ランダム発行番号 */
  const entryMethod = ['receipt', 'none', 'random'].includes(pick('entryMethod', 'receipt'))
    ? pick('entryMethod', 'receipt') : 'receipt';
  /* 結果発表：その場／発表日に確認 */
  /* 先着・全員プレゼントはその場で結果が分かる形だけ（発表日は抽選のみ） */
  const resultMode = campaignType === 'lottery' && pick('resultMode', 'instant') === 'announce' ? 'announce' : 'instant';
  if (resultMode === 'announce') {
    if (!announceDate) return { error: '発表日を選んでください（結果が見られる日）' };
    if (expiresAt && announceDate <= expiresAt) {
      return { error: '発表日は応募終了日（' + expiresAt + '）の翌日以降にしてください' };
    }
    if (startsAt && announceDate < startsAt) return { error: '発表日が応募開始日より前になっています' };
  }
  /* §181 当選番号の指定（任意・複数可）。空欄ならランダム抽選。
     指定した番号だけが当選し、それ以外ははずれになる */
  const manualRaw = pick('manualWinNumbers', []);
  const manualList = Array.isArray(manualRaw) ? manualRaw
    : String(manualRaw || '').split(/[\n,、\s　]+/);
  const manualWinNumbers = [];
  for (const rawNum of manualList) {
    if (!String(rawNum || '').trim()) continue;
    const num = normalizeManualWinNumber(rawNum);
    if (!num) return { error: '当選番号「' + String(rawNum).trim().slice(0, 30) + '」の形が正しくありません（例：POS-000001／LT-ABCD-2345）' };
    if (!manualWinNumbers.includes(num)) manualWinNumbers.push(num);
  }
  if (manualWinNumbers.length > 1000) return { error: '指定できる当選番号は1,000件までです' };
  /* 当選番号の指定は抽選だけ（先着・全員プレゼントでは使わない） */
  const manualWinNumbersFinal = campaignType === 'lottery' ? manualWinNumbers : [];
  /* 表示方法は作成時に選ぶ。QRのみ（qr）はサイト内に出さない隠し抽選 */
  const visibility = pick('visibility', 'qr') === 'public' ? 'public' : 'qr';
  return { fields: { name, prizeName, prizeType, prizeValue: prizeType === 'item' ? 0 : prizeValue,
    winPercent, maxWinners,
    /* 購入金額の条件はレシート応募のときだけ意味がある */
    minPurchase: entryMethod === 'receipt' ? minPurchase : 0,
    couponValidDays: couponValidDays || 30,
    startsAt, expiresAt, entryMethod, resultMode,
    announceDate: resultMode === 'announce' ? announceDate : '',
    manualWinNumbers: manualWinNumbersFinal,
    campaignType, capacity: campaignType === 'first' ? capacity : 0,
    visibility, active: pick('active', true) !== false } };
}
function lotteryCampaignState(c) {
  const today = lotteryTodayJst();
  if (c.active === false) return '停止中';
  if (c.startsAt && today < c.startsAt) return '開始前';
  if (!c.expiresAt || today <= c.expiresAt) {
    /* §205 先着は定員に達したら終了表示 */
    if (lotteryCampaignType(c) === 'first' && lotteryRemaining(c) <= 0) return '定員終了';
    return '開催中';
  }
  /* 応募期間が終わった後、発表日までは発表待ち、発表日からは結果確認できる */
  if (lotteryResultMode(c) === 'announce') return lotteryResultOpen(c) ? '発表中' : '発表待ち';
  return '終了';
}
function lotteryCampaignAdminView(c) {
  ensureLotteryCampaigns();
  const draws = db.lotteryDraws.filter((d) => d.campaignId === c.id);
  const tickets = db.lotteryTickets.filter((t) => t.campaignId === c.id);
  /* 発表日前は管理画面でも当落を伏せる（応募件数だけ見える） */
  const reveal = lotteryResultOpen(c);
  const maskedDraws = draws.slice()
    .sort((a, b) => String(b.createdAt).localeCompare(String(a.createdAt))).slice(0, 200)
    .map((d) => {
      const { entryKeyHash, ...rest } = d;
      rest.couponUsed = d.couponId
        ? (Array.isArray(db.couponUsages) && db.couponUsages.some((u) => u.couponId === d.couponId && u.status === 'used'))
        : false;
      if (reveal) return rest;
      return { ...rest, result: 'pending', prizeName: '', prizeType: '', prizeBarcode: '', couponId: '' };
    });
  return { ...c, manualWinNumbers: manualWinNumbersOf(c), entryMethod: lotteryEntryMethod(c), resultMode: lotteryResultMode(c),
    campaignType: lotteryCampaignType(c), capacity: Number(c.capacity) || 0, remaining: lotteryRemaining(c),
    announceDate: c.announceDate || '', state: lotteryCampaignState(c),
    drawCount: draws.length,
    winCount: reveal ? draws.filter((d) => d.result === 'win').length : null,
    ticketCount: tickets.length,
    ticketUnusedCount: tickets.filter((t) => !t.usedAt).length,
    tickets: tickets.slice().sort((a, b) => String(a.createdAt).localeCompare(String(b.createdAt))).slice(-2000),
    draws: maskedDraws };
}
function lotteryCampaignPublicView(c) {
  const state = lotteryCampaignState(c);
  return { code: c.code, name: c.name, prizeName: c.prizeName, minPurchase: c.minPurchase || 0,
    campaignType: lotteryCampaignType(c), capacity: Number(c.capacity) || 0,
    remaining: lotteryRemaining(c),
    startsAt: c.startsAt || '', expiresAt: c.expiresAt || '', state,
    entryMethod: lotteryEntryMethod(c), resultMode: lotteryResultMode(c),
    announceDate: c.announceDate || '',
    entryOpen: state === '開催中',
    resultOpen: lotteryResultOpen(c),
    shopName: db.settings.shopName || '' };
}
function nextPrizeBarcode() {
  ensureLotteryCampaigns();
  let num;
  do {
    db.settings.lotteryPrizeSeq += 1;
    const digits = String(db.settings.lotteryPrizeSeq).padStart(6, '0');
    num = 'W' + digits + memberNumberCheckDigit(digits);
  } while (db.lotteryDraws.some((d) => d.prizeBarcode === num));
  return num;
}
/* 当選景品の発行は結果が見られる時点で行う（発表日抽選は発表日に確認したとき。
   クーポンの有効日数も発行日から数える） */
function issueLotteryPrize(c, draw) {
  if (draw.result !== 'win' || draw.prizeBarcode) return;
  draw.prizeName = c.prizeName;
  draw.prizeType = c.prizeType;
  if (c.prizeType === 'item') {
    draw.prizeBarcode = nextPrizeBarcode();
  } else {
    /* 当選クーポンは1回だけ使えるバーコードを発行する。
       配布方法 prize はマイページ配信でも紙・画像でもなく、当選画面だけに出る */
    ensureCoupons();
    const exp = new Date(Date.now() + (c.couponValidDays || 30) * 86400000);
    const cpn = { id: uid(), barcode: nextCouponBarcode(),
      name: c.name + ' 当選クーポン',
      discountType: c.prizeType === 'couponPercent' ? 'percent' : 'amount',
      discountValue: c.prizeValue, maxDiscount: 0, startsAt: '',
      expiresAt: lotteryDateJst(exp.toISOString()),
      usageLimitTotal: 1, usageLimitPerMember: 0, minSubtotal: 0,
      audience: 'all', rankTierId: '', targetType: 'all', targetCategory: '',
      targetProductIds: [], channels: 'both', distribution: 'prize', active: true,
      createdAt: new Date().toISOString(), updatedAt: new Date().toISOString() };
    db.coupons.push(cpn);
    draw.prizeBarcode = cpn.barcode;
    draw.couponId = cpn.id;
    draw.couponExpiresAt = cpn.expiresAt;
  }
  draw.revealedAt = new Date().toISOString();
}
/* §181 当選を取り消すとき景品を無効にする（交換済み・クーポン使用済みは呼び出し側で止める） */
function clearLotteryPrize(draw) {
  if (draw.couponId && Array.isArray(db.coupons)) {
    const cpn = db.coupons.find((x) => x.id === draw.couponId);
    if (cpn) cpn.active = false;
  }
  draw.prizeName = ''; draw.prizeType = ''; draw.prizeBarcode = '';
  draw.couponId = ''; draw.couponExpiresAt = ''; draw.revealedAt = null;
}
function lotteryDrawIdentifiers(d) {
  return [d.orderNumber, d.ticketNumber, d.entryNumber].filter(Boolean);
}
/* §181 指定した当選番号を既存の応募にも反映する（応募後に番号を指定した場合）。
   一致する応募は当選にする。発表前で指定外の当選ははずれに戻すが、
   既に結果が見えている当選は取り消さない。交換済み・クーポン使用済みは変えない */
function applyManualWinNumbers(c) {
  if (lotteryCampaignType(c) !== 'lottery') return;
  const manual = manualWinNumbersOf(c);
  if (!manual.length) return;
  const reveal = lotteryResultOpen(c);
  for (const d of db.lotteryDraws.filter((x) => x.campaignId === c.id)) {
    if (d.redeemedAt) continue;
    if (d.couponId && Array.isArray(db.couponUsages)
      && db.couponUsages.some((u) => u.couponId === d.couponId && u.status === 'used')) continue;
    const match = lotteryDrawIdentifiers(d).some((num) => manual.includes(num));
    if (match && d.result !== 'win') {
      d.result = 'win';
      if (reveal) issueLotteryPrize(c, d);
    } else if (match && reveal && !d.prizeBarcode) {
      issueLotteryPrize(c, d);
    } else if (!match && d.result === 'win' && !reveal) {
      d.result = 'lose';
      clearLotteryPrize(d);
    }
  }
}
function lotteryDrawPublicResult(c, draw) {
  if (!lotteryResultOpen(c)) {
    return { ok: true, result: 'pending', announceDate: c.announceDate || '',
      entryNumber: draw.entryNumber || '', orderNumber: draw.orderNumber || '',
      ticketNumber: draw.ticketNumber || '' };
  }
  issueLotteryPrize(c, draw);
  return { ok: true, result: draw.result, campaignType: lotteryCampaignType(c),
    remaining: lotteryRemaining(c), prizeName: draw.result === 'win' ? draw.prizeName : '',
    prizeType: draw.result === 'win' ? draw.prizeType : '',
    prizeBarcode: draw.result === 'win' ? draw.prizeBarcode : '',
    couponExpiresAt: draw.couponExpiresAt || '',
    entryNumber: draw.entryNumber || '', orderNumber: draw.orderNumber || '',
    orderTotal: draw.orderTotal || 0, ticketNumber: draw.ticketNumber || '',
    announceDate: c.announceDate || '' };
}
/* §181 レシート番号の正規化：バーコードは POS-000001 の形で印字し、
   読み取り時はハイフン除去で POS000001 になる。どちらでも同じ番号にそろえる */
function normalizeReceiptNumber(raw) {
  const s = String(raw || '').trim().toUpperCase().replace(/[\s　-]/g, '');
  const m = /^(POS|EC)(\d{1,9})$/.exec(s);
  return m ? m[1] + '-' + m[2].padStart(6, '0') : '';
}
/* §181 レシートを読み取ったときの表示用：レシート内容＋そのレシートでの抽選結果。
   発表日前は当落を伏せる。結果が見られる当選は景品を発行してから出す
   （クーポンの有効日数は発行日から。お客様が結果確認する前に店員が読み取っても同じ） */
function receiptLotteryView(order) {
  ensureLotteryCampaigns();
  let issued = false;
  const draws = db.lotteryDraws.filter((d) => d.orderId === order.id)
    .sort((a, b) => String(a.createdAt).localeCompare(String(b.createdAt)))
    .map((d) => {
      const c = db.lotteryCampaigns.find((x) => x.id === d.campaignId);
      const reveal = c ? lotteryResultOpen(c) : true;
      if (reveal && d.result === 'win' && !d.prizeBarcode && c) { issueLotteryPrize(c, d); issued = true; }
      const couponUsed = d.couponId
        ? (Array.isArray(db.couponUsages) && db.couponUsages.some((u) => u.couponId === d.couponId && u.status === 'used'))
        : false;
      if (!reveal) {
        return { id: d.id, campaignName: d.campaignName || (c ? c.name : ''), entryNumber: d.entryNumber || '',
          createdAt: d.createdAt, result: 'pending', announceDate: c ? (c.announceDate || '') : '',
          prizeName: '', prizeType: '', prizeBarcode: '', redeemedAt: null, redeemedBy: '',
          couponExpiresAt: '', couponUsed: false, exchangeable: false };
      }
      return { id: d.id, campaignName: d.campaignName || (c ? c.name : ''), entryNumber: d.entryNumber || '',
        createdAt: d.createdAt, result: d.result,
        prizeName: d.result === 'win' ? (d.prizeName || '') : '',
        prizeType: d.result === 'win' ? (d.prizeType || '') : '',
        prizeBarcode: d.result === 'win' ? (d.prizeBarcode || '') : '',
        redeemedAt: d.redeemedAt || null, redeemedBy: d.redeemedBy || '',
        couponExpiresAt: d.couponExpiresAt || '', couponUsed,
        exchangeable: d.result === 'win' && d.prizeType === 'item' && !d.redeemedAt
          && order.status !== 'キャンセル' && !!order.paid };
    });
  if (issued) saveDB();
  return {
    order: { id: order.id, number: order.number || '', channel: order.channel || '',
      status: order.status || '', paid: !!order.paid,
      createdAt: order.createdAt || '', paidAt: order.paidAt || '',
      total: yen(order.total), paymentMethod: orderPaymentLabel(order),
      memberNumber: orderMemberNumberOf(order),
      customerName: (order.customer && order.customer.name) || '',
      items: (order.items || []).map((it) => ({ name: it.name || '', qty: yen(it.qty) || 1,
        unitPrice: yen(it.unitPrice), pointsOnly: !!it.pointsOnly,
        requiredPoints: yen(it.requiredPoints) })) },
    draws,
  };
}
/* §183 抽選番号（LT-…）・応募受付番号（EN-…）を読み取ったときの表示用。
   レシート表示と同じく発表日前は当落を伏せ、交換できる当選だけ exchangeable */
function lotteryDrawScanView(d) {
  ensureLotteryCampaigns();
  const c = db.lotteryCampaigns.find((x) => x.id === d.campaignId);
  const reveal = c ? lotteryResultOpen(c) : true;
  if (reveal && d.result === 'win' && !d.prizeBarcode && c) { issueLotteryPrize(c, d); saveDB(); }
  const couponUsed = d.couponId
    ? (Array.isArray(db.couponUsages) && db.couponUsages.some((u) => u.couponId === d.couponId && u.status === 'used'))
    : false;
  if (!reveal) {
    return { id: d.id, campaignName: d.campaignName || (c ? c.name : ''), entryNumber: d.entryNumber || '',
      ticketNumber: d.ticketNumber || '', orderNumber: d.orderNumber || '',
      createdAt: d.createdAt, result: 'pending', announceDate: c ? (c.announceDate || '') : '',
      prizeName: '', prizeType: '', prizeBarcode: '', redeemedAt: null, redeemedBy: '',
      couponExpiresAt: '', couponUsed: false, exchangeable: false };
  }
  const order = d.orderId ? db.orders.find((o) => o.id === d.orderId) : null;
  return { id: d.id, campaignName: d.campaignName || (c ? c.name : ''), entryNumber: d.entryNumber || '',
    ticketNumber: d.ticketNumber || '', orderNumber: d.orderNumber || '',
    createdAt: d.createdAt, result: d.result,
    prizeName: d.result === 'win' ? (d.prizeName || '') : '',
    prizeType: d.result === 'win' ? (d.prizeType || '') : '',
    prizeBarcode: d.result === 'win' ? (d.prizeBarcode || '') : '',
    redeemedAt: d.redeemedAt || null, redeemedBy: d.redeemedBy || '',
    couponExpiresAt: d.couponExpiresAt || '', couponUsed,
    exchangeable: d.result === 'win' && d.prizeType === 'item' && !d.redeemedAt
      && (!order || (order.status !== 'キャンセル' && !!order.paid)) };
}
/* サイト内表示の抽選だけ（QRのみの隠し抽選は出さない）。
   応募受付中と、発表日から30日以内の結果確認を出す */
route('GET', '/api/lottery/campaigns', async (req, res) => {
  ensureLotteryCampaigns();
  const today = lotteryTodayJst();
  send(res, 200, { ok: true, campaigns: db.lotteryCampaigns
    .filter((c) => {
      if (c.visibility !== 'public' || c.active === false) return false;
      const state = lotteryCampaignState(c);
      if (state === '開催中') return true;
      if (state === '発表中' && c.announceDate) {
        const limit = lotteryDateJst(new Date(Date.parse(c.announceDate + 'T00:00:00+09:00') + 30 * 86400000).toISOString());
        return today <= limit;
      }
      return false;
    })
    .map(lotteryCampaignPublicView) });
});
/* QRから直接入る抽選画面用（QRのみ・サイト内表示どちらもコードで開ける） */
route('GET', '/api/lottery/campaigns/:code', async (req, res, p) => {
  ensureLotteryCampaigns();
  const c = db.lotteryCampaigns.find((x) => x.code === String(p.code || '').toUpperCase());
  if (!c) return send(res, 404, { ok: false, error: 'このキャンペーンは見つかりませんでした' });
  send(res, 200, { ok: true, campaign: lotteryCampaignPublicView(c) });
});
/* 応募・抽選実行。応募方法ごとに1回だけ：
   receipt＝同じレシート1回（応募期間内の購入だけ）／none＝会員または端末で1回／
   random＝発行済みランダム番号1つにつき1回。
   当落は応募時点で決めるが、発表日抽選は発表日まで伏せる */
route('POST', '/api/lottery/draw', async (req, res) => {
  ensureLotteryCampaigns();
  const b = await readBody(req);
  const c = db.lotteryCampaigns.find((x) => x.code === String(b.code || '').trim().toUpperCase());
  if (!c) return send(res, 404, { ok: false, error: 'このキャンペーンは見つかりませんでした' });
  const state = lotteryCampaignState(c);
  if (state !== '開催中') {
    const hint = state === '定員終了' ? '先着の定員に達したため、このキャンペーンは終了しました'
      : state === '発表待ち' && c.announceDate
      ? '応募は終了しています。結果は' + c.announceDate + 'に発表します'
      : state === '発表中' ? '応募は終了しています。応募受付番号で結果を確認してください'
      : 'このキャンペーンは現在' + state + 'です';
    return send(res, 400, { ok: false, error: hint });
  }
  const method = lotteryEntryMethod(c);
  const memberSession = getSession(req, 'member');
  const member = memberSession ? db.members.find((x) => x.id === memberSession.ownerId) : null;
  let order = null, orderNumber = '', total = 0, ticket = null, entryKeyHash = '';
  if (method === 'receipt') {
    const receiptRaw = String(b.receiptNumber || '').trim().toUpperCase().replace(/[\s　]/g, '');
    const m = /^(POS|EC)-?(\d{1,9})$/.exec(receiptRaw);
    if (!m) return send(res, 400, { ok: false, error: 'レシート番号を入力してください（例：POS-000001）' });
    orderNumber = m[1] + '-' + m[2].padStart(6, '0');
    order = db.orders.find((o) => o.number === orderNumber);
    if (!order) return send(res, 404, { ok: false, error: 'レシート番号「' + orderNumber + '」の購入が見つかりませんでした。番号をご確認ください' });
    if (order.status === 'キャンセル' || !order.paid) {
      return send(res, 400, { ok: false, error: 'このレシートは支払い済みの購入ではないため、参加できません' });
    }
    total = yen(order.total);
    if (c.minPurchase > 0 && total < c.minPurchase) {
      return send(res, 400, { ok: false, error: 'このキャンペーンは' + yen(c.minPurchase).toLocaleString('ja-JP') + '円以上の購入が対象です（このレシートは' + total.toLocaleString('ja-JP') + '円です）' });
    }
    /* レシートは応募期間内の購入だけ有効 */
    const boughtDate = lotteryDateJst(order.paidAt || order.createdAt);
    if ((c.startsAt && boughtDate < c.startsAt) || (c.expiresAt && boughtDate > c.expiresAt)) {
      return send(res, 400, { ok: false, error: 'このレシートは応募期間（'
        + (c.startsAt || '開始日なし') + '〜' + (c.expiresAt || '期限なし')
        + '）の購入ではないため、参加できません（購入日：' + boughtDate + '）' });
    }
    if (db.lotteryDraws.some((d) => d.campaignId === c.id && d.orderId === order.id)) {
      return send(res, 400, { ok: false, error: 'このレシート番号では既に応募済みです（1レシート1回まで）' });
    }
  } else if (method === 'random') {
    const num = normalizeLotteryTicketNumber(b.ticketNumber || b.receiptNumber || '');
    if (!num) return send(res, 400, { ok: false, error: '抽選番号を入力してください（例：LT-ABCD-2345）' });
    ticket = db.lotteryTickets.find((t) => t.campaignId === c.id && t.number === num);
    if (!ticket) return send(res, 404, { ok: false, error: '抽選番号「' + num + '」は見つかりませんでした。番号をご確認ください' });
    if (ticket.usedAt) return send(res, 400, { ok: false, error: 'この抽選番号は既に応募済みです（1番号1回まで）' });
  } else {
    /* レシートなし：ログイン会員は会員で1回、ゲストは端末の応募キーで1回 */
    const entryKey = String(b.entryKey || '').trim().slice(0, 128);
    if (!member && entryKey.length < 16) {
      return send(res, 400, { ok: false, error: '応募の準備ができていません。画面を読み直してからもう一度お試しください' });
    }
    entryKeyHash = entryKey ? sha256(entryKey) : '';
    const dup = db.lotteryDraws.some((d) => d.campaignId === c.id
      && ((member && d.memberId === member.id)
        || (entryKeyHash && d.entryKeyHash === entryKeyHash)));
    if (dup) return send(res, 400, { ok: false, error: 'このキャンペーンには既に応募済みです（1人1回まで）' });
  }
  const entryNumber = newLotteryEntryNumber();
  /* §181 当選番号の指定があれば指定番号だけ当選（確率・当選上限は使わない）。
     何も指定しなければ従来どおりランダム */
  const manual = manualWinNumbersOf(c);
  const designated = manual.length > 0
    && [orderNumber, ticket ? ticket.number : '', entryNumber].some((num) => num && manual.includes(num));
  const winners = lotteryWinCount(c);
  /* §205 種類ごとの判定：先着は定員まで全員当選、全員プレゼントは条件を満たせば全員。
     抽選は従来どおり（当選番号指定があれば指定だけ、無ければ確率＋当選上限） */
  const campaignType = lotteryCampaignType(c);
  const win = campaignType === 'everyone' ? true
    : campaignType === 'first' ? winners < (Number(c.capacity) || 0)
    : manual.length > 0 ? designated
    : ((c.maxWinners <= 0 || winners < c.maxWinners)
      && crypto.randomInt(100000) / 1000 < c.winPercent);
  const draw = { id: uid(), campaignId: c.id, campaignCode: c.code, campaignName: c.name,
    entryMethod: method, entryNumber,
    orderId: order ? order.id : null, orderNumber, orderTotal: total,
    ticketNumber: ticket ? ticket.number : '',
    memberId: member ? member.id : (order ? (order.memberId || null) : null),
    entryKeyHash,
    result: win ? 'win' : 'lose',
    prizeName: '', prizeType: '', prizeBarcode: '', couponId: '',
    redeemedAt: null, revealedAt: null, createdAt: new Date().toISOString() };
  db.lotteryDraws.push(draw);
  if (ticket) { ticket.usedAt = draw.createdAt; ticket.drawId = draw.id; }
  const out = lotteryDrawPublicResult(c, draw);
  saveDB();
  send(res, 200, out);
});
/* 結果確認：応募受付番号／レシート番号／抽選番号のどれかで確認できる。
   発表日前は当落を返さない */
route('POST', '/api/lottery/result', async (req, res) => {
  ensureLotteryCampaigns();
  const b = await readBody(req);
  const c = db.lotteryCampaigns.find((x) => x.code === String(b.code || '').trim().toUpperCase());
  if (!c) return send(res, 404, { ok: false, error: 'このキャンペーンは見つかりませんでした' });
  const raw = String(b.entryNumber || b.receiptNumber || b.ticketNumber || '').trim().toUpperCase().replace(/[\s　]/g, '');
  if (!raw) return send(res, 400, { ok: false, error: '応募受付番号（EN-…）かレシート番号・抽選番号を入力してください' });
  const entryNum = normalizeLotteryEntryNumber(raw);
  const ticketNum = normalizeLotteryTicketNumber(raw);
  const m = /^(POS|EC)-?(\d{1,9})$/.exec(raw);
  const orderNumber = m ? m[1] + '-' + m[2].padStart(6, '0') : '';
  const draw = db.lotteryDraws.find((d) => d.campaignId === c.id
    && ((entryNum && d.entryNumber === entryNum)
      || (ticketNum && d.ticketNumber === ticketNum)
      || (orderNumber && d.orderNumber === orderNumber)));
  if (!draw) return send(res, 404, { ok: false, error: 'その番号の応募が見つかりませんでした。番号をご確認ください' });
  const out = lotteryDrawPublicResult(c, draw);
  saveDB();
  send(res, 200, out);
});
route('GET', '/api/admin/lottery-campaigns', async (req, res) => {
  if (!needAdmin(req, res)) return;
  ensureLotteryCampaigns();
  send(res, 200, { ok: true, campaigns: db.lotteryCampaigns.map(lotteryCampaignAdminView) });
});
route('POST', '/api/admin/lottery-campaigns', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  const parsed = parseLotteryCampaignBody(b, null);
  if (parsed.error) return send(res, 400, { ok: false, error: parsed.error });
  const now = new Date().toISOString();
  const c = { id: uid(), code: newLotteryCode(), ...parsed.fields, createdAt: now, updatedAt: now };
  ensureLotteryCampaigns();
  db.lotteryCampaigns.push(c);
  saveDB();
  send(res, 200, { ok: true, campaign: lotteryCampaignAdminView(c) });
});
route('PUT', '/api/admin/lottery-campaigns/:id', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  ensureLotteryCampaigns();
  const c = db.lotteryCampaigns.find((x) => x.id === p.id);
  if (!c) return send(res, 404, { ok: false, error: 'キャンペーンが見つかりません' });
  const b = await readBody(req);
  const parsed = parseLotteryCampaignBody(b, c);
  if (parsed.error) return send(res, 400, { ok: false, error: parsed.error });
  /* 応募が始まった後は応募方法・発表方法を変えない（既存応募と食い違うため） */
  const hasDraws = db.lotteryDraws.some((d) => d.campaignId === c.id);
  if (hasDraws && parsed.fields.entryMethod !== lotteryEntryMethod(c)) {
    return send(res, 400, { ok: false, error: '応募が始まっているため、応募方法は変更できません' });
  }
  if (hasDraws && parsed.fields.resultMode !== lotteryResultMode(c)) {
    return send(res, 400, { ok: false, error: '応募が始まっているため、結果発表の方法は変更できません' });
  }
  if (hasDraws && parsed.fields.campaignType !== lotteryCampaignType(c)) {
    return send(res, 400, { ok: false, error: '応募が始まっているため、キャンペーンの種類は変更できません' });
  }
  Object.assign(c, parsed.fields, { updatedAt: new Date().toISOString() });
  applyManualWinNumbers(c); /* §181 応募後に指定した当選番号も反映する */
  saveDB();
  send(res, 200, { ok: true, campaign: lotteryCampaignAdminView(c) });
});
/* §181 応募の中から当選を選ぶ／はずれに戻す（管理画面の応募履歴から）。
   選んだ番号は指定当選番号にも入れる。交換済み・クーポン使用済みは変えられない */
route('POST', '/api/admin/lottery-campaigns/:id/draws/:drawId/result', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  ensureLotteryCampaigns();
  const c = db.lotteryCampaigns.find((x) => x.id === p.id);
  if (!c) return send(res, 404, { ok: false, error: 'キャンペーンが見つかりません' });
  const draw = db.lotteryDraws.find((d) => d.id === p.drawId && d.campaignId === c.id);
  if (!draw) return send(res, 404, { ok: false, error: '応募が見つかりません' });
  const b = await readBody(req);
  const result = b.result === 'win' ? 'win' : (b.result === 'lose' ? 'lose' : '');
  if (!result) return send(res, 400, { ok: false, error: '当選かはずれかを選んでください' });
  if (draw.redeemedAt) return send(res, 400, { ok: false, error: '既に景品を交換済みのため、結果は変えられません' });
  if (draw.couponId && Array.isArray(db.couponUsages)
    && db.couponUsages.some((u) => u.couponId === draw.couponId && u.status === 'used')) {
    return send(res, 400, { ok: false, error: '当選クーポンを使用済みのため、結果は変えられません' });
  }
  const identifier = lotteryDrawIdentifiers(draw)[0] || '';
  if (!Array.isArray(c.manualWinNumbers)) c.manualWinNumbers = [];
  if (result === 'win') {
    draw.result = 'win';
    if (lotteryCampaignType(c) === 'lottery' && identifier && !c.manualWinNumbers.includes(identifier)) c.manualWinNumbers.push(identifier);
    if (lotteryResultOpen(c)) issueLotteryPrize(c, draw);
  } else {
    draw.result = 'lose';
    clearLotteryPrize(draw);
    c.manualWinNumbers = c.manualWinNumbers.filter((num) => !lotteryDrawIdentifiers(draw).includes(num));
  }
  c.updatedAt = new Date().toISOString();
  const actor = adminActorOf(req);
  req.adminLogNote = '店頭抽選「' + c.name + '」応募 ' + (identifier || draw.entryNumber || '')
    + ' を' + (result === 'win' ? '当選に' : 'はずれに') + '変更' + (actor ? '（' + actor.name + '）' : '');
  saveDB();
  send(res, 200, { ok: true, campaign: lotteryCampaignAdminView(c) });
});
route('DELETE', '/api/admin/lottery-campaigns/:id', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  ensureLotteryCampaigns();
  const idx = db.lotteryCampaigns.findIndex((x) => x.id === p.id);
  if (idx < 0) return send(res, 404, { ok: false, error: 'キャンペーンが見つかりません' });
  const [removed] = db.lotteryCampaigns.splice(idx, 1);
  db.lotteryDraws = db.lotteryDraws.filter((d) => d.campaignId !== removed.id);
  db.lotteryTickets = db.lotteryTickets.filter((t) => t.campaignId !== removed.id);
  saveDB();
  send(res, 200, { ok: true });
});
/* ランダム発行番号をまとめて発行する（店で配る抽選券）。番号は管理画面だけに出る */
route('POST', '/api/admin/lottery-campaigns/:id/tickets', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  ensureLotteryCampaigns();
  const c = db.lotteryCampaigns.find((x) => x.id === p.id);
  if (!c) return send(res, 404, { ok: false, error: 'キャンペーンが見つかりません' });
  if (lotteryEntryMethod(c) !== 'random') {
    return send(res, 400, { ok: false, error: 'このキャンペーンはランダム発行番号の応募方法ではありません' });
  }
  const b = await readBody(req);
  const count = Number(b.count);
  if (!Number.isInteger(count) || count < 1 || count > 500) {
    return send(res, 400, { ok: false, error: '発行する数は1〜500の整数で入力してください' });
  }
  const existing = db.lotteryTickets.filter((t) => t.campaignId === c.id).length;
  if (existing + count > 10000) {
    return send(res, 400, { ok: false, error: '発行できる番号は1つの抽選で合計10,000件までです（現在' + existing + '件）' });
  }
  const now = new Date().toISOString();
  const issued = [];
  for (let i = 0; i < count; i++) {
    const t = { id: uid(), campaignId: c.id, number: newLotteryTicketNumber(),
      usedAt: null, drawId: '', createdAt: now };
    db.lotteryTickets.push(t);
    issued.push(t);
  }
  saveDB();
  send(res, 200, { ok: true, tickets: issued, campaign: lotteryCampaignAdminView(c) });
});
/* §181 レシートのバーコードを読み取ったら表示する内容（レシート＋抽選の当選状況）。
   ここでは交換しない。景品を渡したら画面の「交換した」ボタンで確定する */
route('GET', '/api/admin/lottery/receipt', async (req, res) => {
  if (!needAdmin(req, res)) return;
  ensureLotteryCampaigns();
  const number = normalizeReceiptNumber(new URL(req.url, 'http://localhost').searchParams.get('number'));
  if (!number) return send(res, 400, { ok: false, error: 'レシート番号を読み取るか入力してください（例：POS-000001）' });
  const order = db.orders.find((o) => o.number === number);
  if (!order) return send(res, 404, { ok: false, error: 'レシート番号「' + number + '」の購入が見つかりませんでした' });
  send(res, 200, { ok: true, ...receiptLotteryView(order) });
});
/* §184 当選バーコード（W…）の後にレシートを読み取って、同じ応募か確認する。
   確認だけでは交換にならない。レシート確認は任意で、読み取らなくても
   従来どおり「交換した」ボタンで交換できる */
route('POST', '/api/admin/lottery/receipt-check', async (req, res) => {
  if (!needAdmin(req, res)) return;
  ensureLotteryCampaigns();
  const b = await readBody(req);
  const code = String(b.prizeBarcode || '').trim().toUpperCase().replace(/[\s-]/g, '');
  const draw = db.lotteryDraws.find((d) => d.prizeBarcode === code && d.result === 'win');
  if (!draw) return send(res, 404, { ok: false, error: 'この当選バーコードは見つかりませんでした' });
  const scannedReceiptNumber = normalizeReceiptNumber(b.receiptNumber);
  if (!scannedReceiptNumber) {
    return send(res, 400, { ok: false, error: 'レシート番号を読み取るか入力してください（例：POS-000001）' });
  }
  const expectedReceiptNumber = normalizeReceiptNumber(draw.orderNumber);
  const scannedOrder = db.orders.find((o) => o.number === scannedReceiptNumber) || null;
  const applicable = !!expectedReceiptNumber;
  const matched = applicable && expectedReceiptNumber === scannedReceiptNumber
    && (!draw.orderId || !scannedOrder || scannedOrder.id === draw.orderId);
  send(res, 200, { ok: true, draw: lotteryDrawScanView(draw),
    receiptCheck: { applicable, matched, expectedReceiptNumber,
      scannedReceiptNumber, receiptFound: !!scannedOrder } });
});
/* §181 景品交換の共通判定：当選・景品交換型・未交換・元の購入が取消／未払いでないこと。
   交換済みなら二重交換として拒否する */
function lotteryExchangeError(draw) {
  if (!draw || draw.result !== 'win') return 'この当選は見つかりませんでした';
  const c = db.lotteryCampaigns.find((x) => x.id === draw.campaignId);
  if (c && !lotteryResultOpen(c)) return '結果発表日（' + (c.announceDate || '') + '）前なので、まだ交換できません';
  if (draw.prizeType !== 'item') return 'これはクーポンです。レジでクーポンとして読み取ってください';
  if (draw.redeemedAt) return 'この景品は既に交換済みです（' + formatJstDateTime(draw.redeemedAt) + (draw.redeemedBy ? '・' + draw.redeemedBy : '') + '）';
  if (draw.orderId) {
    const order = db.orders.find((o) => o.id === draw.orderId);
    if (order && (order.status === 'キャンセル' || !order.paid)) {
      return '元の購入（' + (order.number || '') + '）が取消済み／未払いのため、景品は交換できません';
    }
  }
  return '';
}
function markLotteryRedeemed(req, draw) {
  const actor = adminActorOf(req);
  draw.redeemedAt = new Date().toISOString();
  draw.redeemedBy = actor ? actor.name : '';
  req.adminLogNote = '景品交換 ' + (draw.campaignName || '') + ' ' + (draw.prizeName || '')
    + (draw.orderNumber ? '（レシート ' + draw.orderNumber + '）' : '');
  saveDB();
}
/* §181 レシート表示から「交換した」ボタンで交換済みにする。
   レシート番号と応募が一致しないものは受け付けない */
route('POST', '/api/admin/lottery/receipt-redeem', async (req, res) => {
  if (!needAdmin(req, res)) return;
  ensureLotteryCampaigns();
  const b = await readBody(req);
  const number = normalizeReceiptNumber(b.receiptNumber);
  const order = number ? db.orders.find((o) => o.number === number) : null;
  if (!order) return send(res, 404, { ok: false, error: 'レシート番号「' + (number || String(b.receiptNumber || '')) + '」の購入が見つかりませんでした' });
  const draw = db.lotteryDraws.find((d) => d.id === String(b.drawId || '') && d.orderId === order.id);
  if (!draw) return send(res, 404, { ok: false, error: 'このレシートの当選が見つかりませんでした。もう一度レシートを読み取ってください' });
  const err = lotteryExchangeError(draw);
  if (err) return send(res, 400, { ok: false, error: err, ...receiptLotteryView(order) });
  markLotteryRedeemed(req, draw);
  send(res, 200, { ok: true, draw, ...receiptLotteryView(order) });
});
/* 景品交換：当選バーコード（W…）を読み取って交換済みにする */
route('POST', '/api/admin/lottery/redeem', async (req, res) => {
  if (!needAdmin(req, res)) return;
  ensureLotteryCampaigns();
  const b = await readBody(req);
  const code = String(b.barcode || '').trim().toUpperCase().replace(/[\s-]/g, '');
  const draw = db.lotteryDraws.find((d) => d.prizeBarcode === code && d.result === 'win');
  if (!draw) return send(res, 404, { ok: false, error: 'この当選バーコードは見つかりませんでした' });
  const err = lotteryExchangeError(draw);
  if (err) return send(res, 400, { ok: false, error: err });
  markLotteryRedeemed(req, draw);
  send(res, 200, { ok: true, draw });
});

route('POST', '/api/coupons/preview', async (req, res) => {
  const b = await readBody(req);
  const s = getSession(req, 'member');
  const m = s ? db.members.find((x) => x.id === s.ownerId) : null;
  const couponActor = m ? m.id : 'guest:' + clientIpOf(req);
  if (authRateLimited(req, res, 'coupon-preview', couponActor)) return;
  const cpn = findCouponByBarcode(b.couponBarcode || '');
  if (!cpn) { authFailRecord(req, 'coupon-preview', couponActor); return send(res, 400, { ok: false, error: 'このクーポンバーコードは見つかりませんでした。番号をご確認ください' }); }
  authFailClear(req, 'coupon-preview', couponActor);
  const rawItems = Array.isArray(b.items) ? b.items.slice(0, 200) : [];
  const items = [];
  for (const it of rawItems) {
    const pr = db.products.find((x) => x.id === (it && it.productId));
    if (!pr) continue;
    const v = findVariant(pr, (it && it.variantId) || '');
    items.push({ productId: pr.id, qty: Math.max(1, parseInt(it.qty, 10) || 1),
      unitPrice: pr.pointsOnly ? 0 : variantEffectivePrice(v),
      taxMode: pr.pointsOnly ? 'incl' : effectiveTaxMode(pr, taxModeOf(db.settings.taxMode)),
      pointsOnly: !!pr.pointsOnly });
  }
  const ev = evaluateCoupon(cpn, { member: m, channel: 'online', items });
  if (ev.error) return send(res, 400, { ok: false, error: ev.error });
  send(res, 200, { ok: true, coupon: { barcode: cpn.barcode, name: cpn.name,
    discountLabel: couponDiscountLabel(cpn), discount: ev.discount, eligibleBase: ev.eligibleBase } });
});
route('POST', '/api/orders', async (req, res) => {
  const b = await readBody(req);
  // 抽選当選分の購入期限切れは、繰り上げ処理で専用商品が消える前に理由を返す
  // （カートに入れたまま期限を過ぎた場合。注文済みなら対象外）
  for (const it of b.items || []) {
    const p = db.products.find((x) => x.id === it.productId);
    if (p && p.lotteryFor) {
      const l = ensureLotteries().find((x) => x.id === p.lotteryFor);
      const e = l ? (l.entries || []).find((x) => x.id === p.lotteryEntryId) : null;
      if (e && e.status === 'winner' && e.deadlineAt && Date.now() >= new Date(e.deadlineAt).getTime() && !lotteryEntryOrder(e)) {
        processLotteries(); // 補欠繰り上げを確定させる
        return send(res, 400, { ok: false, error: '抽選当選分の購入期限を過ぎています。当選は無効になりました' });
      }
    }
  }
  processLotteries();
  // ログイン中なら会員に紐付け、フォーム未入力の項目は会員情報で補う（ゲスト注文も可）
  const s = getSession(req, 'member');
  const m = s ? db.members.find((x) => x.id === s.ownerId) : null;
  const form = b.customer || {};
  const cust = {
    name: String(form.name || (m && m.name) || '').trim(),
    email: String(form.email || (m && m.email) || '').trim(),
    phone: String(form.phone || (m && m.phone) || '').trim(),
    postal: String(form.postal || (m && m.postal) || '').trim(),
    prefecture: String(form.prefecture || (m && m.prefecture) || '').trim(),
    address: String(form.address || (m && m.address) || '').trim(),
    note: String(form.note || '').trim(),
  };
  if (!cust.name || !cust.phone || !cust.address) return send(res, 400, { ok: false, error: 'お名前・電話番号・住所は必須です' });
  if (!PREFECTURES.includes(cust.prefecture)) return send(res, 400, { ok: false, error: '都道府県を選択してください' });
  // 配送方法：有効な方法から選ばれていること
  const method = deliveryMethodById(b.deliveryMethodId);
  if (!method || !method.active) return send(res, 400, { ok: false, error: '配送方法を選択してください' });
  // 配送希望時間帯（任意・日付指定なし）。受付OFF・対象外の方法（店頭受取・小型等）は無視する
  const slotParsed = parseDeliveryTimeSlot(b.deliveryTimeSlot, method);
  if (slotParsed.error) return send(res, 400, { ok: false, error: slotParsed.error });
  const deliveryTimeSlot = slotParsed.slot;
  const rawErr = validateOrderItems(b.items || []);
  if (rawErr) return send(res, 400, { ok: false, error: rawErr });
  // 同じ商品・同じ状態が複数行に分かれている場合は合算してから在庫を判定する。
  // 状態が違えば別明細のまま（価格・在庫が状態ごとに違うため）。
  // 個数制限・ランク制限は商品全体の合計で判定する（行を分けて上限をすり抜けられないようにする）
  const mergedMap = new Map();
  for (const it of b.items || []) {
    const p0 = db.products.find((x) => x.id === it.productId);
    const v0 = p0 ? findVariant(p0, it.variantId || '') : null;
    const variantId = v0 ? v0.id : (it.variantId || '');
    const key = it.productId + '\u0000' + variantId;
    const cur = mergedMap.get(key) || { productId: it.productId, variantId, qty: 0 };
    cur.qty += parseInt(it.qty, 10) || 0;
    mergedMap.set(key, cur);
  }
  const mergedItems = [...mergedMap.values()];
  const err = validateOrderItems(mergedItems);
  if (err) return send(res, 400, { ok: false, error: err });
  // オークション落札者専用の非公開商品は、落札した会員本人（ログイン中）だけが注文できる
  for (const it of mergedItems) {
    const p = db.products.find((x) => x.id === it.productId);
    if (p && p.prizeFor && (!m || m.id !== p.prizeWinnerId)) {
      return send(res, 400, { ok: false, error: 'この商品はオークション落札者専用のため購入できません' });
    }
    // オークション落札分の購入期限切れはサーバーでも止める（§167。抽選当選分は下で別判定）
    if (p && p.prizeFor && !String(p.prizeFor).startsWith('lottery:')) {
      const auc = db.auctions.find((x) => x.id === p.prizeFor);
      if (auc && auctionPrizeExpired(auc)) {
        return send(res, 400, { ok: false, error: 'オークション落札分の購入期限を過ぎています。落札は無効になりました' });
      }
    }
    // 落札分は1点だけの専用在庫。未払いの間も在庫を減らさない方式のため、
    // 同じ落札分の注文が既にあれば二重注文として止める（キャンセル済みは除く）
    if (p && p.prizeFor && db.orders.some((o) => o.status !== 'キャンセル'
      && (o.items || []).some((x) => x.productId === p.id))) {
      return send(res, 400, { ok: false, error: 'この落札分の購入手続きは受付済みです。マイページの注文からお支払いください' });
    }
    // 抽選当選分（lotteryFor 付き。オークション落札分は従来どおり）：
    // 当選状態・購入期限内であること、同梱不可の抽選では他商品と混ぜないこと
    if (p && p.lotteryFor) {
      const l = ensureLotteries().find((x) => x.id === p.lotteryFor);
      const e = l ? (l.entries || []).find((x) => x.id === p.lotteryEntryId) : null;
      if (!l || !e || e.status !== 'winner' || e.prizeProductId !== p.id) {
        return send(res, 400, { ok: false, error: 'この抽選当選分は購入できません（当選が無効になっています）' });
      }
      if (e.deadlineAt && Date.now() >= new Date(e.deadlineAt).getTime()) {
        return send(res, 400, { ok: false, error: '抽選当選分の購入期限を過ぎています。当選は無効になりました' });
      }
      if (!lotteryCombineAllowed(l) && new Set(mergedItems.map((x) => x.productId)).size > 1) {
        return send(res, 400, { ok: false, error: 'この抽選の当選分は他の商品と同梱購入できません。当選分だけでご注文ください' });
      }
    }
  }
  // 抽選販売中の商品は通常購入できない（当選者専用商品は prizeFor 付きで対象外）
  for (const it of mergedItems) {
    const p = db.products.find((x) => x.id === it.productId);
    if (p && !p.prizeFor && activeLotteryForProduct(p.id)) {
      return send(res, 400, { ok: false, error: `「${p.name}」は抽選販売のため通常購入はできません。抽選ページからご応募ください` });
    }
  }
  // 個数制限・ランク制限（サーバー側で必ず判定。落札分は対象外）
  const limitErr = purchaseLimitError(aggregateOrderEntries(mergedItems), m);
  if (limitErr) return send(res, 400, { ok: false, error: limitErr });
  // 小型配送不可の商品・個数しきい値に達した商品・合計点数しきい値に達した注文では、
  // 小型扱いの配送方法は選べない（判定は合算済み明細で行う）
  // 商品ごとの発送可能配送方法の制限（サーバー側で必ず判定）。
  // カート内全商品に共通して許可された配送方法が1つも無い場合は、その旨を返す
  {
    const entries = aggregateOrderEntries(mergedItems);
    const anyAllowed = activeDeliveryMethods().some((d) => !deliveryMethodRestrictionError(entries, d));
    if (!anyAllowed) {
      return send(res, 400, { ok: false, error: 'カート内の商品をまとめて発送できる配送方法がありません。商品を分けてご注文ください' });
    }
    const restrictErr = deliveryMethodRestrictionError(entries, method);
    if (restrictErr) return send(res, 400, { ok: false, error: restrictErr });
  }
  if (method.small) {
    const smallErr = smallDeliveryError(aggregateOrderEntries(mergedItems), method);
    if (smallErr) return send(res, 400, { ok: false, error: smallErr });
  }
  const siteTaxMode = taxModeOf(db.settings.taxMode);
  const items = mergedItems.map((it) => {
    const p = db.products.find((x) => x.id === it.productId);
    const v = findVariant(p, it.variantId || '');
    // 明細ごとに注文時点の有効区分（商品設定優先・無ければ全体設定）と
    // 梱包料金の設定をスナップショットする。単価は状態ごとの価格、明細名には状態名を併記する
    // ポイント限定商品はお金の単価0円・必要ポイント数をスナップショットする（税区分は税込み扱いで課税しない）
    return { productId: p.id, variantId: v ? v.id : '', variantName: v ? (v.name || '') : '',
      name: orderItemName(p, v), qty: parseInt(it.qty, 10),
      unitPrice: p.pointsOnly ? 0 : variantEffectivePrice(v), image: imageUrlOrEmpty(p.image),
      taxMode: p.pointsOnly ? 'incl' : effectiveTaxMode(p, siteTaxMode),
      pointsOnly: !!p.pointsOnly,
      requiredPoints: p.pointsOnly ? (Number.isInteger(p.requiredPoints) && p.requiredPoints > 0 ? p.requiredPoints : 0) : 0,
      packingFeeMode: productPackingModeOf(p.packingFeeMode), packingFee: packingFeeOf(p.packingFee, 0),
      packSnapshot: packSnapshotOf(p), // 福袋・オリパの中身明細用（注文時点）
      parcelSize: productParcelSize(p) };
  });
  const subtotal = items.reduce((sum, it) => sum + it.unitPrice * it.qty, 0);
  // 荷物サイズ＝60サイズ以上の商品を体積単位で合算して決める
  // （60=1単位、80=2、100=4…。小型は60以上と一緒なら5個で1単位、小型のみなら3個で1単位。無効時は最大サイズのみ）。
  // サイズ別表のある方法は実効サイズ×エリアの料金
  const sizeUp = cartSizeUp(aggregateOrderEntries(mergedItems));
  const parcelSize = sizeUp.baseSize;
  const shippingSize = methodSizeTable(method) ? sizeUp.effectiveSize : '';
  const shippingFee = shippingForOrder(method, subtotal, cust.prefecture, sizeUp.effectiveSize);
  // 梱包料金：配送方法分（1注文1回）＋商品ごとの指定分（1点ごと）。
  // 送料無料の条件を満たしても梱包料金は請求する。内訳もスナップショット保存する
  const { packingFee, breakdown: packingBreakdown } = packingForOrder(method,
    aggregateOrderEntries(mergedItems));
  /* クーポン（§163）：バーコード番号で指定。割引は対象商品小計に対して先に引き、
     ポイント利用の上限％はクーポン後の小計を基準にする。使えない理由はそのまま返す */
  let couponEval = null;
  const couponBarcodeIn = String(b.couponBarcode || '').trim();
  if (couponBarcodeIn) {
    const cpn = findCouponByBarcode(couponBarcodeIn);
    if (!cpn) return send(res, 400, { ok: false, error: 'このクーポンバーコードは見つかりませんでした。番号をご確認ください' });
    couponEval = evaluateCoupon(cpn, { member: m, channel: 'online', items });
    if (couponEval.error) return send(res, 400, { ok: false, error: couponEval.error });
  }
  const couponDiscount = couponEval ? couponEval.discount : 0;
  /* ポイント利用（会員のみ・1ポイント=1円）：商品小計に対する上限%まで。
     送料・梱包料金には使えない。値引きは税別／税込明細へ金額比で按分し、
     税別分だけ課税対象額を減らして消費税を計算し直す。
     利用分は注文確定時に台帳から差し引いて確保する（二重使用防止） */
  const pointSettings = pointSettingsView(m);
  /* ポイント限定商品：必要ポイント合計。会員ログイン必須で、残高から差し引く。
     通常商品のポイント利用（値引き）と混ざる注文では、合計が残高を超えないこと。
     付与はお金で払った通常商品分だけ（pointsEarnBase は単価0円のため自動で除かれる） */
  const pointsOnlyPoints = items.reduce((sum, it) => sum + (it.pointsOnly ? it.requiredPoints * it.qty : 0), 0);
  if (items.some((it) => it.pointsOnly)) {
    if (!m || m.withdrawn) return send(res, 400, { ok: false, error: 'ポイント限定商品は会員ログインが必要です。ログインしてからご注文ください' });
    if (!pointSettings.enabled) return send(res, 400, { ok: false, error: 'ポイントは現在停止中のため、ポイント限定商品は交換できません' });
    if (pointsOnlyPoints < 1) return send(res, 400, { ok: false, error: 'ポイント限定商品の必要ポイント数が設定されていません' });
    const bal0 = pointBalanceOf(m.id);
    if (pointsOnlyPoints > bal0) {
      return send(res, 400, { ok: false, error: `ポイントが不足しています（必要 ${pointsOnlyPoints.toLocaleString('ja-JP')} ポイント・残高 ${bal0.toLocaleString('ja-JP')} ポイント）` });
    }
  }
  let pointsUsed = 0;
  if (b.pointsUsed !== undefined && b.pointsUsed !== null && b.pointsUsed !== '') {
    const v = Number(b.pointsUsed);
    if (!Number.isInteger(v) || v < 0) return send(res, 400, { ok: false, error: '使用ポイントは0以上の整数で入力してください' });
    pointsUsed = v;
  }
  if (pointsUsed > 0) {
    if (!m || m.withdrawn) return send(res, 400, { ok: false, error: 'ポイントを使うにはログインが必要です' });
    if (!pointSettings.enabled || !pointSettings.onlineRedeemEnabled) {
      return send(res, 400, { ok: false, error: 'オンライン注文でのポイント利用は現在停止中です' });
    }
    if (pointsUsed < pointSettings.redeemMin) {
      return send(res, 400, { ok: false, error: `ポイントは${pointSettings.redeemMin.toLocaleString('ja-JP')}ポイントから使えます` });
    }
    const maxByPercent = Math.floor(Math.max(0, subtotal - couponDiscount) * pointSettings.redeemMaxPercent / 100);
    if (pointsUsed > maxByPercent) {
      return send(res, 400, { ok: false, error: `この注文で使えるポイントはクーポン割引後の商品小計の${pointSettings.redeemMaxPercent}%まで（最大 ${maxByPercent.toLocaleString('ja-JP')} ポイント）です` });
    }
    const balance = pointBalanceOf(m.id) - pointsOnlyPoints;
    if (pointsUsed > balance) {
      return send(res, 400, { ok: false, error: `ポイント残高が不足しています（ポイント限定商品分を引いた残高 ${Math.max(0, balance).toLocaleString('ja-JP')} ポイント）` });
    }
  }
  const exclItemBase = items.reduce((sum, it) => sum + (it.taxMode === 'excl' ? it.unitPrice * it.qty : 0), 0);
  const inclItemBase = subtotal - exclItemBase;
  const couponOnExcl = couponEval ? couponEval.discountOnExcl : 0;
  const afterCouponExcl = Math.max(0, exclItemBase - couponOnExcl);
  const afterCouponIncl = Math.max(0, inclItemBase - (couponDiscount - couponOnExcl));
  const afterCouponTotal = afterCouponExcl + afterCouponIncl;
  const pointsOnExcl = afterCouponTotal > 0 ? Math.round(pointsUsed * afterCouponExcl / afterCouponTotal) : 0;
  const discountedExclBase = Math.max(0, afterCouponExcl - pointsOnExcl);
  const discountedInclBase = Math.max(0, afterCouponIncl - (pointsUsed - pointsOnExcl));
  // 消費税：ポイント利用後の税別明細＋（全体設定が税別なら送料＋梱包料金）を課税対象として10%（切り捨て）を1回だけ加える。
  // 区分サマリー・課税対象額・税額をスナップショットとして保存し、後から設定を変えても過去の注文は変わらない
  const discountedItems = items.map((it) => ({ ...it }));
  const { taxMode, taxableBase, taxAmount } = (() => {
    const fees = Math.max(0, shippingFee) + Math.max(0, packingFee);
    const base = discountedExclBase + (siteTaxMode === 'excl' ? fees : 0);
    const hasExcl = discountedItems.some((it) => it.taxMode === 'excl');
    const hasIncl = discountedItems.some((it) => it.taxMode !== 'excl');
    const taxed = hasExcl || (siteTaxMode === 'excl' && fees > 0);
    const untaxed = hasIncl || (siteTaxMode === 'incl' && fees > 0);
    return {
      taxMode: !taxed ? 'incl' : (!untaxed ? 'excl' : 'mixed'),
      taxableBase: base,
      taxAmount: Math.floor(Math.max(0, base) / 10),
    };
  })();
  /* ポイント付与の対象額：ポイント利用後の商品代金（税込換算）。
     税込明細はそのまま、税別明細は利用後の額＋その分の消費税（切り捨て）。
     送料・梱包料金は対象に含めない */
  const pointsEarnBase = discountedInclBase + discountedExclBase + Math.floor(discountedExclBase / 10);
  const orderTotal = Math.max(0, subtotal - couponDiscount - pointsUsed + shippingFee + packingFee + taxAmount);
  if ((pointsUsed + pointsOnlyPoints + couponDiscount) > 0 && onlinePaymentEnabled() && orderTotal > 0 && orderTotal < 50) {
    return send(res, 400, { ok: false, error: 'カード決済は50円からです。使用ポイントを減らして合計を50円以上にするか、クーポン・ポイントで全額（送料・梱包料金含む）をお支払いください' });
  }
  db.settings.orderSeq += 1;
  const order = {
    id: uid(), number: 'EC-' + String(db.settings.orderSeq).padStart(6, '0'),
    memberId: m ? m.id : null, customer: cust, items,
    deliveryMethodId: method.id,
    deliveryMethodName: shippingSize
      ? (sizeUp.sizedUp ? `${method.name}（合算で${shippingSize}サイズ扱い）` : `${method.name}（${shippingSize}サイズ）`)
      : method.name,
    parcelSize, shippingSize,
    deliveryTimeSlot, // 配送希望時間帯（''=希望なし。確約ではなく希望として記録する）
    parcelTotalQty: sizeUp.totalQty, parcelSizeUnits: sizeUp.units, parcelSmallQty: sizeUp.smallQty, parcelSmallUnits: sizeUp.smallUnits, effectiveParcelSize: sizeUp.effectiveSize,
    subtotal, shippingFee, packingFee, packingBreakdown, taxMode, taxableBase, taxAmount,
    pointsUsed, pointsDiscount: pointsUsed, pointsOnlyPoints, pointsEarnBase,
    coupon: couponEval ? couponSnapshot(couponEval.coupon, couponDiscount) : null, couponDiscount,
    onlinePointsEligible: !!m, pointsEarnSnapshot: pointsEarnSnapshot(m),
    pointsGranted: 0, pointEntryId: null, pointsUsedEntryId: null,
    pointsUsedRestoredAt: null, pointsGrantRevokedAt: null,
    total: orderTotal,
    status: '注文受付',
    payMethod: (orderTotal === 0 && (pointsUsed + pointsOnlyPoints) > 0) ? 'points'
      : (orderTotal === 0 && couponDiscount > 0) ? 'coupon'
      : (onlinePaymentEnabled() ? paymentProvider() : 'order-only'),
    paid: false, paidAt: null, stripeSessionId: null, squarePaymentLinkId: null, squareOrderId: null, squarePaymentId: null, squarePaymentLinkUrl: null, squareRefundId: null, stockDeducted: false,
    cancelReason: '', cancelledAt: null, autoCancelled: false,
    refundRequired: false, refundError: '', refundedAt: null,
    packedAt: null, // 梱包済み日時（管理画面だけの作業メモ。お客様には出さない）
    shipMemo: '', trackingNumber: '', trackingCarrier: '', createdAt: new Date().toISOString(),
  };
  // 在庫は支払いが確定するまで減らさない（未払いの間は確保しない）。
  // 注文のみモードでも同じで、店舗が入金確認して支払い済みにした時点で減る
  db.orders.push(order);
  // 利用ポイントは注文確定時に差し引いて確保する（未払いの間も二重に使えない）
  if ((pointsUsed + pointsOnlyPoints) > 0 && m) {
    const memo = pointsOnlyPoints > 0
      ? `ポイント限定商品と交換${pointsUsed > 0 ? '＋オンライン注文で利用' : ''}（未払い） ${order.number}`
      : `オンライン注文で利用（未払い） ${order.number}`;
    const entry = addPointEntry(m, 'use', -(pointsUsed + pointsOnlyPoints), null, memo, null);
    order.pointsUsedEntryId = entry.id;
  }
  // クーポン使用は注文確定時に確保する（未払いの間も回数を数え、二重使用を防ぐ）
  if (couponEval) recordCouponUsage(couponEval.coupon, order, m, couponDiscount, 'online');
  /* 合計0円（ポイント・クーポンで商品代金・送料・梱包料金・消費税まで全額支払い）の注文は
     Stripeを通さず、その場で支払い済みにして在庫を減らし、ポイントも付与する */
  const zeroTotalPaid = order.total === 0 && (pointsUsed + pointsOnlyPoints + couponDiscount) > 0;
  if (zeroTotalPaid) {
    order.paid = true;
    order.paidAt = new Date().toISOString();
    order.status = '支払い済み';
    deductStock(order);
    grantOnlineOrderPoints(order);
  }
  saveDB();
  emailOrderReceived(order); // メール通知（失敗しても注文は成立する）
  if (zeroTotalPaid) { emailOrderPaid(order); linkOrderPaid(order); cancelUnfulfillableUnpaidOrders(order.id); }
 linkPushOrderStock(order); // 連携在庫の状況を買取サイトへ送る
  // オークション落札分の注文なら、オークション側に注文IDを記録して「手続き完了」にする
  for (const it of items) {
    const p = db.products.find((x) => x.id === it.productId);
    if (p && p.prizeFor) {
      const a = db.auctions.find((x) => x.id === p.prizeFor);
      if (a && !auctionActiveOrder(a)) { a.orderId = order.id; saveDB(); }
    }
  }
  const resp = { ok: true, number: order.number, order: orderPublic(order), stripeEnabled: onlinePaymentEnabled(), paymentEnabled: onlinePaymentEnabled(), paymentProvider: paymentProvider() };
  // 決済有効時は、注文確定と同時に決済ページ（Stripe Checkout／Square決済リンク）を
  // 作成して決済URLを返す（画面側はこのURLへ自動で遷移し、お客様がボタンを押す必要はない）。
  // 作成に失敗しても注文自体は残し、理由（checkoutError）を返して、
  // 完了画面の「支払いに進む」ボタンから後で支払えるようにする
  if (order.total > 0 && onlinePaymentEnabled()) {
    try {
      resp.checkoutUrl = await createOrderCheckoutUrl(reqOrigin(req), order);
    } catch (e) {
      resp.checkoutError = '決済の開始に失敗しました：' + e.message;
    }
  }
  send(res, 200, resp);
});
/* 注文状況の確認（ゲストは注文番号＋電話番号、会員は自分の注文） */
route('POST', '/api/orders/lookup', async (req, res) => {
  const b = await readBody(req);
  if (authRateLimited(req, res, 'order-lookup', String(b.number || ''))) return;
  const o = findCustomerOrder(req, b.number, b.phone);
  if (!o) { authFailRecord(req, 'order-lookup', String(b.number || '')); return send(res, 404, { ok: false, error: '注文が見つかりません。注文番号と電話番号をご確認ください' }); }
  authFailClear(req, 'order-lookup', String(b.number || ''));
  // この注文に紐付いた店舗メッセージも一緒に返す（ゲストは注文番号＋電話番号で読める）。
  // 表示した時点で店舗メッセージは既読にする
  const threads = ensureInquiries().filter((t) => t.orderId === o.id)
    .sort((a, b2) => String(b2.updatedAt).localeCompare(String(a.updatedAt)));
  const messageUnreadCount = threads.filter((t) => t.customerUnread).length;
  for (const t of threads) t.customerUnread = false;
  if (messageUnreadCount) saveDB();
  send(res, 200, {
    ok: true, order: orderPublic(o), stripeEnabled: onlinePaymentEnabled(), paymentEnabled: onlinePaymentEnabled(), paymentProvider: paymentProvider(),
    messages: threads.map(inquiryCustomerView), messageUnreadCount,
  });
});
/* §186 Square 決済リンクを作成し、注文にリンクID・Square注文ID・URLを記録する。
   金額は注文の総合計（税込）をそのまま請求する。支払い後は redirect_url へ戻り、
   検証APIが Square 注文を取得して支払い済みか確認する（Webhookは使わない） */
async function createSquarePaymentLink(origin, name, amount, redirectPath, paymentNote) {
  const data = await squareApi('POST', '/v2/online-checkout/payment-links', {
    idempotency_key: crypto.randomUUID(),
    quick_pay: {
      name: String(name).slice(0, 255),
      price_money: { amount: yen(amount), currency: 'JPY' },
      location_id: squareLocationId(),
    },
    checkout_options: { redirect_url: origin + redirectPath },
    payment_note: String(paymentNote || '').slice(0, 500),
  });
  const link = data && data.payment_link;
  if (!link || !link.url) throw new Error('Square決済リンクを作成できませんでした');
  return link;
}
/* Square 注文を取得し、支払い済みか判定する。支払い前は DRAFT、支払い後は
   OPEN／COMPLETED になり tenders に支払いが入る。金額・通貨も照合する */
async function squareOrderPayment(squareOrderId, expectedAmount) {
  const data = await squareApi('GET', '/v2/orders/' + encodeURIComponent(squareOrderId));
  const order = data && data.order;
  if (!order) return { paid: false, order: null, paymentId: null };
  const tenders = Array.isArray(order.tenders) ? order.tenders : [];
  const tenderTotal = tenders.reduce((sum, t) => sum + yen(t.amount_money && t.amount_money.amount), 0);
  const totalOk = !order.total_money || yen(order.total_money.amount) === yen(expectedAmount);
  const paid = ['OPEN', 'COMPLETED'].includes(order.state) && tenderTotal >= yen(expectedAmount) && totalOk;
  const paymentId = tenders.length ? (tenders[0].payment_id || tenders[0].id || null) : null;
  return { paid, order, paymentId };
}
/* Square へ返金する（売り切れキャンセル・店頭販売取消）。返金IDを返す */
async function squareRefund(paymentId, amount, idempotencyKey) {
  const data = await squareApi('POST', '/v2/refunds', {
    idempotency_key: idempotencyKey,
    payment_id: paymentId,
    amount_money: { amount: yen(amount), currency: 'JPY' },
    reason: 'requested_by_customer',
  });
  const refund = data && data.refund;
  if (!refund || !refund.id) throw new Error('Square返金を作成できませんでした');
  return refund;
}
async function createSquareOrderCheckout(origin, o) {
  const link = await createSquarePaymentLink(
    origin,
    (db.settings.shopName || 'カードショップ') + ' 注文 ' + o.number,
    o.total,
    '/?paid=1&number=' + encodeURIComponent(o.number) + '&provider=square',
    '注文番号 ' + o.number);
  o.squarePaymentLinkId = link.id || null;
  o.squareOrderId = link.order_id || null;
  o.squarePaymentLinkUrl = link.url;
  saveDB();
  return link.url;
}
/* 注文の決済URLを作る（記録された決済方法の方で作る。切り替え前の未払い注文は
   元の方法のまま支払える） */
async function createOrderCheckoutUrl(origin, o) {
  const provider = ['stripe', 'square'].includes(o.payMethod) ? o.payMethod : paymentProvider();
  if (provider === 'square') {
    if (!squareEnabled() && !(squareTokenSource().token && squareLocationId())) throw new Error('Square決済が設定されていません');
    o.payMethod = 'square';
    return createSquareOrderCheckout(origin, o);
  }
  const stripe = stripeClientForKey(stripeKeySource().key);
  if (!stripe) throw new Error('Stripe決済が設定されていません');
  o.payMethod = 'stripe';
  const session = await createCheckoutSession(stripe, origin, o);
  return session.url;
}
/* Stripe Checkout セッションを作成し、注文にセッションIDを記録する。
   注文確定時の自動遷移（POST /api/orders）と、完了画面・注文状況確認からの
   手動の支払い開始（POST /api/orders/checkout）で共用する */
async function createCheckoutSession(stripe, origin, o) {
  /* ポイント利用時は値引きを明細へ金額比で按分する（Stripeはマイナス明細不可のため）。
     按分の端数は最後の明細で調整し、明細合計が「商品小計−ポイント利用」と
     1円単位で一致するようにする。利用なしは従来どおり単価×数量 */
  const used = orderPointsUsed(o);
  let lineItems;
  if (used > 0) {
    const subtotal = Math.max(0, yen(o.subtotal));
    let allocated = 0;
    lineItems = o.items.map((it, idx) => {
      const lineTotal = yen(it.unitPrice) * yen(it.qty);
      const discount = idx === o.items.length - 1
        ? used - allocated
        : (subtotal > 0 ? Math.round(used * lineTotal / subtotal) : 0);
      allocated += discount;
      return {
        price_data: {
          currency: 'jpy',
          product_data: { name: (it.name + (yen(it.qty) > 1 ? ` ×${yen(it.qty)}` : '')).slice(0, 120) },
          unit_amount: Math.max(0, lineTotal - discount),
        },
        quantity: 1,
      };
    }).filter((li) => li.price_data.unit_amount > 0);
    if (!lineItems.length) {
      lineItems = [{ price_data: { currency: 'jpy', product_data: { name: '商品代金（ポイント利用後）' }, unit_amount: 0 }, quantity: 1 }];
    }
  } else {
    // ポイント限定商品（単価0円）はStripe明細に入れない（送料・梱包料金だけ請求する）
    lineItems = o.items.filter((it) => yen(it.unitPrice) > 0).map((it) => ({
      price_data: { currency: 'jpy', product_data: { name: it.name }, unit_amount: it.unitPrice },
      quantity: it.qty,
    }));
  }
  if (o.shippingFee > 0) lineItems.push({
    price_data: { currency: 'jpy', product_data: { name: '送料' }, unit_amount: o.shippingFee },
    quantity: 1,
  });
  if (yen(o.packingFee) > 0) lineItems.push({
    price_data: { currency: 'jpy', product_data: { name: '梱包料金' }, unit_amount: yen(o.packingFee) },
    quantity: 1,
  });
  // 税別注文では消費税も明細に入れ、Stripeの請求額が注文の総合計（税込）と一致するようにする
  if (yen(o.taxAmount) > 0) lineItems.push({
    price_data: { currency: 'jpy', product_data: { name: '消費税（10%）' }, unit_amount: yen(o.taxAmount) },
    quantity: 1,
  });
  const session = await stripe.checkout.sessions.create({
    mode: 'payment',
    line_items: lineItems,
    customer_email: o.customer.email || undefined,
    success_url: origin + '/?paid=1&number=' + encodeURIComponent(o.number) + '&session_id={CHECKOUT_SESSION_ID}',
    cancel_url: origin + '/?paid=0&number=' + encodeURIComponent(o.number),
    metadata: { orderId: o.id, orderNumber: o.number },
  });
  o.stripeSessionId = session.id; saveDB();
  return session;
}
/* 支払い済みセッションの確定処理（検証APIと支払い開始時の既存セッション確認で共用）。
   在庫はこの時点で初めて減らす。支払いの間に売り切れていた場合や、既に
   キャンセルされていた場合は、お金を受け取っているためStripeへ自動返金して
   強制キャンセルする。返金に失敗したら注文に「要返金」フラグを立てて
   管理画面で分かるようにし、在庫はマイナスにしない。
   戻り値：{ paid, cancelled, refunded, refundRequired } */
/* 支払い済み注文の確定処理の共通部（§186 Stripe／Square 共用）。
   doRefund は返金IDを返す非同期関数、refundField は記録先（stripeRefundId／squareRefundId） */
async function settlePaidOrder(o, doRefund, refundField) {
  if (o.paid && o.status !== 'キャンセル') {
    return { paid: true, cancelled: false, refunded: false, refundRequired: false };
  }
  if (o.stripeRefundId || o.squareRefundId) {
    return { paid: false, cancelled: true, refunded: true, refundRequired: false };
  }
  const shortage = o.stockDeducted ? null : orderStockShortage(o);
  if (o.status === 'キャンセル' || shortage) {
    // 既に受け取ったお金は返す
    let refund = null;
    let refundError = '';
    try {
      const refundId = await doRefund();
      if (refundId) refund = { id: refundId };
      else refundError = '決済IDが取得できませんでした';
    } catch (e) { refundError = String(e && e.message || e); }
    restoreStock(o); // 在庫を減らしていた場合だけ戻す（通常は未払いのため減らしていない）
    restoreOrderPointsUsed(o, '売り切れキャンセル'); // 確保していた利用ポイントを返す
    revokeOnlineOrderPoints(o, '売り切れキャンセル');
    o.paid = false;
    o.status = 'キャンセル';
    o.autoCancelled = true;
    o.cancelledAt = o.cancelledAt || new Date().toISOString();
    if (refund) {
      o[refundField] = refund.id;
      o.refundedAt = new Date().toISOString();
      o.refundRequired = false;
      o.refundError = '';
      o.cancelReason = '売り切れのため自動キャンセル（返金済み）';
      sendOrderShopMessage(o, `注文 ${o.number} のキャンセルと返金について`,
        `ご注文ありがとうございました。注文 ${o.number} は、お支払いの間に商品が売り切れたため、自動的にキャンセルとなりました。お支払いいただいた金額は全額返金手続きを行いました。カード会社により反映まで日数がかかる場合があります。ご迷惑をおかけし申し訳ございません。`);
    } else {
      o.refundRequired = true; // 管理画面で「要返金」として目立たせる
      o.refundError = refundError;
      o.cancelReason = '売り切れのため自動キャンセル（要返金）';
      sendOrderShopMessage(o, `注文 ${o.number} のキャンセルについて`,
        `ご注文ありがとうございました。注文 ${o.number} は、お支払いの間に商品が売り切れたため、自動的にキャンセルとなりました。お支払いいただいた金額は返金手続きを行います。ご迷惑をおかけし申し訳ございません。`);
    }
     emailOrderAutoCancelled(o, refund
? `ご注文ありがとうございました。注文 ${o.number} は、お支払いの間に商品が売り切れたため、自動的にキャンセルとなりました。お支払いいただいた金額は全額返金手続きを行いました。カード会社により反映まで日数がかかる場合があります。ご迷惑をおかけし申し訳ございません。`
: `ご注文ありがとうございました。注文 ${o.number} は、お支払いの間に商品が売り切れたため、自動的にキャンセルとなりました。お支払いいただいた金額は返金手続きを行います。ご迷惑をおかけし申し訳ございません。`);
// 返金キャンセルも強制キャンセルのため、注文に紐づくスレッドを完了にする（お客様未読は残す）
completeOrderMessageThreads(o);
    linkPushOrderStock(o);
    saveDB();
    return { paid: false, cancelled: true, refunded: !!refund, refundRequired: !refund };
  }
   o.paid = true;
o.paidAt = o.paidAt || new Date().toISOString();
if (o.status === '注文受付') o.status = '支払い済み';
deductStock(o); // 在庫は支払いが確定したこの時点で減らす
grantOnlineOrderPoints(o); // オンライン注文のポイント付与（1回だけ）
emailOrderPaid(o); // メール通知（支払い完了）
  linkOrderPaid(o); linkPushOrderStock(o);
  // この支払いで売り切れて満たせなくなった他の未払い注文は強制キャンセルする
  cancelUnfulfillableUnpaidOrders(o.id);
  saveDB();
  return { paid: true, cancelled: false, refunded: false, refundRequired: false };
}
async function settlePaidOrderSession(stripe, o, session) {
  return settlePaidOrder(o, async () => {
    const paymentIntentId = typeof session.payment_intent === 'string' ? session.payment_intent : null;
    if (!paymentIntentId) return null;
    const refund = await stripe.refunds.create(
      { payment_intent: paymentIntentId, reason: 'requested_by_customer' },
      { idempotencyKey: 'order-soldout-refund-' + o.id });
    return refund.id;
  }, 'stripeRefundId');
}
async function settlePaidOrderSquare(o, paymentId) {
  if (paymentId) o.squarePaymentId = paymentId;
  return settlePaidOrder(o, async () => {
    if (!paymentId) return null;
    const refund = await squareRefund(paymentId, o.total, 'order-soldout-refund-' + o.id);
    return refund.id;
  }, 'squareRefundId');
}
/* 決済ページの作成（未払い注文のみ）。成功URLに戻った際に検証して支払い済みにする。
   未払いの間は在庫を確保していないため、支払い開始時点で売り切れていたら
   セッションを作らずに強制キャンセルして理由を返す */
route('POST', '/api/orders/checkout', async (req, res) => {
  const b = await readBody(req);
  if (authRateLimited(req, res, 'order-lookup', String(b.number || ''))) return;
  const o = findCustomerOrder(req, b.number, b.phone);
  if (!o) { authFailRecord(req, 'order-lookup', String(b.number || '')); return send(res, 404, { ok: false, error: '注文が見つかりません' }); }
  authFailClear(req, 'order-lookup', String(b.number || ''));
  if (o.paid && o.status !== 'キャンセル') return send(res, 400, { ok: false, error: 'この注文はお支払い済みです' });
  if (yen(o.total) === 0 && orderTotalPointsDeducted(o) > 0 && o.status !== 'キャンセル') {
    return send(res, 400, { ok: false, error: 'この注文はポイントでお支払い済みです', order: orderPublic(o) });
  }
  const provider = ['stripe', 'square'].includes(o.payMethod) ? o.payMethod : paymentProvider();
  const providerReady = provider === 'square'
    ? !!(squareTokenSource().token && squareLocationId())
    : !!stripeKeySource().key;
  if (!providerReady) return send(res, 400, { ok: false, error: 'オンライン決済は現在利用できません' });
  const settledResponse = (settled) => {
    if (settled.paid) return send(res, 400, { ok: false, error: 'この注文はお支払い済みです', order: orderPublic(o) });
    return send(res, 400, {
      ok: false, cancelled: true, refunded: settled.refunded, refundRequired: settled.refundRequired,
      error: settled.refunded
        ? '売り切れのため注文は自動キャンセルとなり、お支払い分は返金手続きを行いました'
        : '売り切れのため注文は自動キャンセルとなりました。お支払い分は返金手続きを行います',
      order: orderPublic(o),
    });
  };
  const soldOutResponse = () => {
    forceCancelUnpaidOrder(o, 'soldout'); saveDB();
    return send(res, 400, {
      ok: false, cancelled: true,
      error: '売り切れのため、注文は自動的にキャンセルとなりました。お支払いは完了していません',
      order: orderPublic(o),
    });
  };
  // 既に開いている決済ページがあれば再利用する（二重の決済リンクで二重に払わせない）。
  // 既に支払われていた場合はここで確定処理に倒す（売り切れなら返金＋キャンセル）
  if (provider === 'stripe' && o.stripeSessionId) {
    const stripe = stripeClientForKey(stripeKeySource().key);
    try {
      const existing = await stripe.checkout.sessions.retrieve(o.stripeSessionId);
      if (existing && existing.payment_status === 'paid'
        && existing.metadata && existing.metadata.orderId === o.id) {
        return settledResponse(await settlePaidOrderSession(stripe, o, existing));
      }
      if (existing && existing.status === 'open' && existing.url && o.status !== 'キャンセル') {
        if (!isAuctionOrder(o) && orderStockShortage(o)) return soldOutResponse();
        return send(res, 200, { ok: true, url: existing.url });
      }
    } catch (e) { /* 取得できなければ新しいセッションを作る */ }
  }
  if (provider === 'square' && o.squareOrderId) {
    try {
      const check = await squareOrderPayment(o.squareOrderId, o.total);
      if (check.paid) return settledResponse(await settlePaidOrderSquare(o, check.paymentId));
      if (o.squarePaymentLinkUrl && o.status !== 'キャンセル'
        && check.order && check.order.state === 'DRAFT') {
        if (!isAuctionOrder(o) && orderStockShortage(o)) return soldOutResponse();
        return send(res, 200, { ok: true, url: o.squarePaymentLinkUrl });
      }
    } catch (e) { /* 取得できなければ新しいリンクを作る */ }
  }
  if (o.status === 'キャンセル') {
    return send(res, 400, {
      ok: false, cancelled: true,
      error: o.cancelReason ? `この注文はキャンセルされています（${o.cancelReason}）` : 'キャンセルされた注文はお支払いできません',
      order: orderPublic(o),
    });
  }
  // 支払い時点で在庫が不足していないか再確認する（未払いの間は在庫を確保していないため）。
  // 売り切れていたら決済ページを作らず、強制キャンセルしてお客様へ知らせる
  if (!isAuctionOrder(o) && orderStockShortage(o)) return soldOutResponse();
  try {
    const url = await createOrderCheckoutUrl(reqOrigin(req), o);
    send(res, 200, { ok: true, url });
  } catch (e) {
    send(res, 502, { ok: false, error: '決済の開始に失敗しました：' + e.message });
  }
});
/* 決済ページの成功URLから戻った際の検証：Webhookは使わず、決済側へ問い合わせて
   支払いを確認する。Stripeは session_id、Squareは注文に記録した Square注文ID の
   一致をもって本人の戻りとみなす。支払いの間に売り切れていた場合・既に
   キャンセルされていた場合は、自動返金して強制キャンセルする */
route('POST', '/api/orders/verify-payment', async (req, res) => {
  const b = await readBody(req);
  const o = db.orders.find((x) => x.number === String(b.number || '').trim());
  if (!o) return send(res, 404, { ok: false, error: '決済情報が見つかりません' });
  /* 注文詳細（個人情報入り）は、決済セッション／Square注文IDの一致・会員本人・
     電話番号一致のいずれかがある場合だけ返す。注文番号だけでは返さない
     （Squareの戻りURLに order_id が付かない場合でも確定処理自体は行う） */
  const orderView = () => {
    const proof = (b.sessionId && o.stripeSessionId === b.sessionId)
      || (b.squareOrderId && o.squareOrderId === b.squareOrderId)
      || !!findCustomerOrder(req, b.number, b.phone);
    return proof ? orderPublic(o) : null;
  };
  try {
    if (o.payMethod === 'square' || b.provider === 'square') {
      if (!o.squareOrderId) return send(res, 404, { ok: false, error: '決済情報が見つかりません' });
      // Squareが戻りURLへ付ける order_id が来た場合は、記録と一致するときだけ進める
      if (b.squareOrderId && b.squareOrderId !== o.squareOrderId) {
        return send(res, 404, { ok: false, error: '決済情報が見つかりません' });
      }
      const check = await squareOrderPayment(o.squareOrderId, o.total);
      if (check.paid) {
        const settled = await settlePaidOrderSquare(o, check.paymentId);
        return send(res, 200, {
          ok: true, paid: settled.paid, cancelled: settled.cancelled,
          refunded: settled.refunded, refundRequired: settled.refundRequired,
          order: orderView(),
        });
      }
      return send(res, 200, { ok: true, paid: false, cancelled: o.status === 'キャンセル', order: orderPublic(o) });
    }
    const stripe = stripeClientForKey(stripeKeySource().key);
    if (!stripe) return send(res, 400, { ok: false, error: 'オンライン決済は現在利用できません' });
    if (!b.sessionId || o.stripeSessionId !== b.sessionId) return send(res, 404, { ok: false, error: '決済情報が見つかりません' });
    const session = await stripe.checkout.sessions.retrieve(b.sessionId);
    if (session.payment_status === 'paid' && session.metadata && session.metadata.orderId === o.id) {
      const settled = await settlePaidOrderSession(stripe, o, session);
      return send(res, 200, {
        ok: true, paid: settled.paid, cancelled: settled.cancelled,
        refunded: settled.refunded, refundRequired: settled.refundRequired,
        order: orderView(),
      });
    }
    send(res, 200, { ok: true, paid: false, cancelled: o.status === 'キャンセル', order: orderPublic(o) });
  } catch (e) {
    send(res, 502, { ok: false, error: '決済の確認に失敗しました：' + e.message });
  }
});

/* ---- 追加請求（店舗管理：作成・取消・入金確認／お客様：オンライン決済） ---- */
/* 開いたままのStripeセッションを失効させる（取消・手動入金確認後の二重支払い防止）。
   失敗しても業務は止めない（ベストエフォート） */
async function expireAdditionalChargeSession(charge) {
  const stripe = stripeClientForKey(stripeKeySource().key);
  if (stripe && charge.stripeSessionId) {
    try { await stripe.checkout.sessions.expire(charge.stripeSessionId); } catch {}
  }
  if (charge.squarePaymentLinkId && squareTokenSource().token) {
    try { await squareApi('DELETE', '/v2/online-checkout/payment-links/' + encodeURIComponent(charge.squarePaymentLinkId)); } catch {}
  }
}
/* 追加請求の作成（店舗管理のみ）。金額は税込・50〜999,999円、理由必須。
   作成と同時に注文紐付けの店舗メッセージを自動送信する（sendMessage=false で止められる） */
route('POST', '/api/admin/orders/:id/additional-charges', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const order = db.orders.find((o) => o.id === p.id);
  if (!order) return send(res, 404, { ok: false, error: '注文が見つかりません' });
  if (order.channel === 'store') return send(res, 400, { ok: false, error: '店頭販売の注文には追加請求を作成できません（店頭で直接お受け取りください）' });
  if (order.status === 'キャンセル') return send(res, 400, { ok: false, error: 'キャンセルされた注文には追加請求を作成できません' });
  const member = order.memberId ? db.members.find((x) => x.id === order.memberId) : null;
  if (order.memberWithdrawn || (member && member.withdrawn)) {
    return send(res, 400, { ok: false, error: '退会済みのお客様の注文のため、追加請求を作成できません' });
  }
  if (!member && !(order.customer && order.customer.phone)) {
    return send(res, 400, { ok: false, error: 'この注文には電話番号が無いため、お客様が追加請求を確認できません' });
  }
  const b = await readBody(req);
  if (order.status === 'キャンセル') return send(res, 409, { ok: false, code: 'conflict', error: 'キャンセルされた注文には追加請求を作成できません' });
  const amount = Number(b.amount);
  if (!Number.isInteger(amount) || amount < ADDITIONAL_CHARGE_MIN || amount > ADDITIONAL_CHARGE_MAX) {
    return send(res, 400, { ok: false, error: `追加請求の金額は${ADDITIONAL_CHARGE_MIN}円〜${ADDITIONAL_CHARGE_MAX.toLocaleString('ja-JP')}円の整数で入力してください` });
  }
  const reason = String(b.reason || '').trim();
  if (!reason) return send(res, 400, { ok: false, error: '追加請求の理由を入力してください（例：配送方法変更に伴う送料差額）' });
  if (reason.length > ADDITIONAL_CHARGE_REASON_MAX) return send(res, 400, { ok: false, error: `理由は${ADDITIONAL_CHARGE_REASON_MAX}文字以内で入力してください` });
  ensureAdditionalCharges();
  db.settings.additionalChargeSeq += 1;
  const charge = {
    id: crypto.randomBytes(16).toString('hex'), // 推測できないIDにする
    number: 'AC-' + String(db.settings.additionalChargeSeq).padStart(6, '0'),
    orderId: order.id, orderNumber: order.number,
    memberId: order.memberId || null,
    amount, reason, status: 'unpaid',
    createdAt: new Date().toISOString(), paidAt: null, cancelledAt: null,
    payMethod: null, payProvider: null, stripeSessionId: null, stripePaymentIntentId: null, squarePaymentLinkId: null, squareOrderId: null, squarePaymentId: null, squarePaymentLinkUrl: null, messageThreadId: null,
    onlinePointsEligible: !!order.memberId, pointsGranted: 0, pointEntryId: null,
    pointsGrantRevokedAt: null, pointsEarnSnapshot: pointsEarnSnapshot(),
  };
  db.additionalCharges.push(charge);
  if (b.sendMessage !== false) {
    const payNote = onlinePaymentEnabled()
      ? 'お支払いは、注文詳細（マイページ、または注文状況の確認）の「追加分を支払う」ボタンからカード決済でお願いいたします。'
      : 'お支払い方法は店舗からの案内に従ってください。';
    const t = sendOrderShopMessage(order, `追加請求のお願い（注文番号 ${order.number}）`,
      `ご注文ありがとうございます。注文番号 ${order.number} につきまして、${reason}として ${amount.toLocaleString('ja-JP')}円 の追加請求をお願いいたします。${payNote}ご不明な点がございましたら、このメッセージにご返信ください。`);
     if (t) charge.messageThreadId = t.id;
}
saveDB();
emailAdditionalCharge(order, charge); // メール通知（追加請求）
send(res, 200, { ok: true, charge: additionalChargeAdminView(charge), order: orderAdminView(order, req.adminActor)});
});
/* 追加請求の取消（店舗管理のみ・未払いのみ）。支払い済みは取消できず、
   返金が必要な場合は Stripe ダッシュボード等で店舗が対応する */
route('POST', '/api/admin/additional-charges/:id/cancel', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const charge = ensureAdditionalCharges().find((c) => c.id === p.id);
  if (!charge) return send(res, 404, { ok: false, error: '追加請求が見つかりません' });
  if (charge.status === 'paid') return send(res, 400, { ok: false, error: '支払い済みの追加請求は取り消せません。返金が必要な場合は決済サービスのダッシュボード等でご対応ください' });
  if (charge.status === 'cancelled') return send(res, 400, { ok: false, error: 'この追加請求は既に取り消されています' });
  await expireAdditionalChargeSession(charge);
  if (charge.status === 'cancelled') return send(res, 409, { ok: false, code: 'conflict', error: 'この追加請求は既に取り消されています' });
  if (charge.status === 'paid') return send(res, 409, { ok: false, code: 'conflict', error: '支払い済みの追加請求は取り消せません' });
  charge.status = 'cancelled';
  charge.cancelledAt = new Date().toISOString();
  const order = db.orders.find((o) => o.id === charge.orderId);
  if (order) {
    sendOrderShopMessage(order, `追加請求の取り消し（注文番号 ${order.number}）`,
      `注文番号 ${order.number} の追加請求（${charge.reason}・${yen(charge.amount).toLocaleString('ja-JP')}円）は取り消しいたしました。お支払いの必要はございません。`);
  }
  saveDB();
  send(res, 200, { ok: true, charge: additionalChargeAdminView(charge), order: order ? orderAdminView(order, req.adminActor) : null });
});
/* 追加請求の入金確認（店舗管理のみ・未払いのみ）。銀行振込等で受け取った分を
   手動で支払い済みにする。Stripe有効時でも使える */
route('POST', '/api/admin/additional-charges/:id/mark-paid', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const charge = ensureAdditionalCharges().find((c) => c.id === p.id);
  if (!charge) return send(res, 404, { ok: false, error: '追加請求が見つかりません' });
  if (charge.status === 'paid') return send(res, 400, { ok: false, error: 'この追加請求は既に支払い済みです' });
  if (charge.status === 'cancelled') return send(res, 400, { ok: false, error: '取り消された追加請求は支払い済みにできません' });
  await expireAdditionalChargeSession(charge); // 決済リンクからの二重支払いを防ぐ
  charge.status = 'paid';
  charge.paidAt = new Date().toISOString();
  charge.payMethod = 'manual';
  const order = db.orders.find((o) => o.id === charge.orderId);
  if (order) grantAdditionalChargePoints(charge, order);
  if (order) {
    sendOrderShopMessage(order, `追加請求のお支払い確認（注文番号 ${order.number}）`,
      `注文番号 ${order.number} の追加請求（${charge.reason}・${yen(charge.amount).toLocaleString('ja-JP')}円）のお支払いを確認いたしました。ありがとうございました。`);
  }
  saveDB();
  send(res, 200, { ok: true, charge: additionalChargeAdminView(charge), order: order ? orderAdminView(order, req.adminActor) : null });
});
/* 追加請求の決済開始（お客様本人：会員ログイン、または注文番号＋電話番号）。
   金額はサーバー側の請求レコードから取り、クライアント指定は受け付けない。
   既に開いている決済ページがあればそれを再利用し、二重の決済リンクを作らない。
   決済方法は開始した時点で記録し、途中で切り替えてもその方法で検証できる */
route('POST', '/api/orders/additional-charges/checkout', async (req, res) => {
  const b = await readBody(req);
  if (authRateLimited(req, res, 'order-lookup', String(b.number || ''))) return;
  const order = findCustomerOrder(req, b.number, b.phone);
  if (!order) { authFailRecord(req, 'order-lookup', String(b.number || '')); return send(res, 404, { ok: false, error: '注文が見つかりません。注文番号と電話番号をご確認ください' }); }
  authFailClear(req, 'order-lookup', String(b.number || ''));
  const charge = ensureAdditionalCharges().find((c) => c.id === String(b.chargeId || '') && c.orderId === order.id);
  if (!charge) return send(res, 404, { ok: false, error: '追加請求が見つかりません' });
  if (charge.status === 'paid') return send(res, 400, { ok: false, error: 'この追加請求はお支払い済みです' });
  if (charge.status === 'cancelled') return send(res, 400, { ok: false, error: 'この追加請求は取り消されています' });
  if (order.status === 'キャンセル') return send(res, 400, { ok: false, error: 'キャンセルされた注文の追加請求はお支払いできません' });
  const provider = ['stripe', 'square'].includes(charge.payProvider) ? charge.payProvider : paymentProvider();
  const providerReady = provider === 'square'
    ? !!(squareTokenSource().token && squareLocationId())
    : !!stripeKeySource().key;
  if (!providerReady) return send(res, 400, { ok: false, error: 'オンライン決済は現在利用できません。お支払い方法は店舗からの案内をお待ちください' });
  const markPaid = (paymentId) => {
    charge.status = 'paid';
    charge.paidAt = charge.paidAt || new Date().toISOString();
    charge.payMethod = provider;
    charge.payProvider = provider;
    if (provider === 'square') charge.squarePaymentId = paymentId || charge.squarePaymentId;
    else charge.stripePaymentIntentId = paymentId || charge.stripePaymentIntentId;
    grantAdditionalChargePoints(charge, order);
    saveDB();
  };
  try {
    const origin = reqOrigin(req);
    if (provider === 'square') {
      if (charge.squareOrderId) {
        const check = await squareOrderPayment(charge.squareOrderId, charge.amount);
        if (check.paid) { markPaid(check.paymentId); return send(res, 400, { ok: false, error: 'この追加請求はお支払い済みです' }); }
        if (charge.squarePaymentLinkUrl && check.order && check.order.state === 'DRAFT') {
          return send(res, 200, { ok: true, url: charge.squarePaymentLinkUrl });
        }
      }
      const link = await createSquarePaymentLink(
        origin,
        (db.settings.shopName || 'カードショップ') + ' 追加請求 ' + charge.number,
        charge.amount,
        '/?paid=1&number=' + encodeURIComponent(order.number) + '&charge_id=' + encodeURIComponent(charge.id) + '&provider=square',
        '追加請求 ' + charge.number + '（注文番号 ' + order.number + '）');
      charge.payProvider = 'square';
      charge.squarePaymentLinkId = link.id || null;
      charge.squareOrderId = link.order_id || null;
      charge.squarePaymentLinkUrl = link.url;
      saveDB();
      return send(res, 200, { ok: true, url: link.url });
    }
    const stripe = stripeClientForKey(stripeKeySource().key);
    if (charge.stripeSessionId) {
      const existing = await stripe.checkout.sessions.retrieve(charge.stripeSessionId);
      if (existing && existing.status === 'open' && existing.url) {
        return send(res, 200, { ok: true, url: existing.url });
      }
      if (existing && existing.payment_status === 'paid') {
        markPaid(typeof existing.payment_intent === 'string' ? existing.payment_intent : null);
        return send(res, 400, { ok: false, error: 'この追加請求はお支払い済みです' });
      }
    }
    const session = await stripe.checkout.sessions.create({
      mode: 'payment',
      line_items: [{
        price_data: { currency: 'jpy', product_data: { name: ('追加請求：' + charge.reason).slice(0, 120) }, unit_amount: yen(charge.amount) },
        quantity: 1,
      }],
      customer_email: (order.customer && order.customer.email) || undefined,
      success_url: origin + '/?paid=1&number=' + encodeURIComponent(order.number) + '&charge_id=' + encodeURIComponent(charge.id) + '&session_id={CHECKOUT_SESSION_ID}',
      cancel_url: origin + '/?paid=0&number=' + encodeURIComponent(order.number) + '&charge_id=' + encodeURIComponent(charge.id),
      metadata: { type: 'additionalCharge', chargeId: charge.id, orderId: order.id, orderNumber: order.number },
    });
    charge.payProvider = 'stripe';
    charge.stripeSessionId = session.id;
    saveDB();
    send(res, 200, { ok: true, url: session.url });
  } catch (e) {
    send(res, 502, { ok: false, error: '決済の開始に失敗しました：' + e.message });
  }
});
/* 追加請求の支払い検証（決済ページからの戻り）。Webhookは使わず、決済側へ
   問い合わせて支払い・金額・紐付けを確認してから支払い済みにする。
   既に支払い済みなら冪等に成功を返す（二重計上しない） */
route('POST', '/api/orders/additional-charges/verify', async (req, res) => {
  const b = await readBody(req);
  const order = db.orders.find((x) => x.number === String(b.number || '').trim());
  const charge = order ? ensureAdditionalCharges().find((c) => c.id === String(b.chargeId || '') && c.orderId === order.id) : null;
  if (!order || !charge) {
    return send(res, 404, { ok: false, error: '決済情報が見つかりません' });
  }
  const orderView = () => {
    const proof = (b.sessionId && charge.stripeSessionId === b.sessionId)
      || (b.squareOrderId && charge.squareOrderId === b.squareOrderId)
      || !!findCustomerOrder(req, b.number, b.phone);
    return proof ? orderPublic(order) : null;
  };
  if (charge.status === 'paid') {
    return send(res, 200, { ok: true, paid: true, charge: additionalChargeCustomerView(charge), order: orderView() });
  }
  try {
    if (charge.payProvider === 'square' || b.provider === 'square') {
      if (!charge.squareOrderId) return send(res, 404, { ok: false, error: '決済情報が見つかりません' });
      if (b.squareOrderId && b.squareOrderId !== charge.squareOrderId) {
        return send(res, 404, { ok: false, error: '決済情報が見つかりません' });
      }
      const check = await squareOrderPayment(charge.squareOrderId, charge.amount);
      if (check.paid && charge.status === 'unpaid') {
        charge.status = 'paid';
        charge.paidAt = new Date().toISOString();
        charge.payMethod = 'square';
        charge.payProvider = 'square';
        charge.squarePaymentId = check.paymentId;
        grantAdditionalChargePoints(charge, order);
        saveDB();
        return send(res, 200, { ok: true, paid: true, charge: additionalChargeCustomerView(charge), order: orderView() });
      }
      return send(res, 200, { ok: true, paid: false, charge: additionalChargeCustomerView(charge), order: orderView() });
    }
    const stripe = stripeClientForKey(stripeKeySource().key);
    if (!stripe) return send(res, 400, { ok: false, error: 'オンライン決済は現在利用できません' });
    if (!b.sessionId || charge.stripeSessionId !== b.sessionId) {
      return send(res, 404, { ok: false, error: '決済情報が見つかりません' });
    }
    const session = await stripe.checkout.sessions.retrieve(b.sessionId);
    const metaOk = session.metadata && session.metadata.type === 'additionalCharge'
      && session.metadata.chargeId === charge.id && session.metadata.orderId === order.id;
    const amountOk = session.amount_total == null || Number(session.amount_total) === yen(charge.amount);
    if (session.payment_status === 'paid' && metaOk && amountOk && charge.status === 'unpaid') {
      charge.status = 'paid';
      charge.paidAt = new Date().toISOString();
      charge.payMethod = 'stripe';
      charge.payProvider = 'stripe';
      charge.stripePaymentIntentId = typeof session.payment_intent === 'string' ? session.payment_intent : null;
      grantAdditionalChargePoints(charge, order);
      saveDB();
      return send(res, 200, { ok: true, paid: true, charge: additionalChargeCustomerView(charge), order: orderView() });
    }
    send(res, 200, { ok: true, paid: false, charge: additionalChargeCustomerView(charge), order: orderView() });
  } catch (e) {
    send(res, 502, { ok: false, error: '決済の確認に失敗しました：' + e.message });
  }
});

/* ---- 店舗管理 API ---- */
route('GET', '/api/admin/state', async (req, res) => {
  send(res, 200, { ok: true, passwordSet: !!db.settings.adminPassHash,
    staff: ensureStaffAccounts().filter((x) => x.enabled !== false && !staffRetired(x)).map((x) => ({ id: x.id, name: x.name })) });
});
route('POST', '/api/admin/setup', async (req, res) => {
  if (db.settings.adminPassHash) return send(res, 400, { ok: false, error: 'パスワードは設定済みです' });
  const b = await readBody(req);
  if (!b.password || String(b.password).length < 8) return send(res, 400, { ok: false, error: '8文字以上のパスワードを設定してください' });
  db.settings.adminPassHash = hashPassword(b.password); saveDB();
  checkAdminDeviceLogin(req, ownerActor(), b.deviceId);
  send(res, 200, { ok: true, token: createSession('admin', 'owner') });
});
route('POST', '/api/admin/login', async (req, res) => {
  const b = await readBody(req);
  const loginId = b.staffId ? 'staff:' + String(b.staffId) : 'owner';
  if (authRateLimited(req, res, 'admin-login', loginId)) return;
  if (b.staffId && maintenanceState().enabled) {
    return send(res, 503, { ok: false, maintenance: true, error: 'メンテナンス中のため、スタッフはログインできません（オーナーのみ）' });
  }
  if (b.staffId) {
    const st = ensureStaffAccounts().find((x) => x.id === b.staffId);
    const staffPassOk = verifyPassword(b.password || '', st ? st.passHash : DUMMY_PASS_HASH);
    if (!st || st.enabled === false || staffRetired(st) || !staffPassOk) {
      authFailRecord(req, 'admin-login', loginId);
      logAdminOperation(st ? { role: 'staff', id: st.id, name: st.name } : null, 'POST', '/api/admin/login', 401, 'スタッフログイン失敗');
      return send(res, 401, { ok: false, error: '名前かパスワードが違います' });
    }
    authFailClear(req, 'admin-login', loginId);
    st.lastLoginAt = new Date().toISOString(); saveDB();
    const actor = staffActorOf(st);
    const dev = checkAdminDeviceLogin(req, actor, b.deviceId);
    logAdminOperation(actor, 'POST', '/api/admin/login', 200, dev.note);
    return send(res, 200, { ok: true, token: createSession('admin', st.id), actor });
  }
  if (!verifyPassword(b.password || '', db.settings.adminPassHash || DUMMY_PASS_HASH) || !db.settings.adminPassHash) {
    authFailRecord(req, 'admin-login', loginId);
    logAdminOperation(ownerActor(), 'POST', '/api/admin/login', 401, 'ログイン失敗');
    return send(res, 401, { ok: false, error: 'パスワードが違います' });
  }
  authFailClear(req, 'admin-login', loginId);
  const actor = ownerActor();
  const dev = checkAdminDeviceLogin(req, actor, b.deviceId);
  logAdminOperation(actor, 'POST', '/api/admin/login', 200, dev.note);
  send(res, 200, { ok: true, token: createSession('admin', 'owner'), actor });
});
/* スタッフ管理（オーナーのみ）：追加・有効/無効・パスワード再設定・操作ログ */
route('GET', '/api/admin/staff', async (req, res) => {
  if (!needOwner(req, res)) return;
  const q = new URL(req.url, 'http://localhost').searchParams;
  const logLimit = Math.min(500, Math.max(1, parseInt(q.get('logLimit'), 10) || 100));
  const log = db.adminOperationLog || [];
  send(res, 200, { ok: true, staff: ensureStaffAccounts().map(staffView), log: log.slice(0, logLimit), logTotal: log.length, logLimit,
    deviceAlerts: adminDeviceAlertsView(), knownDevices: adminKnownDevicesView(), deviceNotify: deviceNotifyStatus(), permissionDefs: STAFF_PERMISSIONS, ...staffBarcodeStateView() });
});
/* 新しい端末ログインの未確認通知を確認済みにする／記録済み端末リセット（オーナーのみ、§151） */
route('POST', '/api/admin/device-alerts/read', async (req, res) => {
  if (!needOwner(req, res)) return;
  ensureAdminDevices();
  const now = new Date().toISOString();
  let n = 0;
  for (const a of db.adminDeviceAlerts) if (!a.readAt) { a.readAt = now; n++; }
  req.adminLogNote = '新しい端末ログイン通知を確認（' + n + '件）';
  saveDB();
  send(res, 200, { ok: true, read: n });
});
route('DELETE', '/api/admin/known-devices', async (req, res) => {
  if (!needOwner(req, res)) return;
  ensureAdminDevices();
  const n = db.adminKnownDevices.length;
  db.adminKnownDevices = [];
  req.adminLogNote = '記録済み端末をリセット（' + n + '件）';
  saveDB();
  send(res, 200, { ok: true, cleared: n });
});
route('POST', '/api/admin/staff', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b = await readBody(req);
  /* §218 苗字・名前を分けて入力（旧nameだけでも可）。記録はフルネーム、上部・レシートは苗字だけ */
  let surname = String(b.surname || '').trim().slice(0, 15);
  let givenName = String(b.givenName || '').trim().slice(0, 15);
  if (!surname && b.name) { const sp = splitPersonName(b.name); surname = sp.surname; givenName = givenName || sp.givenName; }
  const name = personFullName(surname, givenName, '');
  if (!surname) return send(res, 400, { ok: false, error: 'スタッフの苗字を入力してください' });
  if (!b.password || String(b.password).length < 8) return send(res, 400, { ok: false, error: 'パスワードは8文字以上で設定してください' });
  if (ensureStaffAccounts().some((x) => x.name === name)) return send(res, 400, { ok: false, error: '同じ名前のスタッフがいます' });
  const st = { id: uid(), name, surname, givenName, passHash: hashPassword(b.password), enabled: true, createdAt: new Date().toISOString(), lastLoginAt: null,
    permissions: Array.isArray(b.permissions) ? staffPermissionsOf({ permissions: b.permissions }) : STAFF_DEFAULT_PERMISSIONS.slice() };
  db.staffAccounts.push(st); saveDB();
  send(res, 200, { ok: true, staff: staffView(st) });
});
route('POST', '/api/admin/staff/:id', async (req, res, p) => {
  if (!needOwner(req, res)) return;
  const st = ensureStaffAccounts().find((x) => x.id === p.id);
  if (!st) return send(res, 404, { ok: false, error: 'スタッフが見つかりません' });
  const b = await readBody(req);
  if (b.enabled !== undefined) {
    st.enabled = b.enabled === true;
    if (!st.enabled) db.sessions = db.sessions.filter((x) => !(x.kind === 'admin' && x.ownerId === st.id));
  }
  if (b.password !== undefined) {
    if (!b.password || String(b.password).length < 8) return send(res, 400, { ok: false, error: 'パスワードは8文字以上で設定してください' });
    st.passHash = hashPassword(b.password);
    db.sessions = db.sessions.filter((x) => !(x.kind === 'admin' && x.ownerId === st.id));
  }
  if (b.name !== undefined || b.surname !== undefined || b.givenName !== undefined) {
    let surname = b.surname !== undefined ? String(b.surname || '').trim().slice(0, 15) : staffSurnameOf(st);
    let givenName = b.givenName !== undefined ? String(b.givenName || '').trim().slice(0, 15) : staffGivenNameOf(st);
    if (b.surname === undefined && b.givenName === undefined && b.name !== undefined) {
      const sp = splitPersonName(b.name); surname = sp.surname; givenName = sp.givenName;
    }
    const name = personFullName(surname, givenName, '');
    if (!surname) return send(res, 400, { ok: false, error: 'スタッフの苗字を入力してください' });
    if (ensureStaffAccounts().some((x) => x.id !== st.id && x.name === name)) return send(res, 400, { ok: false, error: '同じ名前のスタッフがいます' });
    st.surname = surname; st.givenName = givenName; st.name = name;
  }
  if (b.permissions !== undefined) {
    if (!Array.isArray(b.permissions)) return send(res, 400, { ok: false, error: '権限の指定が不正です' });
    st.permissions = staffPermissionsOf({ permissions: b.permissions });
    const labels = STAFF_PERMISSIONS.filter((x) => st.permissions.includes(x.key)).map((x) => x.label);
    req.adminLogNote = 'スタッフ権限変更「' + st.name + '」可：' + (labels.join('、') || 'なし');
  }
  if (b.retirementDate !== undefined || b.retirementPayTiming !== undefined) {
    if (b.retirementDate !== undefined) {
      const rd = b.retirementDate === null ? '' : String(b.retirementDate || '').trim();
      if (rd && !staffValidDateKey(rd)) return send(res, 400, { ok: false, error: '退職日を正しい日付で入力してください' });
      st.retirementDate = rd || null;
    }
    if (b.retirementPayTiming !== undefined) {
      if (!['normal', 'nextDay', 'retirementMonth'].includes(b.retirementPayTiming)) return send(res, 400, { ok: false, error: '退職時の給料支払い時期の指定が不正です' });
      st.retirementPayTiming = b.retirementPayTiming === 'retirementMonth' ? 'nextDay' : b.retirementPayTiming;
    }
    if (staffRetired(st)) db.sessions = db.sessions.filter((x) => !(x.kind === 'admin' && x.ownerId === st.id));
    req.adminLogNote = st.retirementDate
      ? '退職日を設定「' + st.name + '」' + st.retirementDate + '（給料支払い：' + (staffRetirementPayTiming(st) === 'nextDay' ? '退職日の翌日に全て精算して払う' : '通常通り翌月25日') + '）'
      : '退職日を解除「' + st.name + '」';
  }
  saveDB();
  send(res, 200, { ok: true, staff: staffView(st) });
});

/* 店員バーコード（§204）：発行・再発行・無効化はオーナーのみ。
   コードはオーナーにだけ返し、名札・ラベルはいつでも再印刷できる。
   名札・ラベルの印刷は画面側でこのコードを使って行う */
route('POST', '/api/admin/staff/:id/barcode', async (req, res, p) => {
  if (!needOwner(req, res)) return;
  const st = ensureStaffAccounts().find((x) => x.id === p.id);
  if (!st) return send(res, 404, { ok: false, error: 'スタッフが見つかりません' });
  const b = await readBody(req);
  if (b.action === 'disable') {
    st.barcodeCode = null; st.barcodeIssuedAt = null; saveDB();
    req.adminLogNote = '店員バーコード無効化「' + st.name + '」';
    return send(res, 200, { ok: true, staff: staffView(st) });
  }
  if (b.action !== 'issue') return send(res, 400, { ok: false, error: '操作を指定してください' });
  if (st.enabled === false) return send(res, 400, { ok: false, error: '無効になっているスタッフには発行できません。先に有効にしてください' });
  const reissue = !!st.barcodeCode;
  const code = newStaffBarcode();
  st.barcodeCode = code;
  st.barcodeIssuedAt = new Date().toISOString();
  saveDB();
  req.adminLogNote = '店員バーコード' + (reissue ? '再発行' : '発行') + '「' + st.name + '」' + (reissue ? '（前のバーコードは使えなくなります）' : '');
  send(res, 200, { ok: true, code, staff: staffView(st) });
});
route('POST', '/api/admin/owner-barcode', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b = await readBody(req);
  if (b.action === 'disable') {
    db.settings.ownerBarcodeCode = null; db.settings.ownerBarcodeIssuedAt = null; saveDB();
    req.adminLogNote = 'オーナーの店員バーコード無効化';
    return send(res, 200, { ok: true, ...staffBarcodeStateView() });
  }
  if (b.action !== 'issue') return send(res, 400, { ok: false, error: '操作を指定してください' });
  const reissue = !!db.settings.ownerBarcodeCode;
  const code = newStaffBarcode();
  db.settings.ownerBarcodeCode = code;
  db.settings.ownerBarcodeIssuedAt = new Date().toISOString();
  saveDB();
  req.adminLogNote = 'オーナーの店員バーコード' + (reissue ? '再発行' : '発行') + (reissue ? '（前のバーコードは使えなくなります）' : '');
  send(res, 200, { ok: true, code, ...staffBarcodeStateView() });
});
route('POST', '/api/admin/staff-barcode/settings', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b = await readBody(req);
  const notes = [];
  if (b.passwordRequired !== undefined) {
    if (typeof b.passwordRequired !== 'boolean') return send(res, 400, { ok: false, error: '設定を指定してください' });
    db.settings.staffBarcodePasswordRequired = b.passwordRequired;
    notes.push('店員バーコード切り替えのパスワード入力を' + (b.passwordRequired ? '必須に変更' : '不要に変更'));
  }
  /* §218 会計時の店員バーコード必須（初期値は必須）とオーナーの表示名 */
  if (b.registerHandlerBarcodeRequired !== undefined) {
    if (typeof b.registerHandlerBarcodeRequired !== 'boolean') return send(res, 400, { ok: false, error: '会計時の店員バーコード必須の設定が不正です' });
    db.settings.registerHandlerBarcodeRequired = b.registerHandlerBarcodeRequired;
    notes.push('店頭レジ会計の店員バーコードを' + (b.registerHandlerBarcodeRequired ? '必須に変更' : '必須でなく変更'));
  }
  if (b.ownerSurname !== undefined || b.ownerGivenName !== undefined || b.ownerDisplayName !== undefined) {
    let surname = b.ownerSurname !== undefined ? String(b.ownerSurname || '').trim() : ownerSurname();
    let givenName = b.ownerGivenName !== undefined ? String(b.ownerGivenName || '').trim() : ownerGivenName();
    if (b.ownerSurname === undefined && b.ownerGivenName === undefined && b.ownerDisplayName !== undefined) {
      const sp = splitPersonName(b.ownerDisplayName); surname = sp.surname; givenName = sp.givenName;
    }
    if (surname.length > 15 || givenName.length > 15) return send(res, 400, { ok: false, error: '苗字・名前はそれぞれ15文字以内で入力してください' });
    db.settings.ownerSurname = surname; db.settings.ownerGivenName = givenName;
    db.settings.ownerDisplayName = personFullName(surname, givenName, '');
    notes.push('オーナーの名前を変更');
  }
  if (!notes.length) return send(res, 400, { ok: false, error: '設定を指定してください' });
  saveDB();
  req.adminLogNote = notes.join('／');
  send(res, 200, { ok: true, ...staffBarcodeStateView() });
});
/* 店員バーコードで担当を切り替える（§204）。管理ログイン済みの端末でのみ使える。
   未ログインでは管理画面に入れない。切り替えると新しいセッションを発行し、
   前のセッションは無効にする（権限がその人のものに切り替わる）。
   同じ人のバーコードは切り替えなしで担当確認として扱う（レジ担当の記録用） */
route('POST', '/api/admin/staff-barcode/switch', async (req, res) => {
  const current = adminActorOf(req);
  if (!current) {
    logAdminOperation(null, 'POST', '/api/admin/staff-barcode/switch', 401, '店員バーコード切替を拒否（管理ログインなし）');
    return send(res, 401, { ok: false, code: 'admin-login-required', error: '店員バーコードだけでは管理画面に入れません。先に管理ログインしてください' });
  }
  req.adminActor = current;
  const b = await readBody(req);
  const identifier = 'switch:' + current.id;
  if (authRateLimited(req, res, 'staff-barcode-switch', identifier)) return;
  const code = normalizeStaffBarcode(b.code);
  const target = code ? findStaffBarcodeTarget(code) : null;
  if (!target || (target.role === 'staff' && (target.staff.enabled === false || staffRetired(target.staff)))) {
    authFailRecord(req, 'staff-barcode-switch', identifier);
    req.adminLogNote = '店員バーコード切替を拒否（使えないバーコード）';
    return send(res, 403, { ok: false, code: 'staff-barcode-unusable', error: 'この店員バーコードは使えません（無効化・再発行・削除済みの可能性があります）' });
  }
  if (maintenanceState().enabled && target.role === 'staff') {
    req.adminLogNote = '店員バーコード切替を拒否（メンテナンス中）';
    return send(res, 503, { ok: false, error: 'メンテナンス停止中はスタッフへ切り替えできません。解除はオーナーが行います' });
  }
  if (staffBarcodePasswordRequired()) {
    if (!b.password) {
      return send(res, 401, { ok: false, code: 'staff-barcode-password-required', targetName: target.name, error: '「' + target.name + '」のパスワードを入力してください' });
    }
    if (!verifyPassword(b.password, target.passHash || DUMMY_PASS_HASH) || !target.passHash) {
      authFailRecord(req, 'staff-barcode-switch', identifier);
      req.adminLogNote = '店員バーコード切替を拒否（パスワード不一致・「' + target.name + '」）';
      return send(res, 401, { ok: false, code: 'staff-barcode-password-invalid', targetName: target.name, error: 'パスワードが違います' });
    }
  }
  authFailClear(req, 'staff-barcode-switch', identifier);
  const actor = target.role === 'owner'
    ? ownerActor()
    : staffActorOf(target.staff);
  const same = current.role === actor.role && current.id === actor.id;
  let token = null;
  let sessionTokenHash = '';
  if (same) {
    const session = getSession(req, 'admin');
    sessionTokenHash = session ? session.tokenHash : '';
    req.adminLogNote = '店員バーコード確認「' + actor.name + '」（同じ担当）';
  } else {
    const old = getSession(req, 'admin');
    token = createSession('admin', actor.role === 'owner' ? 'owner' : actor.id);
    sessionTokenHash = sha256(token);
    if (old) db.sessions = db.sessions.filter((x) => x.tokenHash !== old.tokenHash);
    saveDB();
    req.adminLogNote = '担当切替「' + current.name + '」→「' + actor.name + '」（店員バーコード）';
  }
  send(res, 200, {
    ok: true, token, actor, previousActor: current, switched: !same,
    handlerToken: issueStaffBarcodeHandlerToken(actor, sessionTokenHash),
  });
});

/* メンテナンス停止・解除と緊急の強制ログアウト（オーナーのみ、§162） */
route('GET', '/api/admin/maintenance', async (req, res) => {
  if (!needAdmin(req, res)) return;
  send(res, 200, { ok: true, maintenance: maintenanceState() });
});
route('POST', '/api/admin/maintenance', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b = await readBody(req);
  const wasEnabled = maintenanceState().enabled;
  const st = setMaintenance(b.enabled === true, b.message, b.title);
  req.adminLogNote = st.enabled
    ? (wasEnabled ? '緊急停止の文言を更新（' : 'サイトを緊急停止（') + st.title + '：' + st.message.slice(0, 40) + '）'
    : '緊急停止を解除';
  send(res, 200, { ok: true, maintenance: st });
});
route('POST', '/api/admin/security/force-logout', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b = await readBody(req);
  const target = ['staff', 'members', 'all'].includes(b.target) ? b.target : null;
  if (!target) return send(res, 400, { ok: false, error: '対象を指定してください' });
  const before = db.sessions.length;
  db.sessions = db.sessions.filter((s) => {
    if ((target === 'staff' || target === 'all') && s.kind === 'admin' && s.ownerId && s.ownerId !== 'owner' && s.ownerId !== 'admin') return false;
    if ((target === 'members' || target === 'all') && (s.kind === 'member' || s.kind === 'member-pending')) return false;
    return true;
  });
  const n = before - db.sessions.length;
  req.adminLogNote = '強制ログアウト（' + (target === 'staff' ? '全スタッフ' : target === 'members' ? '全会員' : 'スタッフ＋会員') + '・' + n + 'セッション）';
  saveDB();
  send(res, 200, { ok: true, target, cleared: n });
});
/* スタッフ削除（オーナーのみ、§150）：辞めたスタッフ用。アカウントとセッションは即無効になるが、
   操作ログ（adminOperationLog）は消さず、名前もログに残る。無効化は従来どおり別に残す */
route('DELETE', '/api/admin/staff/:id', async (req, res, p) => {
  if (!needOwner(req, res)) return;
  const st = ensureStaffAccounts().find((x) => x.id === p.id);
  if (!st) return send(res, 404, { ok: false, error: 'スタッフが見つかりません' });
  db.staffAccounts = db.staffAccounts.filter((x) => x.id !== st.id);
  ensureAdminDevices(); db.adminKnownDevices = db.adminKnownDevices.filter((d) => d.actorKey !== st.id);
  db.sessions = db.sessions.filter((x) => !(x.kind === 'admin' && x.ownerId === st.id));
  req.adminLogNote = 'スタッフ削除「' + st.name + '」（操作ログは保持）';
  saveDB();
  send(res, 200, { ok: true, deleted: { id: st.id, name: st.name } });
});
/* ---- スタッフ給料管理＋打刻＋シフト管理 ----
   給料はオーナーのみ閲覧・変更（本人にも見せない）。打刻は専用画面で
   店員バーコードを読み取り、状態（未出勤／出勤中／休憩中）に応じた大きな
   選択肢を押して確定する2段階。レジ等での店員バーコードは従来どおり
   担当確認・切替（§204/§218）だけで、打刻にはならない。
   税金・社会保険・手取りの計算はしない（基本給＋手当−控除まで）。
   シフト予定はログイン済み全員が見られるが、給料額・時給は含めない。
   予定の作成・編集・削除はオーナーのみ。スタッフは自分の希望休と
   メモだけ追加・編集・削除できる */
function ensurePayroll() {
  if (!db.payroll || typeof db.payroll !== 'object' || Array.isArray(db.payroll)) db.payroll = { rates: {}, shifts: [], paidMonths: {} };
  if (!db.payroll.rates || typeof db.payroll.rates !== 'object' || Array.isArray(db.payroll.rates)) db.payroll.rates = {};
  if (!Array.isArray(db.payroll.shifts)) db.payroll.shifts = [];
  if (!db.payroll.paidMonths || typeof db.payroll.paidMonths !== 'object' || Array.isArray(db.payroll.paidMonths)) db.payroll.paidMonths = {};
  if (!Array.isArray(db.payroll.roles)) db.payroll.roles = [];
  if (!db.payroll.staffRoles || typeof db.payroll.staffRoles !== 'object' || Array.isArray(db.payroll.staffRoles)) db.payroll.staffRoles = {};
  if (!db.payroll.holidays || typeof db.payroll.holidays !== 'object') db.payroll.holidays = { added: [], removed: [] };
  if (!Array.isArray(db.payroll.holidays.added)) db.payroll.holidays.added = [];
  if (!Array.isArray(db.payroll.holidays.removed)) db.payroll.holidays.removed = [];
  if (!db.payroll.nightPremium || typeof db.payroll.nightPremium !== 'object') db.payroll.nightPremium = { enabled: false, percent: 25 };
  if (typeof db.payroll.nightPremium.enabled !== 'boolean') db.payroll.nightPremium.enabled = false;
  if (!Number.isFinite(Number(db.payroll.nightPremium.percent))) db.payroll.nightPremium.percent = 25;
  if (!db.payroll.payday || typeof db.payroll.payday !== 'object') db.payroll.payday = { closingDay: 0, payDay: 25, payMonthOffset: 1 };
  if (!Number.isInteger(db.payroll.payday.closingDay) || db.payroll.payday.closingDay < 0 || db.payroll.payday.closingDay > 28) db.payroll.payday.closingDay = 0;
  if (!Number.isInteger(db.payroll.payday.payDay) || db.payroll.payday.payDay < 0 || db.payroll.payday.payDay > 28) db.payroll.payday.payDay = 25;
  if (![0, 1].includes(db.payroll.payday.payMonthOffset)) db.payroll.payday.payMonthOffset = 1;
  if (!db.payroll.bankAccounts || typeof db.payroll.bankAccounts !== 'object' || Array.isArray(db.payroll.bankAccounts)) db.payroll.bankAccounts = {};
  if (!Array.isArray(db.payroll.bonuses)) db.payroll.bonuses = [];
  /* 役職の初期候補：初めて開いたときだけ時給0円で並べる。
     一度全部消したら勝手に復活しない（rolesInitialized で覚える） */
  if (db.payroll.roles.length > 0) db.payroll.rolesInitialized = true;
  else if (!db.payroll.rolesInitialized) {
    db.payroll.roles = ['店長', '副店長', '社員', 'アルバイト', 'パート', '研修中']
      .map((name) => ({ id: uid(), name, weekday: 0, weekend: 0, holiday: 0 }));
    db.payroll.rolesInitialized = true;
  }
  return db.payroll;
}
function ensureShiftSchedule() {
  if (!Array.isArray(db.shiftSchedule)) db.shiftSchedule = [];
  return db.shiftSchedule;
}
function payrollPeople() {
  return [{ id: 'owner', name: ownerDisplayName(), surname: ownerSurname() || 'オーナー', givenName: ownerGivenName(), enabled: true, role: 'owner' },
    ...ensureStaffAccounts().map((s) => ({ id: s.id, name: s.name, surname: staffSurnameOf(s) || s.name, givenName: staffGivenNameOf(s), enabled: s.enabled !== false, role: 'staff', retirementDate: staffRetirementDate(s), retired: staffRetired(s), retirementPayTiming: staffRetirementPayTiming(s) }))];
}
function payrollPersonName(staffId, fallback) {
  const p = payrollPeople().find((x) => x.id === staffId);
  return p ? p.name : String(fallback || '');
}
function payrollMonthOf(raw) {
  const m = String(raw || '').trim();
  if (/^\d{4}-(0[1-9]|1[0-2])$/.test(m)) return m;
  return new Intl.DateTimeFormat('en-CA', { timeZone: 'Asia/Tokyo', year: 'numeric', month: '2-digit' }).format(new Date());
}
function payrollTimeToMinutes(t) {
  const m = /^(\d{1,2}):(\d{2})$/.exec(String(t || '').trim());
  if (!m) return null;
  const h = Number(m[1]), min = Number(m[2]);
  if (h > 23 || min > 59) return null;
  return h * 60 + min;
}
function payrollValidTime(t) { return payrollTimeToMinutes(t) !== null; }
function payrollValidDate(d) {
  if (!/^\d{4}-\d{2}-\d{2}$/.test(String(d || ''))) return false;
  const dt = new Date(String(d) + 'T00:00:00Z');
  return !Number.isNaN(dt.getTime()) && dt.toISOString().slice(0, 10) === d;
}
/* ---- 日本の祝日判定（年ごとに計算） ----
   固定祝日・ハッピーマンデー・春分/秋分（近似式）・振替休日・国民の休日。
   手動追加（holidays.added）と除外（holidays.removed）で上書きできる */
function jpHolidayMap(year) {
  const map = new Map();
  const pad = (n) => String(n).padStart(2, '0');
  const key = (m, d) => year + '-' + pad(m) + '-' + pad(d);
  const fixed = [[1,1,'元日'],[2,11,'建国記念の日'],[2,23,'天皇誕生日'],[4,29,'昭和の日'],
    [5,3,'憲法記念日'],[5,4,'みどりの日'],[5,5,'こどもの日'],[8,11,'山の日'],
    [11,3,'文化の日'],[11,23,'勤労感謝の日']];
  for (const [m, d, name] of fixed) map.set(key(m, d), name);
  const nthMonday = (month, n, name) => {
    const first = new Date(Date.UTC(year, month - 1, 1));
    const offset = (8 - first.getUTCDay()) % 7; /* 月曜=1 までの日数 */
    map.set(key(month, 1 + offset + (n - 1) * 7), name);
  };
  nthMonday(1, 2, '成人の日'); nthMonday(7, 3, '海の日');
  nthMonday(9, 3, '敬老の日'); nthMonday(10, 2, 'スポーツの日');
  const y = year - 1980;
  const springDay = Math.floor(20.8431 + 0.242194 * y - Math.floor(y / 4));
  const autumnDay = Math.floor(23.2488 + 0.242194 * y - Math.floor(y / 4));
  map.set(key(3, springDay), '春分の日');
  map.set(key(9, autumnDay), '秋分の日');
  const toDate = (k) => new Date(k + 'T00:00:00Z');
  const fmt = (dt) => dt.toISOString().slice(0, 10);
  /* 振替休日：祝日が日曜なら、その後の最初の平日（祝日でない日） */
  for (const k of [...map.keys()].sort()) {
    if (toDate(k).getUTCDay() !== 0) continue;
    const dt = toDate(k);
    do { dt.setUTCDate(dt.getUTCDate() + 1); } while (map.has(fmt(dt)));
    if (fmt(dt).slice(0, 4) === String(year)) map.set(fmt(dt), '振替休日');
  }
  /* 国民の休日：祝日に挟まれた平日（月〜金） */
  const jan1 = new Date(Date.UTC(year, 0, 1));
  for (let i = 0; i < 366; i++) {
    const dt = new Date(jan1.getTime() + i * 86400000);
    if (dt.getUTCFullYear() !== year) break;
    const k = fmt(dt), dow = dt.getUTCDay();
    if (map.has(k) || dow === 0 || dow === 6) continue;
    const prev = fmt(new Date(dt.getTime() - 86400000));
    const next = fmt(new Date(dt.getTime() + 86400000));
    if (map.has(prev) && map.has(next)) map.set(k, '国民の休日');
  }
  return map;
}
function payrollHolidayName(date) {
  const payroll = ensurePayroll();
  if (payroll.holidays.removed.includes(date)) return '';
  const year = Number(String(date).slice(0, 4));
  const name = Number.isInteger(year) ? (jpHolidayMap(year).get(date) || '') : '';
  if (name) return name;
  if (payroll.holidays.added.includes(date)) return '追加した祝日';
  return '';
}
/* 日付区分：祝日 ＞ 土日（休日） ＞ 平日。祝日が土日でも祝日単価 */
function payrollDayType(date) {
  if (payrollHolidayName(date)) return 'holiday';
  const dow = new Date(String(date) + 'T00:00:00Z').getUTCDay();
  return (dow === 0 || dow === 6) ? 'weekend' : 'weekday';
}
const PAYROLL_DAY_TYPE_LABELS = { weekday: '平日', weekend: '土日', holiday: '祝日' };
function payrollNormalizeRate(rate) {
  if (!rate || typeof rate !== 'object') return null;
  if (rate.type === 'monthly') return { type: 'monthly', amount: Math.max(0, Math.floor(Number(rate.amount) || 0)) };
  if (rate.type === 'hourly') {
    const base = Math.max(0, Math.floor(Number(rate.amount) || 0)); /* 旧 {type:'hourly',amount} は全区分同額 */
    const pick = (v) => (v === undefined || v === null ? base : Math.max(0, Math.floor(Number(v) || 0)));
    return { type: 'hourly', weekday: pick(rate.weekday), weekend: pick(rate.weekend), holiday: pick(rate.holiday), amount: pick(rate.weekday) };
  }
  return null;
}
/* 時給の決定順：個人上書き（hourly）＞ 役職の時給表 ＞ 未設定（null） */
function payrollHourlyRate(staffId, dayType) {
  const payroll = ensurePayroll();
  const personal = payrollNormalizeRate(payroll.rates[staffId]);
  if (personal && personal.type === 'hourly') return personal[dayType];
  const role = payroll.roles.find((r) => r.id === payroll.staffRoles[staffId]);
  if (role) return Math.max(0, Math.floor(Number(role[dayType]) || 0));
  return null;
}
/* 深夜（22:00〜翌5:00）に重なる勤務分。休憩の記録時刻があればその分を引き、
   休憩分だけ手入力の場合は深夜分から休憩分を引く近似（マイナスにしない） */
function payrollNightMinutes(shift) {
  if (!shift || !shift.end) return 0;
  const start = payrollTimeToMinutes(shift.start), end0 = payrollTimeToMinutes(shift.end);
  if (start === null || end0 === null) return 0;
  let end = end0; if (end < start) end += 1440;
  const nightOverlap = (a, b) => {
    let total = 0;
    for (const k of [-1, 0, 1]) {
      const ws = k * 1440 + 1320, we = k * 1440 + 1740; /* 22:00〜翌5:00 */
      total += Math.max(0, Math.min(b, we) - Math.max(a, ws));
    }
    return total;
  };
  let night = nightOverlap(start, end);
  let recordedBreak = 0;
  if (Array.isArray(shift.breaks)) {
    for (const br of shift.breaks) {
      if (!br.start || !br.end) continue;
      let bs = payrollTimeToMinutes(br.start), be = payrollTimeToMinutes(br.end);
      if (bs === null || be === null) continue;
      if (bs < start) bs += 1440;
      if (be <= bs) be += 1440;
      recordedBreak += be - bs;
      night -= nightOverlap(bs, be);
    }
  }
  const breakMinutes = Math.max(0, Math.floor(Number(shift.breakMinutes) || 0));
  const unrecorded = Math.max(0, breakMinutes - recordedBreak);
  night -= Math.min(unrecorded, Math.max(0, night));
  return Math.max(0, Math.min(night, payrollWorkMinutes(shift)));
}
/* 勤務分：終了−開始−休憩分。終了<開始は翌日扱い。勤務中（end=''）は0分 */
function payrollWorkMinutes(shift) {
  if (!shift || !shift.end) return 0;
  const start = payrollTimeToMinutes(shift.start), end0 = payrollTimeToMinutes(shift.end);
  if (start === null || end0 === null) return 0;
  let end = end0;
  if (end < start) end += 1440;
  return Math.max(0, end - start - Math.max(0, Math.floor(Number(shift.breakMinutes) || 0)));
}
function payrollShiftView(shift) {
  const payroll = ensurePayroll();
  const workMinutes = payrollWorkMinutes(shift);
  const working = !shift.end;
  const onBreak = working && Array.isArray(shift.breaks) && shift.breaks.length > 0 && !shift.breaks[shift.breaks.length - 1].end;
  const dayType = payrollDayType(shift.date);
  const personal = payrollNormalizeRate(payroll.rates[shift.staffId]);
  const isMonthly = !!(personal && personal.type === 'monthly');
  const hourlyRate = isMonthly ? null : payrollHourlyRate(shift.staffId, dayType);
  const night = payroll.nightPremium;
  const nightMinutes = (!isMonthly && night.enabled) ? payrollNightMinutes(shift) : 0;
  const basePay = (!isMonthly && hourlyRate !== null) ? Math.round(hourlyRate * workMinutes / 60) : 0;
  const nightPremiumPay = (!isMonthly && night.enabled && hourlyRate !== null)
    ? Math.round(hourlyRate * nightMinutes / 60 * (Number(night.percent) || 0) / 100) : 0;
  return {
    id: shift.id, staffId: shift.staffId, staffName: shift.staffName || payrollPersonName(shift.staffId),
    date: shift.date, start: shift.start || '', end: shift.end || '',
    breakMinutes: Math.max(0, Math.floor(Number(shift.breakMinutes) || 0)),
    breaks: Array.isArray(shift.breaks) ? shift.breaks.map((b) => ({ start: b.start || '', end: b.end || '' })) : [],
    allowance: Math.floor(Number(shift.allowance) || 0), allowanceNote: shift.allowanceNote || '',
    deduction: Math.floor(Number(shift.deduction) || 0), deductionNote: shift.deductionNote || '',
    note: shift.note || '', source: shift.source === 'punch' ? 'punch' : 'manual',
    workMinutes, working, onBreak, basePay, nightMinutes, nightPremiumPay,
    dayType, dayTypeLabel: PAYROLL_DAY_TYPE_LABELS[dayType],
    holidayName: dayType === 'holiday' ? payrollHolidayName(shift.date) : '',
    hourlyRate, hourlyUnset: !isMonthly && (hourlyRate === null || hourlyRate === 0),
    lastPunchAt: shift.lastPunchAt || null, createdAt: shift.createdAt || null, updatedAt: shift.updatedAt || null,
  };
}
function payrollMonthData(month, skipBanner) {
  const payroll = ensurePayroll();
  const people = payrollPeople();
  const shifts = payroll.shifts.filter((s) => String(s.date || '').slice(0, 7) === month)
    .slice().sort((a, b) => String(a.date).localeCompare(String(b.date))
      || String(a.start || '').localeCompare(String(b.start || ''))
      || String(a.staffName || '').localeCompare(String(b.staffName || ''), 'ja'));
  /* 削除済みスタッフ等、現在の名簿に無い人の記録も集計から落とさない */
  const ids = [...new Set([...people.map((p) => p.id), ...shifts.map((s) => s.staffId), ...Object.keys(payroll.rates), ...payroll.bonuses.filter((bn) => bn.month === month).map((bn) => bn.staffId)])];
  const summaries = ids.map((staffId) => {
    const person = people.find((p) => p.id === staffId);
    const mineAll = shifts.filter((s) => s.staffId === staffId);
    const mine = mineAll.filter((s) => !payrollShiftAfterRetirement(s));
    const rate = payrollNormalizeRate(payroll.rates[staffId]);
    const views = mine.map((s) => payrollShiftView(s));
    let basePay = 0;
    if (rate && rate.type === 'monthly') { if (mine.length > 0) basePay = payrollMonthlyProrated(staffId, rate.amount, month + '-01', payrollMonthDay(Number(month.slice(0, 4)), Number(month.slice(5, 7)), 0)); }
    else basePay = views.reduce((a, v) => a + v.basePay, 0);
    const nightPremiumTotal = views.reduce((a, v) => a + v.nightPremiumPay, 0);
    const bonusTotal = payroll.bonuses.filter((bn) => bn.staffId === staffId && bn.month === month)
      .reduce((a, bn) => a + Math.floor(Number(bn.amount) || 0), 0);
    const allowanceTotal = views.reduce((a, v) => a + v.allowance, 0);
    const deductionTotal = views.reduce((a, v) => a + v.deduction, 0);
    const byDayType = {};
    for (const t of ['weekday', 'weekend', 'holiday']) {
      const tv = views.filter((v) => v.dayType === t);
      byDayType[t] = { days: new Set(tv.map((v) => v.date)).size,
        workMinutes: tv.reduce((a, v) => a + v.workMinutes, 0),
        basePay: tv.reduce((a, v) => a + v.basePay, 0) };
    }
    const role = payroll.roles.find((r) => r.id === payroll.staffRoles[staffId]) || null;
    return {
      staffId, staffName: person ? person.name : (mine[0] ? (mine[0].staffName || '') : ''),
      surname: person ? person.surname : '', enabled: person ? person.enabled : false,
      rate, roleId: role ? role.id : '', roleName: role ? role.name : '',
      hourlyUnset: !(rate && rate.type === 'monthly') && views.some((v) => v.hourlyUnset),
      days: new Set(mine.map((s) => s.date)).size, shiftCount: mine.length,
      workMinutes: views.reduce((a, v) => a + v.workMinutes, 0),
      workingCount: views.filter((v) => v.working).length,
      byDayType, nightMinutes: views.reduce((a, v) => a + v.nightMinutes, 0), nightPremiumTotal,
      basePay, allowanceTotal, deductionTotal, bonusTotal,
      total: basePay + nightPremiumTotal + allowanceTotal + bonusTotal - deductionTotal,
      paid: payroll.paidMonths[staffId + ':' + month] === true,
      retirementDate: person ? (person.retirementDate || null) : staffRetirementDateOf(staffId),
      retired: person ? !!person.retired : false,
      retirementPayTiming: person ? (person.retirementPayTiming || 'normal') : 'normal',
      excludedAfterRetirementCount: mineAll.length - mine.length,
    };
  }).filter((x) => people.some((p) => p.id === x.staffId) || x.shiftCount > 0 || x.rate || x.bonusTotal);
  const year = Number(month.slice(0, 4));
  const monthHolidays = [...jpHolidayMap(year).entries()]
    .filter(([date]) => date.slice(0, 7) === month)
    .map(([date, name]) => ({ date, name, removed: payroll.holidays.removed.includes(date), added: false }));
  for (const date of payroll.holidays.added) {
    if (date.slice(0, 7) === month && !monthHolidays.some((h) => h.date === date)) {
      monthHolidays.push({ date, name: '追加した祝日', removed: payroll.holidays.removed.includes(date), added: true });
    }
  }
  monthHolidays.sort((a, b) => a.date.localeCompare(b.date));
  payrollLegalEnrich(month, summaries, shifts);
  return {
    month, staff: people,
    rates: Object.fromEntries(Object.entries(payroll.rates).map(([k, v]) => [k, payrollNormalizeRate(v)])),
    roles: payroll.roles.map((r) => ({ id: r.id, name: r.name,
      weekday: Math.max(0, Math.floor(Number(r.weekday) || 0)),
      weekend: Math.max(0, Math.floor(Number(r.weekend) || 0)),
      holiday: Math.max(0, Math.floor(Number(r.holiday) || 0)) })),
    staffRoles: { ...payroll.staffRoles },
    holidays: { added: [...payroll.holidays.added], removed: [...payroll.holidays.removed], monthHolidays },
    nightPremium: { enabled: payroll.nightPremium.enabled === true, percent: Number(payroll.nightPremium.percent) || 0 },
    payday: { ...payroll.payday },
    bankAccounts: Object.fromEntries(Object.entries(payroll.bankAccounts).map(([k, v]) => [k, {
      bank: (v && v.bank) || '', branch: (v && v.branch) || '',
      type: v && v.type === '当座' ? '当座' : '普通',
      number: (v && v.number) || '', holder: (v && v.holder) || '' }])),
    banner: skipBanner ? null : payrollBannerData(payrollNowJst().date),
    bonuses: payroll.bonuses.filter((bn) => bn.month === month)
      .map((bn) => ({ id: bn.id, staffId: bn.staffId, staffName: bn.staffName || payrollPersonName(bn.staffId),
        month: bn.month, amount: Math.floor(Number(bn.amount) || 0), note: bn.note || '',
        createdAt: bn.createdAt || null, updatedAt: bn.updatedAt || null })),
    shifts: shifts.map((s) => payrollShiftView(s)),
    summaries,
    grandTotal: summaries.reduce((a, x) => a + x.total, 0),
    grossGrandTotal: summaries.reduce((a, x) => a + (x.grossTotal || 0), 0),
    ...payrollLegalMeta(month),
  };
}

/* §238 アダプタ（販売） */
function payrollLegalPeople(){return payrollPeople();}
function payrollLegalPersonName(id){return payrollPersonName(id);}
function payrollLegalRateOf(id){return payrollNormalizeRate(ensurePayroll().rates[id]);}
function payrollLegalHourlyRate(id,t){return payrollHourlyRate(id,t);}
function payrollLegalDayType(d){return payrollDayType(d);}
function payrollLegalWorkMinutes(sh){return payrollWorkMinutes(sh);}
function payrollLegalNightMinutes(sh){return payrollNightMinutes(sh);}
function payrollLegalToday(){return payrollNowJst().date;}
function payrollLegalMonthSummaries(month){return payrollMonthData(month,true).summaries;}
function payrollLegalMonthShifts(month){return ensurePayroll().shifts.filter(sh=>String(sh.date||'').slice(0,7)===month&&!payrollShiftAfterRetirement(sh));}
/* ---- §238 給料の法律対応（残業・有給・源泉徴収・住民税・社会保険・書面） ----
   オーナーのみ。税額表・料率は年度で変わるため設定で直せる形にし、
   画面・書面に「最新の税額表・料率を確認」と明記する。
   未設定・計算できない項目は推測で埋めず「未記録」と出す。 */
const PAYROLL_LEGAL_DEFAULTS = {
  overtimePercent: 25, nightPercent: 25, holidayPercent: 35,
  statutoryHolidayDow: 0, weekStartDow: 0,
  healthRateEmployee: 5.0, healthRateEmployer: 5.0,
  pensionRateEmployee: 9.15, pensionRateEmployer: 9.15,
  careRateEmployee: 0.795, careRateEmployer: 0.795,
  employmentRateEmployee: 0.55, employmentRateEmployer: 0.9,
  basicDeductionMonthly: 48334, dependentDeductionMonthly: 31667,
  basicDeductionAnnual: 580000, dependentDeductionAnnual: 380000, spouseDeductionAnnual: 380000,
};
function payrollLegalEnsure() {
  const p = ensurePayroll();
  if (!p.profiles || typeof p.profiles !== 'object' || Array.isArray(p.profiles)) p.profiles = {};
  if (!Array.isArray(p.paidLeave)) p.paidLeave = [];
  if (!p.printedDocuments || typeof p.printedDocuments !== 'object' || Array.isArray(p.printedDocuments)) p.printedDocuments = {};
  if (!p.legal || typeof p.legal !== 'object' || Array.isArray(p.legal)) p.legal = {};
  for (const [k, v] of Object.entries(PAYROLL_LEGAL_DEFAULTS)) {
    if (!Number.isFinite(Number(p.legal[k]))) p.legal[k] = v;
  }
  return p;
}
function payrollLegalSettings() { return { ...payrollLegalEnsure().legal }; }
function payrollProfileOf(staffId) {
  const p = payrollLegalEnsure();
  const raw = (p.profiles && p.profiles[staffId]) || {};
  const num = (v, d) => (Number.isFinite(Number(v)) && v !== '' && v != null ? Number(v) : d);
  return {
    hireDate: /^\d{4}-\d{2}-\d{2}$/.test(String(raw.hireDate || '')) ? raw.hireDate : '',
    dependents: Math.max(0, Math.min(20, Math.floor(num(raw.dependents, 0)))),
    spouseDeduction: raw.spouseDeduction === true,
    taxColumn: raw.taxColumn === 'otsu' ? 'otsu' : 'kou',
    residentTaxMonthly: Math.max(0, Math.floor(num(raw.residentTaxMonthly, 0))),
    residentTaxStartMonth: /^\d{4}-(0[1-9]|1[0-2])$/.test(String(raw.residentTaxStartMonth || '')) ? raw.residentTaxStartMonth : '',
    healthInsurance: raw.healthInsurance === true,
    pensionInsurance: raw.pensionInsurance === true,
    careInsurance: raw.careInsurance === true,
    employmentInsurance: raw.employmentInsurance === true,
    standardMonthlyRemuneration: Math.max(0, Math.floor(num(raw.standardMonthlyRemuneration, 0))),
    weeklyDays: Math.max(0, Math.min(7, num(raw.weeklyDays, 5))),
    weeklyHours: Math.max(0, Math.min(80, num(raw.weeklyHours, 40))),
    scheduledDailyHours: Math.max(0, Math.min(24, num(raw.scheduledDailyHours, 8))),
    scheduledMonthlyHours: Math.max(0, Math.min(400, num(raw.scheduledMonthlyHours, 0))),
    attendanceRateOk: raw.attendanceRateOk !== false,
    annualOtherDeductions: Math.max(0, Math.floor(num(raw.annualOtherDeductions, 0))),
    jobDescription: String(raw.jobDescription || '').slice(0, 200),
    workPlace: String(raw.workPlace || '').slice(0, 200),
    contractType: String(raw.contractType || '').slice(0, 100),
  };
}
function payrollLegalDow(date) { return new Date(String(date) + 'T00:00:00Z').getUTCDay(); }
function payrollLegalAddMonths(date, months) {
  const [y, m, d] = String(date).split('-').map(Number);
  const idx = y * 12 + (m - 1) + months;
  const ny = Math.floor(idx / 12), nm = (idx % 12) + 1;
  const last = new Date(Date.UTC(ny, nm, 0)).getUTCDate();
  return ny + '-' + String(nm).padStart(2, '0') + '-' + String(Math.min(d, last)).padStart(2, '0');
}
function payrollLegalAddDays(date, days) {
  const dt = new Date(String(date) + 'T00:00:00Z');
  dt.setUTCDate(dt.getUTCDate() + days);
  return dt.toISOString().slice(0, 10);
}
const PAYROLL_PAID_LEAVE_NORMAL = [10, 11, 12, 14, 16, 18, 20];
const PAYROLL_PAID_LEAVE_PROPORTIONAL = {
  4: [7, 8, 9, 10, 12, 13, 15], 3: [5, 6, 6, 8, 9, 10, 11],
  2: [3, 4, 4, 5, 6, 6, 7], 1: [1, 2, 2, 2, 3, 3, 3],
};
function payrollPaidLeaveGrantDays(profile, step) {
  const i = Math.min(step, 6);
  if (profile.weeklyDays >= 5 || profile.weeklyHours >= 30) return PAYROLL_PAID_LEAVE_NORMAL[i];
  const table = PAYROLL_PAID_LEAVE_PROPORTIONAL[Math.max(1, Math.min(4, Math.floor(profile.weeklyDays) || 1))];
  return table[i];
}
function payrollPaidLeaveBalance(staffId, asOf) {
  const p = payrollLegalEnsure();
  const profile = payrollProfileOf(staffId);
  const today = asOf || payrollLegalToday();
  if (!profile.hireDate) return { hireDate: '', grantedTotal: null, takenTotal: 0, balance: null, nextGrantDate: null, nextGrantDays: null, lots: [], unrecorded: true };
  const lots = [];
  for (let step = 0; step < 60; step++) {
    const grantDate = payrollLegalAddMonths(profile.hireDate, 6 + step * 12);
    if (grantDate > today) {
      return finishPaidLeave(p, staffId, lots, today, grantDate, profile.attendanceRateOk ? payrollPaidLeaveGrantDays(profile, step) : 0);
    }
    lots.push({ grantDate, days: profile.attendanceRateOk ? payrollPaidLeaveGrantDays(profile, step) : 0,
      expiresDate: payrollLegalAddMonths(grantDate, 24) });
  }
  return finishPaidLeave(p, staffId, lots, today, null, null);
}
function finishPaidLeave(p, staffId, lots, today, nextGrantDate, nextGrantDays) {
  const taken = (p.paidLeave || []).filter((x) => x.staffId === staffId && String(x.date || '') <= today)
    .sort((a, b) => String(a.date).localeCompare(String(b.date)));
  const lotState = lots.map((lot) => ({ ...lot, remaining: lot.days }));
  let takenTotal = 0;
  for (const rec of taken) {
    let rest = Math.max(0, Number(rec.days) || 0);
    takenTotal += rest;
    for (const lot of lotState) {
      if (rest <= 0) break;
      if (lot.grantDate > rec.date || lot.expiresDate <= rec.date) continue;
      const use = Math.min(lot.remaining, rest);
      lot.remaining -= use; rest -= use;
    }
  }
  const balance = lotState.filter((lot) => lot.expiresDate > today).reduce((a, lot) => a + lot.remaining, 0);
  return { hireDate: payrollProfileOf(staffId).hireDate,
    grantedTotal: lots.reduce((a, lot) => a + lot.days, 0), takenTotal,
    balance: Math.round(balance * 10) / 10, nextGrantDate, nextGrantDays,
    lots: lotState, unrecorded: false };
}
function payrollLegalHourlyBase(staffId, shift) {
  const rate = payrollLegalRateOf(staffId);
  if (rate && rate.type === 'monthly') {
    const hours = payrollProfileOf(staffId).scheduledMonthlyHours;
    return hours > 0 ? rate.amount / hours : null;
  }
  const r = payrollLegalHourlyRate(staffId, payrollLegalDayType(shift.date));
  return r == null ? null : r;
}
function payrollLegalPremium(staffId, shifts) {
  const legal = payrollLegalSettings();
  const sorted = [...shifts].sort((a, b) => String(a.date).localeCompare(String(b.date))
    || String(a.start || '').localeCompare(String(b.start || '')));
  const items = sorted.map((sh) => ({ sh, work: payrollLegalWorkMinutes(sh),
    rate: payrollLegalHourlyBase(staffId, sh),
    holiday: payrollLegalDow(sh.date) === Number(legal.statutoryHolidayDow),
    dailyOt: 0, weeklyOt: 0, holidayMin: 0, nightMin: 0 }));
  for (const it of items) if (it.holiday) it.holidayMin = it.work;
  const byDate = {};
  for (const it of items) if (!it.holiday) (byDate[it.sh.date] = byDate[it.sh.date] || []).push(it);
  for (const list of Object.values(byDate)) {
    let excess = Math.max(0, list.reduce((a, x) => a + x.work, 0) - 480);
    for (let i = list.length - 1; i >= 0 && excess > 0; i--) {
      const use = Math.min(list[i].work, excess);
      list[i].dailyOt = use; excess -= use;
    }
  }
  const byWeek = {};
  for (const it of items) {
    if (it.holiday) continue;
    const diff = (payrollLegalDow(it.sh.date) - Number(legal.weekStartDow) + 7) % 7;
    const key = payrollLegalAddDays(it.sh.date, -diff);
    (byWeek[key] = byWeek[key] || []).push(it);
  }
  for (const list of Object.values(byWeek)) {
    let cumulative = 0;
    for (const it of list) {
      const counted = it.work - it.dailyOt;
      const over = Math.max(0, cumulative + counted - 2400);
      it.weeklyOt = Math.min(counted, over);
      cumulative += counted;
    }
  }
  const nightAlready = ensurePayroll().nightPremium && ensurePayroll().nightPremium.enabled;
  let overtimeMinutes = 0, holidayMinutes = 0, nightMinutes = 0;
  let overtimePay = 0, holidayPay = 0, nightPay = 0, rateUnrecorded = false;
  for (const it of items) {
    const ot = it.dailyOt + it.weeklyOt;
    overtimeMinutes += ot; holidayMinutes += it.holidayMin;
    if (!nightAlready) it.nightMin = payrollLegalNightMinutes(it.sh);
    nightMinutes += it.nightMin;
    if ((ot > 0 || it.holidayMin > 0 || it.nightMin > 0) && !(it.rate > 0)) rateUnrecorded = true;
    if (it.rate > 0) {
      overtimePay += it.rate * ot / 60 * Number(legal.overtimePercent) / 100;
      holidayPay += it.rate * it.holidayMin / 60 * Number(legal.holidayPercent) / 100;
      nightPay += it.rate * it.nightMin / 60 * Number(legal.nightPercent) / 100;
    }
  }
  return { overtimeMinutes, holidayMinutes, nightMinutes,
    overtimePay: Math.round(overtimePay), holidayPay: Math.round(holidayPay),
    nightPay: Math.round(nightPay), rateUnrecorded };
}
function payrollEmploymentDeductionMonthly(a) {
  if (a <= 158333) return 54167;
  if (a <= 299999) return Math.ceil(a * 0.30 + 6667);
  if (a <= 549999) return Math.ceil(a * 0.20 + 36667);
  if (a <= 708330) return Math.ceil(a * 0.10 + 91667);
  return 162500;
}
function payrollTaxBracketMonthly(b) {
  if (b <= 0) return 0;
  if (b <= 162500) return b * 0.05105;
  if (b <= 275000) return b * 0.10210 - 8296;
  if (b <= 579166) return b * 0.20420 - 36374;
  if (b <= 750000) return b * 0.23483 - 54113;
  if (b <= 1500000) return b * 0.33693 - 130688;
  if (b <= 3333333) return b * 0.40840 - 237893;
  return b * 0.45945 - 408061;
}
function payrollWithholdingKou(taxableAfterSocial, profile) {
  const legal = payrollLegalSettings();
  const a = Math.max(0, taxableAfterSocial);
  const deductions = payrollEmploymentDeductionMonthly(a)
    + Number(legal.basicDeductionMonthly)
    + Number(legal.dependentDeductionMonthly) * (profile.dependents + (profile.spouseDeduction ? 1 : 0));
  const b = Math.max(0, a - deductions);
  return Math.max(0, Math.round(payrollTaxBracketMonthly(b) / 10) * 10);
}
function payrollWithholdingOtsu(taxableAfterSocial, profile) {
  const a = Math.max(0, taxableAfterSocial);
  let tax;
  if (a < 105000) tax = Math.floor(a * 0.03063);
  else if (a > 740000) {
    tax = a < 1710000
      ? Math.floor(259200 + (a - 740000) * 0.4084)
      : Math.floor(655400 + (a - 1710000) * 0.45945);
  } else {
    const step = a <= 220999 ? 2000 : 3000;
    const min = a <= 220999 ? 105000 : 221000;
    const base = a === 740000 ? 740000 : a - ((a - min) % step);
    const legal = payrollLegalSettings();
    const calc = (x) => {
      const income = Math.max(0, x - payrollEmploymentDeductionMonthly(x) - Number(legal.basicDeductionMonthly));
      if (income <= 162500) return Math.floor(income * 0.05);
      if (income <= 275000) return Math.floor(income * 0.10 - 8125);
      if (income <= 579166) return Math.floor(income * 0.20 - 35625);
      if (income <= 750000) return Math.floor(income * 0.23 - 53000);
      if (income <= 1500000) return Math.floor(income * 0.33 - 128000);
      return Math.floor(income * 0.40 - 233000);
    };
    const round100 = (v) => Math.round(v / 100) * 100;
    tax = round100(round100(calc(base * 2.5) - calc(base * 1.5)) * 1.021);
  }
  return Math.max(0, tax - 1610 * profile.dependents);
}
function payrollResidentTaxForMonth(profile, month) {
  if (!profile.residentTaxMonthly) return 0;
  if (!profile.residentTaxStartMonth) return profile.residentTaxMonthly;
  const idx = (m) => Number(m.slice(0, 4)) * 12 + Number(m.slice(5, 7)) - 1;
  const diff = idx(month) - idx(profile.residentTaxStartMonth);
  return diff >= 0 && diff < 12 ? profile.residentTaxMonthly : 0;
}
function payrollLegalEnrich(month, summaries, allShifts) {
  const p = payrollLegalEnsure();
  const legal = payrollLegalSettings();
  for (const sum of summaries) {
    const profile = payrollProfileOf(sum.staffId);
    sum.profile = profile;
    sum.paidLeave = payrollPaidLeaveBalance(sum.staffId, payrollLegalAddDays(payrollLegalAddMonths(month + '-01', 1), -1));
    if (sum.staffId === 'owner') {
      sum.grossTotal = sum.total; sum.netTotal = sum.total;
      sum.legal = { ownerExcluded: true, overtimeMinutes: 0, overtimePay: 0, holidayMinutes: 0, holidayPay: 0,
        nightMinutes: 0, nightPay: 0, paidLeaveDays: 0, paidLeavePay: 0,
        insuranceEmployee: 0, insuranceEmployer: 0, insuranceBreakdown: {},
        residentTax: 0, incomeTax: 0, deductionsTotal: 0 };
      continue;
    }
    const mine = (allShifts || []).filter((sh) => sh.staffId === sum.staffId && !payrollShiftAfterRetirement(sh));
    const premium = payrollLegalPremium(sum.staffId, mine);
    const leaveRecords = (p.paidLeave || []).filter((x) => x.staffId === sum.staffId && String(x.date || '').slice(0, 7) === month);
    const paidLeaveDays = leaveRecords.reduce((a, x) => a + Math.max(0, Number(x.days) || 0), 0);
    let paidLeavePay = 0, paidLeaveRateUnrecorded = false;
    const rate = payrollLegalRateOf(sum.staffId);
    if (paidLeaveDays > 0 && !(rate && rate.type === 'monthly')) {
      const hourly = payrollLegalHourlyRate(sum.staffId, 'weekday');
      if (hourly > 0 && profile.scheduledDailyHours > 0) {
        paidLeavePay = Math.round(hourly * profile.scheduledDailyHours * paidLeaveDays);
      } else paidLeaveRateUnrecorded = true;
    }
    const grossTotal = sum.total + premium.overtimePay + premium.holidayPay + premium.nightPay + paidLeavePay;
    const insuranceBase = profile.standardMonthlyRemuneration > 0 ? profile.standardMonthlyRemuneration : Math.max(0, grossTotal);
    const breakdown = {};
    const addInsurance = (key, enrolled, employeeRate, employerRate, base) => {
      breakdown[key] = enrolled
        ? { employee: Math.round(base * Number(employeeRate) / 100), employer: Math.round(base * Number(employerRate) / 100) }
        : { employee: 0, employer: 0 };
    };
    addInsurance('health', profile.healthInsurance, legal.healthRateEmployee, legal.healthRateEmployer, insuranceBase);
    addInsurance('pension', profile.pensionInsurance, legal.pensionRateEmployee, legal.pensionRateEmployer, insuranceBase);
    addInsurance('care', profile.careInsurance, legal.careRateEmployee, legal.careRateEmployer, insuranceBase);
    addInsurance('employment', profile.employmentInsurance, legal.employmentRateEmployee, legal.employmentRateEmployer, Math.max(0, grossTotal));
    const insuranceEmployee = Object.values(breakdown).reduce((a, x) => a + x.employee, 0);
    const insuranceEmployer = Object.values(breakdown).reduce((a, x) => a + x.employer, 0);
    const residentTax = payrollResidentTaxForMonth(profile, month);
    const taxableAfterSocial = Math.max(0, grossTotal - insuranceEmployee);
    const incomeTax = grossTotal > 0
      ? (profile.taxColumn === 'otsu' ? payrollWithholdingOtsu(taxableAfterSocial, profile)
        : payrollWithholdingKou(taxableAfterSocial, profile)) : 0;
    const deductionsTotal = insuranceEmployee + residentTax + incomeTax;
    sum.grossTotal = grossTotal;
    sum.netTotal = grossTotal - deductionsTotal;
    sum.total = sum.netTotal;
    sum.legal = { ...premium, paidLeaveDays, paidLeavePay, paidLeaveRateUnrecorded,
      insuranceBase, insuranceBaseIsStandard: profile.standardMonthlyRemuneration > 0,
      insuranceBreakdown: breakdown, insuranceEmployee, insuranceEmployer,
      residentTax, incomeTax, taxableAfterSocial, deductionsTotal };
  }
  return summaries;
}
function payrollLegalStaffCount() {
  return ensureStaffAccounts().filter((s) => s.enabled !== false && !staffRetired(s)).length;
}
function payrollLegalMeta(month) {
  const p = payrollLegalEnsure();
  const count = payrollLegalStaffCount();
  return { legalSettings: payrollLegalSettings(),
    profiles: Object.fromEntries(payrollLegalPeople().map((person) => [person.id, payrollProfileOf(person.id)])),
    paidLeaveRecords: [...(p.paidLeave || [])].sort((a, b) => String(b.date).localeCompare(String(a.date))),
    staffCount: count,
    workRulesWarning: count >= 10
      ? 'スタッフが10人以上います。就業規則を作成し、労働基準監督署へ届け出る必要があります。'
      : count >= 8 ? 'スタッフが10人に近づいています（現在' + count + '人）。10人以上になると就業規則の作成・届け出が必要です。' : '',
    unprintedDocuments: payrollUnprintedDocuments(),
    unprintedDocumentCount: payrollUnprintedDocuments().length,
    legalNote: '税額表・保険料率は年度で変わります。最新の税額表・料率を確認し、設定で直してください。' };
}
function payrollEmploymentDeductionAnnual(a) {
  if (a <= 1900000) return Math.min(a, 650000);
  if (a <= 3600000) return Math.ceil(a * 0.30 + 80000);
  if (a <= 6600000) return Math.ceil(a * 0.20 + 440000);
  if (a <= 8500000) return Math.ceil(a * 0.10 + 1100000);
  return 1950000;
}
function payrollAnnualTax(taxable) {
  const b = Math.max(0, Math.floor(taxable / 1000) * 1000);
  let tax;
  if (b <= 1950000) tax = b * 0.05;
  else if (b <= 3300000) tax = b * 0.10 - 97500;
  else if (b <= 6950000) tax = b * 0.20 - 427500;
  else if (b <= 9000000) tax = b * 0.23 - 636000;
  else if (b <= 18000000) tax = b * 0.33 - 1536000;
  else if (b <= 40000000) tax = b * 0.40 - 2796000;
  else tax = b * 0.45 - 4796000;
  return Math.max(0, Math.floor(Math.max(0, tax) * 1.021 / 100) * 100);
}
function payrollYearEnd(year, staffId) {
  const legal = payrollLegalSettings();
  const profile = payrollProfileOf(staffId);
  let gross = 0, socialEmployee = 0, socialEmployer = 0, withheld = 0, resident = 0, net = 0;
  const months = [];
  for (let m = 1; m <= 12; m++) {
    const month = year + '-' + String(m).padStart(2, '0');
    const sum = payrollLegalMonthSummaries(month).find((x) => x.staffId === staffId);
    if (!sum) continue;
    months.push({ month, gross: sum.grossTotal || 0, incomeTax: (sum.legal || {}).incomeTax || 0,
      socialEmployee: (sum.legal || {}).insuranceEmployee || 0, net: sum.netTotal || 0 });
    gross += sum.grossTotal || 0;
    socialEmployee += (sum.legal || {}).insuranceEmployee || 0;
    socialEmployer += (sum.legal || {}).insuranceEmployer || 0;
    withheld += (sum.legal || {}).incomeTax || 0;
    resident += (sum.legal || {}).residentTax || 0;
    net += sum.netTotal || 0;
  }
  const employmentDeduction = payrollEmploymentDeductionAnnual(gross);
  const deductions = employmentDeduction + socialEmployee + Number(legal.basicDeductionAnnual)
    + Number(legal.dependentDeductionAnnual) * profile.dependents
    + (profile.spouseDeduction ? Number(legal.spouseDeductionAnnual) : 0)
    + profile.annualOtherDeductions;
  const taxable = Math.max(0, gross - deductions);
  const annualTax = payrollAnnualTax(taxable);
  return { year, staffId, staffName: payrollLegalPersonName(staffId), profile, months,
    gross, employmentDeduction, socialEmployee, socialEmployer, withheld, resident, net,
    basicDeduction: Number(legal.basicDeductionAnnual),
    dependentDeduction: Number(legal.dependentDeductionAnnual) * profile.dependents,
    spouseDeduction: profile.spouseDeduction ? Number(legal.spouseDeductionAnnual) : 0,
    otherDeductions: profile.annualOtherDeductions,
    taxable, annualTax, difference: withheld - annualTax };
}
function payrollLegalYen(v) { return '¥' + Math.round(Number(v) || 0).toLocaleString('ja-JP'); }
function payrollLegalHm(min) { return Math.floor(min / 60) + '時間' + String(Math.round(min % 60)).padStart(2, '0') + '分'; }
function payrollLegalDocument(kind, month, staffId, year) {
  const shopName = (db.settings && db.settings.shopName) || '未記録';
  const summaries = payrollLegalMonthSummaries(month);
  const targets = staffId ? summaries.filter((x) => x.staffId === staffId) : summaries;
  const lines = [];
  const note = '※税額表・保険料率は年度で変わります。最新の税額表・料率を確認してください。未設定の項目は「未記録」と表示しています。';
  if (kind === 'payslip') {
    lines.push(month + ' 給与明細（' + shopName + '）', note);
    for (const s of targets) {
      const l = s.legal || {};
      lines.push('', '■ ' + s.staffName + ' 様',
        '【支給】基本給 ' + payrollLegalYen(s.basePay)
        + '／残業割増 ' + payrollLegalYen(l.overtimePay) + '（' + payrollLegalHm(l.overtimeMinutes || 0) + '）'
        + '／法定休日割増 ' + payrollLegalYen(l.holidayPay)
        + '／深夜割増 ' + payrollLegalYen((s.nightPremiumTotal || 0) + (l.nightPay || 0))
        + '／有給 ' + payrollLegalYen(l.paidLeavePay) + '（' + (l.paidLeaveDays || 0) + '日）'
        + '／手当 ' + payrollLegalYen(s.allowanceTotal)
        + '／ボーナス ' + payrollLegalYen(s.bonusTotal)
        + '／その他控除（勤務記録） ' + payrollLegalYen(s.deductionTotal),
        '支給合計（総支給額） ' + payrollLegalYen(s.grossTotal),
        '【控除】健康保険 ' + payrollLegalYen(((l.insuranceBreakdown || {}).health || {}).employee)
        + '／厚生年金 ' + payrollLegalYen(((l.insuranceBreakdown || {}).pension || {}).employee)
        + '／介護保険 ' + payrollLegalYen(((l.insuranceBreakdown || {}).care || {}).employee)
        + '／雇用保険 ' + payrollLegalYen(((l.insuranceBreakdown || {}).employment || {}).employee)
        + '／所得税（源泉徴収） ' + payrollLegalYen(l.incomeTax)
        + '／住民税 ' + payrollLegalYen(l.residentTax),
        '控除合計 ' + payrollLegalYen(l.deductionsTotal),
        '差引支給額 ' + payrollLegalYen(s.netTotal),
        '勤務 ' + s.days + '日・' + payrollLegalHm(s.workMinutes)
        + '／有給残 ' + (s.paidLeave && s.paidLeave.balance != null ? s.paidLeave.balance + '日' : '未記録（入社日未登録）'));
    }
  } else if (kind === 'attendance') {
    lines.push(month + ' 出勤簿（' + shopName + '）', '保存期間：労働関係書類は原則5年（当面3年）保存してください。', note);
    for (const s of targets) {
      lines.push('', '■ ' + s.staffName + '（入社日 ' + (s.profile.hireDate || '未記録') + '）');
      const mine = payrollLegalMonthShifts(month).filter((sh) => sh.staffId === s.staffId);
      if (!mine.length) lines.push('　勤務記録なし');
      for (const sh of mine) {
        lines.push('　' + sh.date + ' ' + (sh.start || '未記録') + '〜' + (sh.end || '勤務中')
          + ' 休憩' + (sh.breakMinutes || 0) + '分 勤務' + payrollLegalHm(payrollLegalWorkMinutes(sh))
          + (sh.note ? ' ' + sh.note : ''));
      }
      const leave = (payrollLegalEnsure().paidLeave || []).filter((x) => x.staffId === s.staffId && String(x.date).slice(0, 7) === month);
      for (const x of leave) lines.push('　' + x.date + ' 年次有給休暇 ' + x.days + '日' + (x.note ? ' ' + x.note : ''));
      lines.push('　合計 勤務' + s.days + '日・' + payrollLegalHm(s.workMinutes)
        + '／残業' + payrollLegalHm((s.legal || {}).overtimeMinutes || 0)
        + '／有給残 ' + (s.paidLeave && s.paidLeave.balance != null ? s.paidLeave.balance + '日' : '未記録'));
    }
  } else if (kind === 'ledger') {
    lines.push(month + ' 賃金台帳（' + shopName + '）', '保存期間：賃金台帳は原則5年（当面3年）保存してください。', note);
    for (const s of targets) {
      const l = s.legal || {};
      lines.push('', '■ ' + s.staffName + '（入社日 ' + (s.profile.hireDate || '未記録') + '）',
        '　勤務日数 ' + s.days + '日／勤務時間 ' + payrollLegalHm(s.workMinutes)
        + '／残業時間 ' + payrollLegalHm(l.overtimeMinutes || 0)
        + '／法定休日労働 ' + payrollLegalHm(l.holidayMinutes || 0)
        + '／深夜労働 ' + payrollLegalHm((s.nightMinutes || 0) + (l.nightMinutes || 0)),
        '　基本給 ' + payrollLegalYen(s.basePay) + '／残業割増 ' + payrollLegalYen(l.overtimePay)
        + '／法定休日割増 ' + payrollLegalYen(l.holidayPay)
        + '／深夜割増 ' + payrollLegalYen((s.nightPremiumTotal || 0) + (l.nightPay || 0))
        + '／有給 ' + payrollLegalYen(l.paidLeavePay)
        + '／手当 ' + payrollLegalYen(s.allowanceTotal) + '／ボーナス ' + payrollLegalYen(s.bonusTotal),
        '　総支給額 ' + payrollLegalYen(s.grossTotal)
        + '／社会保険料（本人） ' + payrollLegalYen(l.insuranceEmployee)
        + '／所得税 ' + payrollLegalYen(l.incomeTax) + '／住民税 ' + payrollLegalYen(l.residentTax)
        + '／控除合計 ' + payrollLegalYen(l.deductionsTotal)
        + '／差引支給額 ' + payrollLegalYen(s.netTotal));
    }
  } else if (kind === 'contract') {
    const s = targets[0];
    if (!s) return '対象のスタッフが見つかりません。';
    const p = s.profile, legal = payrollLegalSettings();
    const rate = payrollLegalRateOf(s.staffId);
    const wage = rate && rate.type === 'monthly' ? '月給 ' + payrollLegalYen(rate.amount)
      : '時給 平日' + payrollLegalYen(payrollLegalHourlyRate(s.staffId, 'weekday'))
        + '／土日' + payrollLegalYen(payrollLegalHourlyRate(s.staffId, 'weekend'))
        + '／祝日' + payrollLegalYen(payrollLegalHourlyRate(s.staffId, 'holiday'));
    lines.push('労働条件通知書', '',
      '事業場名：' + shopName,
      '氏名：' + s.staffName + ' 様',
      '入社日：' + (p.hireDate || '未記録'),
      '雇用形態：' + (p.contractType || '未記録'),
      '業務内容：' + (p.jobDescription || '未記録'),
      '就業場所：' + (p.workPlace || '未記録'),
      '所定労働日数：週' + p.weeklyDays + '日（週' + p.weeklyHours + '時間）',
      '所定労働時間：1日' + p.scheduledDailyHours + '時間',
      '休憩時間：労働時間が6時間を超える場合は45分以上、8時間を超える場合は1時間以上',
      '休日：法定休日は' + ['日', '月', '火', '水', '木', '金', '土'][Number(legal.statutoryHolidayDow)] + '曜日、その他シフトによる',
      '賃金：' + wage,
      '割増賃金：時間外労働 ' + legal.overtimePercent + '%増し／深夜労働 ' + legal.nightPercent + '%増し／法定休日労働 ' + legal.holidayPercent + '%増し',
      '賃金締切日・支払日：締め日 ' + (ensurePayroll().payday.closingDay === 0 ? '月末' : ensurePayroll().payday.closingDay + '日')
        + '／支払日 ' + (ensurePayroll().payday.payMonthOffset ? '翌月' : '当月')
        + (ensurePayroll().payday.payDay === 0 ? '月末' : ensurePayroll().payday.payDay + '日'),
      '年次有給休暇：入社日から6か月継続勤務し、全労働日の8割以上出勤した場合に法定日数を付与します（週の勤務日数・時間により比例付与の場合があります）。',
      '社会保険・雇用保険：健康保険' + (p.healthInsurance ? '加入' : '未加入')
        + '／厚生年金' + (p.pensionInsurance ? '加入' : '未加入')
        + '／介護保険' + (p.careInsurance ? '加入' : '未加入')
        + '／雇用保険' + (p.employmentInsurance ? '加入' : '未加入'),
      '退職・解雇：退職を希望する場合は原則として14日前までに申し出てください。解雇は労働基準法その他の法令に従います。',
      '', '上記の労働条件を確認しました。', '', '事業主署名：＿＿＿＿＿＿＿＿＿＿　　労働者署名：＿＿＿＿＿＿＿＿＿＿',
      '', note, '※雇入れ時にこの書面を渡し、控えを保存してください。未記録の項目は入れてから渡してください。');
  } else if (kind === 'rules') {
    const legal = payrollLegalSettings();
    lines.push(shopName + ' 就業規則（雛形）', '',
      '第1条（目的）この規則は、' + shopName + '（以下「事業場」）の労働者の労働条件、服務規律その他の就業に関する事項を定める。',
      '第2条（適用範囲）この規則は、事業場に雇用されるすべての労働者に適用する。',
      '第3条（労働時間・休憩）所定労働時間は原則として1日8時間以内、1週40時間以内とし、休憩は労働時間が6時間を超える場合は45分以上、8時間を超える場合は1時間以上とする。始業・終業時刻はシフト表により定める。',
      '第4条（休日）法定休日は' + ['日', '月', '火', '水', '木', '金', '土'][Number(legal.statutoryHolidayDow)] + '曜日とし、その他の休日はシフト表により定める。',
      '第5条（時間外・休日・深夜労働）業務上必要な場合は、労働基準法第36条の協定の範囲内で時間外労働・休日労働を命じることがある。割増賃金は時間外' + legal.overtimePercent + '%、深夜' + legal.nightPercent + '%、法定休日' + legal.holidayPercent + '%とする。',
      '第6条（年次有給休暇）入社日から6か月継続勤務し、全労働日の8割以上出勤した労働者に、法定の年次有給休暇を付与する。週の勤務日数・時間により比例付与となる場合がある。',
      '第7条（賃金）賃金は時給制又は月給制とし、金額は労働条件通知書に定める。締切日・支払日は労働条件通知書に定める。',
      '第8条（服務規律）労働者は、業務上の指示に従い、職場の秩序を守り、顧客情報・個人情報を外部に漏らしてはならない。',
      '第9条（退職・解雇）退職を希望する場合は原則14日前までに申し出る。解雇は労働基準法その他の法令に従う。',
      '第10条（その他）この規則に定めのない事項は、労働基準法その他の法令による。',
      '', '附則：この規則は　　年　　月　　日から施行する。',
      '', '【労働者代表の意見書】',
      '就業規則の作成・変更について、労働者の過半数を代表する者として意見を述べます。',
      '意見：＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿',
      '＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿＿',
      '労働者代表氏名：＿＿＿＿＿＿＿＿＿＿　選出方法：＿＿＿＿＿＿＿＿＿＿',
      '事業主氏名：＿＿＿＿＿＿＿＿＿＿',
      '', '※常時10人以上の労働者を使用する場合は、労働者代表の意見を聴き、意見書を添えて労働基準監督署へ届け出てください。雛形のため、実態に合わせて直し、最新の法令を確認してください。');
  } else if (kind === 'withholding') {
    const ids = staffId ? [staffId] : payrollLegalPeople().filter((x) => x.id !== 'owner').map((x) => x.id);
    lines.push(year + '年分 年末調整・源泉徴収票（' + shopName + '）', note);
    for (const id of ids) {
      const y = payrollYearEnd(year, id);
      lines.push('', '■ ' + y.staffName + ' 様',
        '支払金額（総支給額） ' + payrollLegalYen(y.gross),
        '給与所得控除 ' + payrollLegalYen(y.employmentDeduction),
        '社会保険料控除 ' + payrollLegalYen(y.socialEmployee),
        '基礎控除 ' + payrollLegalYen(y.basicDeduction)
        + '／扶養控除 ' + payrollLegalYen(y.dependentDeduction)
        + '／配偶者控除 ' + payrollLegalYen(y.spouseDeduction)
        + '／その他の控除 ' + payrollLegalYen(y.otherDeductions),
        '課税所得 ' + payrollLegalYen(y.taxable),
        '年税額 ' + payrollLegalYen(y.annualTax),
        '源泉徴収済み額 ' + payrollLegalYen(y.withheld),
        y.difference >= 0 ? '年末調整による還付額 ' + payrollLegalYen(y.difference)
          : '年末調整による追加徴収額 ' + payrollLegalYen(-y.difference),
        '住民税（特別徴収・年合計） ' + payrollLegalYen(y.resident),
        '【源泉徴収票の記載】支払金額 ' + payrollLegalYen(y.gross)
        + '／給与所得控除後の金額 ' + payrollLegalYen(Math.max(0, y.gross - y.employmentDeduction))
        + '／所得控除の額の合計額 ' + payrollLegalYen(y.socialEmployee + y.basicDeduction + y.dependentDeduction + y.spouseDeduction + y.otherDeductions)
        + '／源泉徴収税額 ' + payrollLegalYen(y.annualTax),
        '住所・生年月日・マイナンバー：未記録（源泉徴収票の正式様式へ転記する際に入力してください）');
    }
  } else {
    return '書面の種類を指定してください。';
  }
  return lines.join('\n');
}

const PAYROLL_PRINT_KINDS = { payslip: '給与明細', attendance: '出勤簿', ledger: '賃金台帳' };
function payrollDocumentMonths() {
  const p = payrollLegalEnsure();
  const months = new Set();
  for (const sh of p.shifts || []) if (/^\d{4}-\d{2}/.test(String(sh.date || ''))) months.add(String(sh.date).slice(0, 7));
  for (const bn of p.bonuses || []) if (/^\d{4}-\d{2}$/.test(String(bn.month || ''))) months.add(bn.month);
  for (const x of p.paidLeave || []) if (/^\d{4}-\d{2}/.test(String(x.date || ''))) months.add(String(x.date).slice(0, 7));
  const current = payrollLegalToday().slice(0, 7);
  return [...months].filter((m) => m <= current).sort();
}
function payrollUnprintedDocuments() {
  const p = payrollLegalEnsure();
  const out = [];
  for (const month of payrollDocumentMonths()) {
    for (const kind of Object.keys(PAYROLL_PRINT_KINDS)) {
      if (!p.printedDocuments[kind + ':' + month]) out.push({ kind, kindLabel: PAYROLL_PRINT_KINDS[kind], month });
    }
  }
  return out;
}
function payrollDocumentTextScoped(kind, month, staffId, year, scope) {
  if (!PAYROLL_PRINT_KINDS[kind] || scope === 'month' || !scope) {
    return { text: payrollLegalDocument(kind, month, staffId, year),
      items: PAYROLL_PRINT_KINDS[kind] && !staffId ? [{ kind, month }] : [] };
  }
  let months = payrollDocumentMonths();
  if (scope === 'unprinted') {
    const unprinted = new Set(payrollUnprintedDocuments().filter((x) => x.kind === kind).map((x) => x.month));
    months = months.filter((m) => unprinted.has(m));
  }
  if (!months.length) return { text: PAYROLL_PRINT_KINDS[kind] + '：印刷する分はありません。', items: [] };
  return { text: months.map((m) => payrollLegalDocument(kind, m, staffId, year)).join('\n\n----------------\n\n'),
    items: staffId ? [] : months.map((m) => ({ kind, month: m })) };
}

route('GET', '/api/admin/payroll/document', async (req, res) => {
  if (!needOwner(req, res)) return;
  const q = new URL(req.url, 'http://localhost').searchParams;
  const kind = String(q.get('kind') || '');
  if (!['payslip', 'attendance', 'ledger', 'contract', 'rules', 'withholding'].includes(kind)) {
    return send(res, 400, { ok: false, error: '書面の種類を指定してください' });
  }
  const month = /^\d{4}-(0[1-9]|1[0-2])$/.test(String(q.get('month') || ''))
    ? q.get('month') : payrollLegalToday().slice(0, 7);
  const yearRaw = parseInt(q.get('year'), 10);
  const year = yearRaw >= 2000 && yearRaw <= 2100 ? yearRaw : Number(month.slice(0, 4));
  const staffId = String(q.get('staffId') || '');
  if (staffId && !payrollLegalPeople().some((x) => x.id === staffId)) {
    return send(res, 404, { ok: false, error: 'スタッフが見つかりません' });
  }
  const scope = ['month', 'unprinted', 'all'].includes(String(q.get('scope') || '')) ? String(q.get('scope')) : 'month';
  const scoped = payrollDocumentTextScoped(kind, month, staffId, year, scope);
  send(res, 200, { ok: true, kind, month, year, staffId, scope,
    printItems: scoped.items, text: scoped.text });
});
route('POST', '/api/admin/payroll/profile', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b = await readBody(req);
  const staffId = String(b.staffId || '');
  if (!payrollLegalPeople().some((x) => x.id === staffId) || staffId === 'owner') {
    return send(res, 404, { ok: false, error: 'スタッフが見つかりません' });
  }
  if (b.hireDate && !/^\d{4}-\d{2}-\d{2}$/.test(String(b.hireDate))) {
    return send(res, 400, { ok: false, error: '入社日を正しく入力してください' });
  }
  const p = payrollLegalEnsure();
  p.profiles[staffId] = {
    hireDate: String(b.hireDate || ''), dependents: Math.max(0, Math.min(20, Math.floor(Number(b.dependents) || 0))),
    spouseDeduction: b.spouseDeduction === true, taxColumn: b.taxColumn === 'otsu' ? 'otsu' : 'kou',
    residentTaxMonthly: Math.max(0, Math.floor(Number(b.residentTaxMonthly) || 0)),
    residentTaxStartMonth: /^\d{4}-(0[1-9]|1[0-2])$/.test(String(b.residentTaxStartMonth || '')) ? b.residentTaxStartMonth : '',
    healthInsurance: b.healthInsurance === true, pensionInsurance: b.pensionInsurance === true,
    careInsurance: b.careInsurance === true, employmentInsurance: b.employmentInsurance === true,
    standardMonthlyRemuneration: Math.max(0, Math.floor(Number(b.standardMonthlyRemuneration) || 0)),
    weeklyDays: Math.max(0, Math.min(7, Number(b.weeklyDays) || 0)),
    weeklyHours: Math.max(0, Math.min(80, Number(b.weeklyHours) || 0)),
    scheduledDailyHours: Math.max(0, Math.min(24, Number(b.scheduledDailyHours) || 0)),
    scheduledMonthlyHours: Math.max(0, Math.min(400, Number(b.scheduledMonthlyHours) || 0)),
    attendanceRateOk: b.attendanceRateOk !== false,
    annualOtherDeductions: Math.max(0, Math.floor(Number(b.annualOtherDeductions) || 0)),
    jobDescription: String(b.jobDescription || '').slice(0, 200),
    workPlace: String(b.workPlace || '').slice(0, 200),
    contractType: String(b.contractType || '').slice(0, 100),
  };
  saveDB();
  req.adminLogNote = '給料の法律対応情報を保存「' + payrollLegalPersonName(staffId) + '」';
  send(res, 200, { ok: true, staffId, profile: payrollProfileOf(staffId) });
});
route('POST', '/api/admin/payroll/legal-settings', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b = await readBody(req);
  const p = payrollLegalEnsure();
  for (const k of Object.keys(PAYROLL_LEGAL_DEFAULTS)) {
    if (b[k] === undefined) continue;
    const v = Number(b[k]);
    if (!Number.isFinite(v) || v < 0 || v > 10000000) {
      return send(res, 400, { ok: false, error: '料率・控除額の指定が不正です' });
    }
    p.legal[k] = (k === 'statutoryHolidayDow' || k === 'weekStartDow')
      ? Math.max(0, Math.min(6, Math.floor(v))) : v;
  }
  saveDB();
  req.adminLogNote = '給料の割増率・保険料率・控除額の設定を保存';
  send(res, 200, { ok: true, legalSettings: payrollLegalSettings() });
});
route('POST', '/api/admin/payroll/paid-leave', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b = await readBody(req);
  const staffId = String(b.staffId || '');
  if (!payrollLegalPeople().some((x) => x.id === staffId) || staffId === 'owner') {
    return send(res, 404, { ok: false, error: 'スタッフが見つかりません' });
  }
  if (!/^\d{4}-\d{2}-\d{2}$/.test(String(b.date || ''))) {
    return send(res, 400, { ok: false, error: '有給取得日を入力してください' });
  }
  const days = Number(b.days);
  if (!Number.isFinite(days) || days <= 0 || days > 31) {
    return send(res, 400, { ok: false, error: '有給日数を入力してください' });
  }
  const p = payrollLegalEnsure();
  const record = { id: uid(), staffId, staffName: payrollLegalPersonName(staffId),
    date: String(b.date), days, note: String(b.note || '').slice(0, 200), createdAt: new Date().toISOString() };
  p.paidLeave.push(record);
  saveDB();
  req.adminLogNote = '有給取得を記録「' + record.staffName + '」' + record.date + ' ' + days + '日';
  send(res, 200, { ok: true, record, balance: payrollPaidLeaveBalance(staffId) });
});
route('POST', '/api/admin/payroll/paid-leave/delete', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b = await readBody(req);
  const p = payrollLegalEnsure();
  const idx = p.paidLeave.findIndex((x) => x.id === b.id);
  if (idx < 0) return send(res, 404, { ok: false, error: '有給記録が見つかりません' });
  const [removed] = p.paidLeave.splice(idx, 1);
  saveDB();
  req.adminLogNote = '有給記録を削除「' + (removed.staffName || '') + '」' + removed.date;
  send(res, 200, { ok: true, deleted: { id: removed.id } });
});

route('POST', '/api/admin/payroll/document/printed', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b = await readBody(req);
  const items = Array.isArray(b.items) ? b.items : [{ kind: b.kind, month: b.month }];
  const p = payrollLegalEnsure();
  let count = 0;
  for (const item of items) {
    const kind = String((item && item.kind) || ''), month = String((item && item.month) || '');
    if (!PAYROLL_PRINT_KINDS[kind] || !/^\d{4}-(0[1-9]|1[0-2])$/.test(month)) {
      return send(res, 400, { ok: false, error: '印刷済みにする書面・月を指定してください' });
    }
    p.printedDocuments[kind + ':' + month] = new Date().toISOString();
    count++;
  }
  saveDB();
  req.adminLogNote = '給料書面を印刷済みに記録（' + count + '件）';
  send(res, 200, { ok: true, count, unprintedDocumentCount: payrollUnprintedDocuments().length,
    unprintedDocuments: payrollUnprintedDocuments() });
});

function payrollCopyText(month) {
  const data = payrollMonthData(month);
  const yenF = (v) => yen(v).toLocaleString('ja-JP') + '円';
  const hm = (mins) => Math.floor(mins / 60) + '時間' + String(mins % 60).padStart(2, '0') + '分';
  const lines = [month + ' スタッフ給料一覧', '※残業割増・有給・社会保険・所得税・住民税を計算し、合計は差引支給額です。税額表・料率は最新のものを確認してください。'];
  for (const sum of data.summaries) {
    const rateLabel = sum.rate && sum.rate.type === 'monthly' ? '月給' + yenF(sum.rate.amount)
      : sum.rate && sum.rate.type === 'hourly' ? '時給（個人）平日' + yenF(sum.rate.weekday) + '／土日' + yenF(sum.rate.weekend) + '／祝日' + yenF(sum.rate.holiday)
      : sum.roleName ? '役職「' + sum.roleName + '」の時給表' : '時給未設定';
    lines.push('', '■ ' + sum.staffName + (sum.retirementDate ? '【退職者・退職日 ' + sum.retirementDate + '】' : '') + '（' + rateLabel + '）' + (sum.paid ? '【支払い済み】' : ''),
      '勤務 ' + sum.days + '日・' + hm(sum.workMinutes) + '／基本給 ' + yenF(sum.basePay)
      + '／手当 ' + yenF(sum.allowanceTotal) + '／控除 ' + yenF(sum.deductionTotal)
      + (sum.nightPremiumTotal ? '／深夜割増 ' + yenF(sum.nightPremiumTotal) : '')
      + (sum.bonusTotal ? '／ボーナス ' + yenF(sum.bonusTotal) : '')
      + '／合計 ' + yenF(sum.total));
    if (sum.legal && !sum.legal.ownerExcluded) lines.push('　残業割増 ' + yenF(sum.legal.overtimePay) + '／法定休日割増 ' + yenF(sum.legal.holidayPay) + '／有給 ' + yenF(sum.legal.paidLeavePay) + '／総支給額 ' + yenF(sum.grossTotal) + '／社会保険 ' + yenF(sum.legal.insuranceEmployee) + '／所得税 ' + yenF(sum.legal.incomeTax) + '／住民税 ' + yenF(sum.legal.residentTax) + '／差引支給額 ' + yenF(sum.netTotal));
    const bank = (data.bankAccounts || {})[sum.staffId];
    lines.push('　振込口座：' + (bank && bank.number
      ? [bank.bank, bank.branch, bank.type, bank.number, bank.holder].filter(Boolean).join(' ')
      : '口座未登録'));
    lines.push('　区分別：' + ['weekday', 'weekend', 'holiday'].map((t) =>
      PAYROLL_DAY_TYPE_LABELS[t] + ' ' + sum.byDayType[t].days + '日・' + hm(sum.byDayType[t].workMinutes) + '・' + yenF(sum.byDayType[t].basePay)).join('／')
      + (sum.hourlyUnset ? '　※時給未設定の勤務があります（0円で計算）' : ''));
    for (const bn of (data.bonuses || []).filter((x) => x.staffId === sum.staffId)) {
      lines.push('　ボーナス ' + yenF(bn.amount) + (bn.note ? '（' + bn.note + '）' : ''));
    }
    const mine = data.shifts.filter((s) => s.staffId === sum.staffId);
    if (!mine.length) lines.push('　勤務記録なし');
    for (const s of mine) {
      lines.push('　' + s.date + ' ' + s.start + '〜' + (s.end || '勤務中')
        + ' 休憩' + s.breakMinutes + '分 勤務' + hm(s.workMinutes)
        + ' ' + s.dayTypeLabel + (s.holidayName ? '（' + s.holidayName + '）' : '')
        + (!(sum.rate && sum.rate.type === 'monthly') ? ' 時給' + (s.hourlyRate === null ? '未設定' : yenF(s.hourlyRate)) + ' 基本給' + yenF(s.basePay) : '')
        + (s.nightPremiumPay ? ' 深夜割増' + yenF(s.nightPremiumPay) + '（深夜' + s.nightMinutes + '分）' : '')
        + (s.allowance ? ' 手当' + yenF(s.allowance) + (s.allowanceNote ? '（' + s.allowanceNote + '）' : '') : '')
        + (s.deduction ? ' 控除' + yenF(s.deduction) + (s.deductionNote ? '（' + s.deductionNote + '）' : '') : '')
        + (s.note ? ' メモ：' + s.note : ''));
    }
  }
  lines.push('', '全員合計：' + yenF(data.grandTotal));
  return lines.join('\n');
}
/* 給料日バナー（オーナーのみ）：給料日の7日前から当日まで管理画面トップに出す。
   締め日（0=月末）・支払日（0=月末）・当月/翌月払いを設定できる */
function payrollDateAddDays(date, days) {
  const dt = new Date(date + 'T00:00:00Z');
  dt.setUTCDate(dt.getUTCDate() + days);
  return dt.toISOString().slice(0, 10);
}
function payrollMonthDay(year, month1, day) { /* month1=1..12、day=0は月末 */
  const last = new Date(Date.UTC(year, month1, 0)).getUTCDate();
  const d = day === 0 ? last : Math.min(day, last);
  return year + '-' + String(month1).padStart(2, '0') + '-' + String(d).padStart(2, '0');
}
/* §237 退職日の翌日に全て精算して払う人の未払い（退職日の翌日が支払い期限）。
   退職月までの未払い月を合計する。オーナー向けAPIにだけ含める */
function payrollRetirementDues(today) {
  const payroll = ensurePayroll();
  const dues = [];
  for (const st of ensureStaffAccounts()) {
    const r = staffRetirementDate(st);
    if (!r || staffRetirementPayTiming(st) !== 'nextDay') continue;
    const months = [];
    let total = 0;
    const endIdx = Number(r.slice(0, 4)) * 12 + Number(r.slice(5, 7)) - 1;
    for (let i = endIdx - 23; i <= endIdx; i++) {
      const month = Math.floor(i / 12) + '-' + String((i % 12) + 1).padStart(2, '0');
      if (payroll.paidMonths[st.id + ':' + month] === true) continue;
      const sum = payrollMonthData(month, true).summaries.find((x) => x.staffId === st.id);
      if (sum && sum.total > 0) { months.push({ month, total: sum.total }); total += sum.total; }
    }
    if (total <= 0) continue;
    const dueDate = new Date(Date.parse(r + 'T00:00:00Z') + 86400000).toISOString().slice(0, 10);
    const daysUntil = Math.round((Date.parse(dueDate + 'T00:00:00Z') - Date.parse(today + 'T00:00:00Z')) / 86400000);
    dues.push({ staffId: st.id, staffName: st.name, retirementDate: r, dueDate, daysUntil,
      dueSoon: daysUntil <= 7, total, months,
      bankAccount: (payroll.bankAccounts || {})[st.id] || null });
  }
  return dues;
}
function payrollBannerData(today) {
  const payroll = ensurePayroll();
  const { closingDay, payDay, payMonthOffset } = payroll.payday;
  const baseYear = Number(today.slice(0, 4)), baseMonth = Number(today.slice(5, 7));
  let best = null;
  for (let i = -2; i <= 4; i++) {
    const mIdx = (baseYear * 12 + (baseMonth - 1)) + i;
    const cy = Math.floor(mIdx / 12), cm = (mIdx % 12) + 1;
    const closing = payrollMonthDay(cy, cm, closingDay);
    const pIdx = mIdx + payMonthOffset;
    const payday = payrollMonthDay(Math.floor(pIdx / 12), (pIdx % 12) + 1, payDay);
    if (payday < today) continue;
    if (!best || payday < best.payday) {
      const prevIdx = mIdx - 1;
      const prevClosing = payrollMonthDay(Math.floor(prevIdx / 12), (prevIdx % 12) + 1, closingDay);
      best = { payday, closing, closingMonth: cy + '-' + String(cm).padStart(2, '0'),
        periodStart: payrollDateAddDays(prevClosing, 1), periodEnd: closing };
    }
  }
  const daysUntil = Math.round((Date.parse(best.payday + 'T00:00:00Z') - Date.parse(today + 'T00:00:00Z')) / 86400000);
  const shifts = payroll.shifts.filter((sh) => sh.date >= best.periodStart && sh.date <= best.periodEnd && !payrollShiftAfterRetirement(sh));
  const byStaff = new Map();
  for (const sh of shifts) {
    if (!byStaff.has(sh.staffId)) byStaff.set(sh.staffId, []);
    byStaff.get(sh.staffId).push(sh);
  }
  let total = 0, unpaidCount = 0;
  for (const [staffId, mine] of byStaff) {
    const rate = payrollNormalizeRate(payroll.rates[staffId]);
    let sum = 0;
    if (rate && rate.type === 'monthly') sum += payrollMonthlyProrated(staffId, rate.amount, best.periodStart, best.periodEnd); /* 期間内に勤務があれば月給を1回（退職時は日割り） */
    for (const sh of mine) {
      const v = payrollShiftView(sh);
      if (!(rate && rate.type === 'monthly')) sum += v.basePay + v.nightPremiumPay;
      sum += v.allowance - v.deduction;
    }
    total += sum;
    if (payroll.paidMonths[staffId + ':' + best.closingMonth] !== true) unpaidCount++;
  }
  /* 給料日が属する月のボーナスを合計に含める（実績・予想とも） */
  const paydayMonth = best.payday.slice(0, 7);
  const bonusTotal = payroll.bonuses.filter((bn) => bn.month === paydayMonth)
    .reduce((a, bn) => a + Math.floor(Number(bn.amount) || 0), 0);
  total += bonusTotal;
  /* 予想金額：実績合計＋対象期間の残りのシフト予定分。
     予定は「今日以降で、まだ実績が無い日」だけ数える（過去の未出勤予定や
     実績がある日は二重に数えない）。月給は実績が無くても予定があれば1回。
     手当・控除は実績分のみ。給料日当日は確定（予想ではない） */
  const isForecast = daysUntil > 0;
  let forecastTotal = total, futureScheduleCount = 0;
  if (isForecast) {
    const actualKeys = new Set(shifts.map((sh) => sh.staffId + ':' + sh.date));
    const monthlyCounted = new Set([...byStaff.keys()].filter((id) => {
      const r = payrollNormalizeRate(payroll.rates[id]); return r && r.type === 'monthly';
    }));
    const future = ensureShiftSchedule().filter((e) => e.type === 'work'
      && e.date >= best.periodStart && e.date <= best.periodEnd && e.date >= today
      && !(staffRetirementDateOf(e.staffId) && e.date >= staffRetirementDateOf(e.staffId))
      && !actualKeys.has(e.staffId + ':' + e.date));
    futureScheduleCount = future.length;
    for (const e of future) {
      const rate = payrollNormalizeRate(payroll.rates[e.staffId]);
      if (rate && rate.type === 'monthly') {
        if (!monthlyCounted.has(e.staffId)) { forecastTotal += payrollMonthlyProrated(e.staffId, rate.amount, best.periodStart, best.periodEnd); monthlyCounted.add(e.staffId); }
        continue;
      }
      const dayType = payrollDayType(e.date);
      const hourly = payrollHourlyRate(e.staffId, dayType);
      if (hourly === null) continue;
      const like = { start: e.start, end: e.end, breakMinutes: e.breakMinutes, breaks: [] };
      forecastTotal += Math.round(hourly * payrollWorkMinutes(like) / 60);
      if (payroll.nightPremium.enabled) {
        forecastTotal += Math.round(hourly * payrollNightMinutes(like) / 60 * (Number(payroll.nightPremium.percent) || 0) / 100);
      }
    }
  }
  /* §236 支払日（翌月25日等）を過ぎても支払い済み未チェックなら通知を残す */
  let overdueUnpaidCount = 0;
  for (let i = -12; i <= -1; i++) {
    const mIdx = (baseYear * 12 + (baseMonth - 1)) + i;
    const cy = Math.floor(mIdx / 12), cm = (mIdx % 12) + 1;
    const closingMonth = cy + '-' + String(cm).padStart(2, '0');
    if (closingMonth >= best.closingMonth) continue;
    const closing = payrollMonthDay(cy, cm, closingDay);
    const pIdx = mIdx + payMonthOffset;
    const payday = payrollMonthDay(Math.floor(pIdx / 12), (pIdx % 12) + 1, payDay);
    if (payday >= today) continue;
    const prevIdx = mIdx - 1;
    const prevClosing = payrollMonthDay(Math.floor(prevIdx / 12), (prevIdx % 12) + 1, closingDay);
    const periodStart = payrollDateAddDays(prevClosing, 1);
    const staffIds = new Set(payroll.shifts
      .filter((sh) => sh.date >= periodStart && sh.date <= closing && !payrollShiftAfterRetirement(sh)).map((sh) => sh.staffId));
    overdueUnpaidCount += [...staffIds]
      .filter((staffId) => payroll.paidMonths[staffId + ':' + closingMonth] !== true).length;
  }
  const retirementDues = payrollRetirementDues(today);
  const retirementDueSoonCount = retirementDues.filter((d) => d.dueSoon).length;
  const unprintedDocumentCount = payrollUnprintedDocuments().length;
  const badgeUnpaidCount = (daysUntil >= 0 && daysUntil <= 7 ? unpaidCount : 0) + overdueUnpaidCount + retirementDueSoonCount + unprintedDocumentCount;
  return { today, payday: best.payday, daysUntil,
    show: (daysUntil >= 0 && daysUntil <= 7) || overdueUnpaidCount > 0 || retirementDueSoonCount > 0,
    overdueUnpaidCount, badgeUnpaidCount, unprintedDocumentCount, retirementDues, retirementDueSoonCount,
    periodStart: best.periodStart, periodEnd: best.periodEnd, closingMonth: best.closingMonth,
    total, actualTotal: total, forecastTotal, isForecast, futureScheduleCount, bonusTotal,
    hasFutureSchedule: futureScheduleCount > 0,
    unpaidCount, staffCount: byStaff.size, paydaySettings: { ...payroll.payday } };
}
route('GET', '/api/admin/payroll/banner', async (req, res) => {
  if (!needOwner(req, res)) return;
  send(res, 200, { ok: true, banner: payrollBannerData(payrollNowJst().date) });
});
route('GET', '/api/admin/payroll', async (req, res) => {
  if (!needOwner(req, res)) return;
  const month = payrollMonthOf(new URL(req.url, 'http://localhost').searchParams.get('month'));
  send(res, 200, { ok: true, ...payrollMonthData(month) });
});
route('GET', '/api/admin/payroll/copy', async (req, res) => {
  if (!needOwner(req, res)) return;
  const month = payrollMonthOf(new URL(req.url, 'http://localhost').searchParams.get('month'));
  send(res, 200, { ok: true, month, text: payrollCopyText(month) });
});
route('POST', '/api/admin/payroll/rate', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b = await readBody(req);
  const staffId = String(b.staffId || '');
  if (!payrollPeople().some((p) => p.id === staffId)) return send(res, 404, { ok: false, error: 'スタッフが見つかりません' });
  const payroll = ensurePayroll();
  if (b.type === 'none') {
    delete payroll.rates[staffId];
  } else if (b.type === 'monthly') {
    const amount = Number(b.amount);
    if (!Number.isInteger(amount) || amount < 0 || amount > 100000000) return send(res, 400, { ok: false, error: '月給は0円以上の整数で入力してください' });
    payroll.rates[staffId] = { type: 'monthly', amount };
  } else if (b.type === 'hourly') {
    /* 個人上書き時給（平日・土日・祝日）。amount だけなら全区分同額 */
    const pick = (v) => (v === undefined || v === null || v === '' ? Number(b.amount) : Number(v));
    const weekday = pick(b.weekday), weekend = pick(b.weekend), holiday = pick(b.holiday);
    for (const [label, v] of [['平日時給', weekday], ['土日時給', weekend], ['祝日時給', holiday]]) {
      if (!Number.isInteger(v) || v < 0 || v > 100000000) return send(res, 400, { ok: false, error: label + 'は0円以上の整数で入力してください' });
    }
    payroll.rates[staffId] = { type: 'hourly', weekday, weekend, holiday };
  } else {
    return send(res, 400, { ok: false, error: '時給か月給を選んでください' });
  }
  saveDB();
  req.adminLogNote = '給料設定「' + payrollPersonName(staffId) + '」を変更';
  send(res, 200, { ok: true, rates: Object.fromEntries(Object.entries(payroll.rates).map(([k, v]) => [k, payrollNormalizeRate(v)])) });
});
route('POST', '/api/admin/payroll/roles', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b = await readBody(req);
  const payroll = ensurePayroll();
  const amountOk = (v) => Number.isInteger(Number(v)) && Number(v) >= 0 && Number(v) <= 100000000;
  if (b.roles !== undefined) {
    if (!Array.isArray(b.roles) || b.roles.length > 50) return send(res, 400, { ok: false, error: '役職の一覧が不正です' });
    const next = [];
    for (const r of b.roles) {
      const name = String((r && r.name) || '').trim().slice(0, 30);
      if (!name) return send(res, 400, { ok: false, error: '役職名を入れてください' });
      for (const k of ['weekday', 'weekend', 'holiday']) {
        if (!amountOk(r[k] === undefined ? 0 : r[k])) return send(res, 400, { ok: false, error: '役職「' + name + '」の時給は0円以上の整数で入力してください' });
      }
      next.push({ id: (r.id && payroll.roles.some((x) => x.id === r.id)) ? r.id : uid(), name,
        weekday: Math.floor(Number(r.weekday) || 0), weekend: Math.floor(Number(r.weekend) || 0),
        holiday: Math.floor(Number(r.holiday) || 0) });
    }
    payroll.roles = next;
    payroll.rolesInitialized = true; /* 全部消しても初期候補は復活しない */
    /* 消えた役職が付いていたスタッフは未設定に戻す */
    for (const [staffId, roleId] of Object.entries(payroll.staffRoles)) {
      if (!next.some((r) => r.id === roleId)) delete payroll.staffRoles[staffId];
    }
  }
  if (b.deleteRoleId) {
    payroll.roles = payroll.roles.filter((r) => r.id !== b.deleteRoleId);
    payroll.rolesInitialized = true;
    for (const [staffId, roleId] of Object.entries(payroll.staffRoles)) {
      if (roleId === b.deleteRoleId) delete payroll.staffRoles[staffId];
    }
  }
  if (b.staffRoles !== undefined) {
    if (!b.staffRoles || typeof b.staffRoles !== 'object' || Array.isArray(b.staffRoles)) {
      return send(res, 400, { ok: false, error: '役職の割当が不正です' });
    }
    const next = {};
    for (const [staffId, roleId] of Object.entries(b.staffRoles)) {
      if (!roleId) continue;
      if (!payroll.roles.some((r) => r.id === roleId)) return send(res, 400, { ok: false, error: '役職が見つかりません' });
      next[String(staffId).slice(0, 100)] = roleId;
    }
    payroll.staffRoles = next;
  }
  if (b.nightPremium !== undefined) {
    const percent = Number(b.nightPremium && b.nightPremium.percent);
    if (!Number.isFinite(percent) || percent < 0 || percent > 200) {
      return send(res, 400, { ok: false, error: '深夜割増の%は0〜200で入力してください' });
    }
    payroll.nightPremium = { enabled: !!(b.nightPremium && b.nightPremium.enabled === true), percent };
  }
  if (b.holidays !== undefined) {
    const clean = (arr) => [...new Set((Array.isArray(arr) ? arr : []).filter((d) => payrollValidDate(d)))].sort();
    payroll.holidays = { added: clean(b.holidays && b.holidays.added), removed: clean(b.holidays && b.holidays.removed) };
  }
  if (b.payday !== undefined) {
    const closingDay = Number(b.payday && b.payday.closingDay);
    const payDay = Number(b.payday && b.payday.payDay);
    const payMonthOffset = Number(b.payday && b.payday.payMonthOffset);
    if (!Number.isInteger(closingDay) || closingDay < 0 || closingDay > 28
      || !Number.isInteger(payDay) || payDay < 0 || payDay > 28
      || ![0, 1].includes(payMonthOffset)) {
      return send(res, 400, { ok: false, error: '締め日・支払日は月末（0）か1〜28日、支払いは当月か翌月で指定してください' });
    }
    payroll.payday = { closingDay, payDay, payMonthOffset };
  }
  saveDB();
  req.adminLogNote = '役職・時給表・祝日・深夜割増・給料日の設定を変更';
  send(res, 200, { ok: true, roles: payroll.roles, staffRoles: payroll.staffRoles,
    holidays: payroll.holidays, nightPremium: payroll.nightPremium, payday: payroll.payday });
});
route('POST', '/api/admin/payroll/shift', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b = await readBody(req);
  const payroll = ensurePayroll();
  let shift = b.id ? payroll.shifts.find((s) => s.id === b.id) : null;
  if (b.id && !shift) return send(res, 404, { ok: false, error: '勤務記録が見つかりません' });
  const staffId = String(b.staffId || (shift && shift.staffId) || '');
  const person = payrollPeople().find((p) => p.id === staffId);
  if (!person && !shift) return send(res, 400, { ok: false, error: 'スタッフを選んでください' });
  const date = String(b.date || (shift && shift.date) || '');
  if (!payrollValidDate(date)) return send(res, 400, { ok: false, error: '日付を入れてください' });
  const start = String(b.start !== undefined ? b.start : (shift ? shift.start : '') || '').trim();
  const end = String(b.end !== undefined ? b.end : (shift ? shift.end : '') || '').trim();
  if (!payrollValidTime(start)) return send(res, 400, { ok: false, error: '開始時刻を入れてください' });
  if (end && !payrollValidTime(end)) return send(res, 400, { ok: false, error: '終了時刻が不正です（勤務中のままなら空にしてください）' });
  const intField = (v, label, max) => {
    const n = v === '' || v === null || v === undefined ? 0 : Number(v);
    if (!Number.isInteger(n) || n < 0 || n > max) throw new Error(label + 'は0以上の整数で入力してください');
    return n;
  };
  let breakMinutes, allowance, deduction;
  try {
    breakMinutes = intField(b.breakMinutes !== undefined ? b.breakMinutes : (shift && shift.breakMinutes), '休憩分', 1440);
    allowance = intField(b.allowance !== undefined ? b.allowance : (shift && shift.allowance), '手当', 100000000);
    deduction = intField(b.deduction !== undefined ? b.deduction : (shift && shift.deduction), '控除', 100000000);
  } catch (e) { return send(res, 400, { ok: false, error: e.message }); }
  const now = new Date().toISOString();
  if (!shift) {
    shift = { id: uid(), staffId, staffName: person.name, date, start, end, breakMinutes, breaks: [],
      allowance, allowanceNote: '', deduction, deductionNote: '', note: '', source: 'manual',
      lastPunchAt: null, createdAt: now, updatedAt: now };
    payroll.shifts.push(shift);
  }
  shift.staffId = staffId;
  if (person) shift.staffName = person.name;
  shift.date = date; shift.start = start; shift.end = end; shift.breakMinutes = breakMinutes;
  shift.allowance = allowance; shift.deduction = deduction;
  if (b.allowanceNote !== undefined) shift.allowanceNote = String(b.allowanceNote || '').trim().slice(0, 100);
  if (b.deductionNote !== undefined) shift.deductionNote = String(b.deductionNote || '').trim().slice(0, 100);
  if (b.note !== undefined) shift.note = String(b.note || '').trim().slice(0, 200);
  if (!Array.isArray(shift.breaks)) shift.breaks = [];
  shift.updatedAt = now;
  saveDB();
  req.adminLogNote = '勤務記録' + (b.id ? 'を修正' : 'を追加') + '「' + shift.staffName + '」' + date;
  send(res, 200, { ok: true, shift: payrollShiftView(shift, payroll.rates[staffId]) });
});
route('POST', '/api/admin/payroll/shift/delete', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b = await readBody(req);
  const payroll = ensurePayroll();
  const idx = payroll.shifts.findIndex((s) => s.id === b.id);
  if (idx < 0) return send(res, 404, { ok: false, error: '勤務記録が見つかりません' });
  const [removed] = payroll.shifts.splice(idx, 1);
  saveDB();
  req.adminLogNote = '勤務記録を削除「' + (removed.staffName || '') + '」' + removed.date;
  send(res, 200, { ok: true, deleted: { id: removed.id } });
});
route('POST', '/api/admin/payroll/paid', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b = await readBody(req);
  const staffId = String(b.staffId || '');
  const month = String(b.month || '');
  if (!/^\d{4}-(0[1-9]|1[0-2])$/.test(month)) return send(res, 400, { ok: false, error: '月を指定してください' });
  if (!staffId) return send(res, 400, { ok: false, error: 'スタッフを指定してください' });
  const payroll = ensurePayroll();
  if (b.paid === true) payroll.paidMonths[staffId + ':' + month] = true;
  else delete payroll.paidMonths[staffId + ':' + month];
  saveDB();
  req.adminLogNote = '給料の支払い済み' + (b.paid === true ? 'にチェック' : 'チェックを外す') + '「' + payrollPersonName(staffId) + '」' + month;
  send(res, 200, { ok: true, staffId, month, paid: b.paid === true });
});
route('POST', '/api/admin/payroll/bonus', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b = await readBody(req);
  const payroll = ensurePayroll();
  let bonus = b.id ? payroll.bonuses.find((x) => x.id === b.id) : null;
  if (b.id && !bonus) return send(res, 404, { ok: false, error: 'ボーナスが見つかりません' });
  const staffId = String(b.staffId || (bonus && bonus.staffId) || '');
  const person = payrollPeople().find((p) => p.id === staffId);
  if (!person && !bonus) return send(res, 400, { ok: false, error: 'スタッフを選んでください' });
  const month = String(b.month || (bonus && bonus.month) || '');
  if (!/^\d{4}-(0[1-9]|1[0-2])$/.test(month)) return send(res, 400, { ok: false, error: '支給月を指定してください' });
  const amount = Number(b.amount !== undefined ? b.amount : (bonus && bonus.amount));
  if (!Number.isInteger(amount) || amount < 0 || amount > 100000000) {
    return send(res, 400, { ok: false, error: 'ボーナス金額は0円以上の整数で入力してください' });
  }
  const now = new Date().toISOString();
  if (!bonus) {
    bonus = { id: uid(), staffId, staffName: person.name, month, amount, note: '', createdAt: now, updatedAt: now };
    payroll.bonuses.push(bonus);
  }
  bonus.staffId = staffId;
  if (person) bonus.staffName = person.name;
  bonus.month = month; bonus.amount = amount;
  if (b.note !== undefined) bonus.note = String(b.note || '').trim().slice(0, 200);
  bonus.updatedAt = now;
  saveDB();
  req.adminLogNote = 'ボーナス' + (b.id ? 'を修正' : 'を登録') + '「' + bonus.staffName + '」' + month;
  send(res, 200, { ok: true, bonus });
});
route('POST', '/api/admin/payroll/bonus/delete', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b = await readBody(req);
  const payroll = ensurePayroll();
  const idx = payroll.bonuses.findIndex((x) => x.id === b.id);
  if (idx < 0) return send(res, 404, { ok: false, error: 'ボーナスが見つかりません' });
  const [removed] = payroll.bonuses.splice(idx, 1);
  saveDB();
  req.adminLogNote = 'ボーナスを削除「' + (removed.staffName || '') + '」' + removed.month;
  send(res, 200, { ok: true, deleted: { id: removed.id } });
});
route('POST', '/api/admin/payroll/bank-account', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b = await readBody(req);
  const staffId = String(b.staffId || '');
  if (!payrollPeople().some((p) => p.id === staffId)) return send(res, 404, { ok: false, error: 'スタッフが見つかりません' });
  const bank = String(b.bank || '').trim().slice(0, 50);
  const branch = String(b.branch || '').trim().slice(0, 50);
  const type = b.type === '当座' ? '当座' : '普通';
  const number = String(b.number || '').trim().slice(0, 20);
  const holder = String(b.holder || '').trim().slice(0, 50);
  if (number && !/^[0-9-]+$/.test(number)) return send(res, 400, { ok: false, error: '口座番号は数字とハイフンで入力してください' });
  const payroll = ensurePayroll();
  if (!bank && !branch && !number && !holder) delete payroll.bankAccounts[staffId];
  else payroll.bankAccounts[staffId] = { bank, branch, type, number, holder };
  saveDB();
  req.adminLogNote = '振込口座を保存「' + payrollPersonName(staffId) + '」'; /* 口座番号はログに残さない */
  send(res, 200, { ok: true, staffId, bankAccount: payroll.bankAccounts[staffId] || null });
});
/* ---- 打刻（専用画面のみ） ---- */
function payrollNowJst() {
  const parts = new Intl.DateTimeFormat('en-CA', { timeZone: 'Asia/Tokyo', year: 'numeric', month: '2-digit', day: '2-digit', hour: '2-digit', minute: '2-digit', hourCycle: 'h23' }).formatToParts(new Date());
  const get = (t) => (parts.find((x) => x.type === t) || {}).value || '';
  return { date: get('year') + '-' + get('month') + '-' + get('day'), time: get('hour') + ':' + get('minute') };
}
function payrollOpenShift(staffId) {
  const open = ensurePayroll().shifts.filter((s) => s.staffId === staffId && !s.end)
    .sort((a, b) => String(a.date + ' ' + a.start).localeCompare(String(b.date + ' ' + b.start)));
  return open.length ? open[open.length - 1] : null;
}
function payrollPunchState(staffId) {
  const shift = payrollOpenShift(staffId);
  if (!shift) return { state: 'off', shift: null, onBreak: false };
  const onBreak = Array.isArray(shift.breaks) && shift.breaks.length > 0 && !shift.breaks[shift.breaks.length - 1].end;
  return { state: onBreak ? 'on-break' : 'working', shift, onBreak };
}
const PAYROLL_ACTIONS = {
  'clock-in': '出勤する', 'clock-out': '退勤する', 'break-start': '休憩に入る', 'break-end': '休憩から戻る',
};
const PAYROLL_DONE_LABELS = {
  'clock-in': '出勤しました', 'clock-out': '退勤しました', 'break-start': '休憩に入りました', 'break-end': '休憩から戻りました',
};
function payrollAvailableActions(state) {
  if (state === 'off') return ['clock-in'];
  if (state === 'on-break') return ['break-end', 'clock-out'];
  return ['break-start', 'clock-out'];
}
function payrollStateLabel(state) {
  return state === 'off' ? '未出勤' : state === 'on-break' ? '休憩中' : '出勤中';
}
/* 直近の打刻が何だったか（60秒以内の同じ操作の二重実行判定用） */
function payrollLastPunchAction(staffId) {
  const shifts = ensurePayroll().shifts.filter((s) => s.staffId === staffId && s.lastPunchAt)
    .sort((a, b) => String(a.lastPunchAt).localeCompare(String(b.lastPunchAt)));
  const shift = shifts[shifts.length - 1];
  if (!shift) return null;
  const at = Date.parse(shift.lastPunchAt);
  if (!Number.isFinite(at)) return null;
  let action = null;
  if (!shift.end) {
    const onBreak = Array.isArray(shift.breaks) && shift.breaks.length > 0 && !shift.breaks[shift.breaks.length - 1].end;
    if (onBreak) action = 'break-start';
    else if (Array.isArray(shift.breaks) && shift.breaks.length > 0) action = 'break-end';
    else action = 'clock-in';
  } else action = 'clock-out';
  return { action, at, shift };
}
const payrollUndoByShift = new Map(); /* shiftId -> {action, at, staffId, surname, prev}。2分以内のその場取消用（メモリのみ） */
function payrollPunchResponse(target, extra) {
  const st = payrollPunchState(target.id);
  const now = payrollNowJst();
  const last = payrollLastPunchAction(target.id);
  return {
    ok: true, surname: target.surname || target.name, name: target.name,
    state: st.state, stateLabel: payrollStateLabel(st.state),
    actions: payrollAvailableActions(st.state).map((a) => ({ action: a, label: PAYROLL_ACTIONS[a] })),
    shiftId: st.shift ? st.shift.id : null,
    shiftStart: st.shift ? st.shift.start : '', shiftDate: st.shift ? st.shift.date : '',
    breakStart: st.onBreak ? st.shift.breaks[st.shift.breaks.length - 1].start : '',
    date: now.date, time: now.time,
    undoable: !!(last && Date.now() - last.at <= 2 * 60 * 1000 && payrollUndoByShift.has(last.shift.id)),
    undoShiftId: last ? last.shift.id : null,
    ...(extra || {}),
  };
}
route('POST', '/api/admin/payroll/punch', async (req, res) => {
  const current = adminActorOf(req);
  if (!current) {
    logAdminOperation(null, 'POST', '/api/admin/payroll/punch', 401, '打刻を拒否（管理ログインなし）');
    return send(res, 401, { ok: false, code: 'admin-login-required', error: '店員バーコードだけでは打刻できません。先に管理ログインしてください' });
  }
  req.adminActor = current;
  const b = await readBody(req);
  const identifier = 'punch:' + current.id;
  if (authRateLimited(req, res, 'payroll-punch', identifier)) return;
  const code = normalizeStaffBarcode(b.code);
  const target = code ? findStaffBarcodeTarget(code) : null;
  if (!target || (target.role === 'staff' && (target.staff.enabled === false || staffRetired(target.staff)))) {
    authFailRecord(req, 'payroll-punch', identifier);
    req.adminLogNote = '打刻を拒否（使えないバーコード）';
    return send(res, 403, { ok: false, code: 'staff-barcode-unusable', error: 'この店員バーコードは使えません（無効化・再発行・削除済みの可能性があります）' });
  }
  if (maintenanceState().enabled && target.role === 'staff') {
    req.adminLogNote = '打刻を拒否（メンテナンス中）';
    return send(res, 503, { ok: false, error: 'メンテナンス停止中は打刻できません。解除はオーナーが行います' });
  }
  authFailClear(req, 'payroll-punch', identifier);
  /* action なし＝本人特定＋状態＋選べる操作だけ返す（まだ打刻しない） */
  if (!b.action) return send(res, 200, payrollPunchResponse(target, { lookup: true }));
  const action = String(b.action);
  if (!PAYROLL_ACTIONS[action]) return send(res, 400, { ok: false, error: '打刻の種類が不正です' });
  const st = payrollPunchState(target.id);
  const available = payrollAvailableActions(st.state);
  if (!available.includes(action)) {
    /* 60秒以内の同じ操作の再実行は二重打刻にせず「打刻済みです」を返す */
    const last = payrollLastPunchAction(target.id);
    if (last && last.action === action && Date.now() - last.at <= 60 * 1000) {
      req.adminLogNote = '打刻の重複を防止「' + target.name + '」' + PAYROLL_DONE_LABELS[action];
      return send(res, 200, payrollPunchResponse(target, {
        duplicate: true, doneAction: action, message: '打刻済みです（' + PAYROLL_DONE_LABELS[action] + '）',
        shiftId: last.shift.id,
      }));
    }
    req.adminLogNote = '打刻を拒否（状態に合わない操作「' + target.name + '」' + action + '）';
    return send(res, 400, { ok: false, error: '今は「' + payrollStateLabel(st.state) + '」のため「' + PAYROLL_ACTIONS[action] + '」はできません。もう一度バーコードを読み取ってください' });
  }
  const payroll = ensurePayroll();
  const now = payrollNowJst();
  const nowIso = new Date().toISOString();
  let shift = st.shift;
  const prev = shift ? { end: shift.end || '', breakMinutes: shift.breakMinutes || 0,
    breaks: JSON.parse(JSON.stringify(shift.breaks || [])), lastPunchAt: shift.lastPunchAt || null } : null;
  const closeBreak = (sh) => {
    if (!Array.isArray(sh.breaks) || !sh.breaks.length) return;
    const lastBreak = sh.breaks[sh.breaks.length - 1];
    if (lastBreak.end) return;
    lastBreak.end = now.time;
    const bs = payrollTimeToMinutes(lastBreak.start), be0 = payrollTimeToMinutes(lastBreak.end);
    if (bs !== null && be0 !== null) {
      let be = be0; if (be < bs) be += 1440;
      sh.breakMinutes = Math.max(0, Math.floor(Number(sh.breakMinutes) || 0)) + (be - bs);
    }
  };
  if (action === 'clock-in') {
    shift = { id: uid(), staffId: target.id, staffName: target.name, date: now.date, start: now.time, end: '',
      breakMinutes: 0, breaks: [], allowance: 0, allowanceNote: '', deduction: 0, deductionNote: '',
      note: '', source: 'punch', lastPunchAt: nowIso, createdAt: nowIso, updatedAt: nowIso };
    payroll.shifts.push(shift);
  } else if (action === 'break-start') {
    if (!Array.isArray(shift.breaks)) shift.breaks = [];
    shift.breaks.push({ start: now.time, end: '' });
  } else if (action === 'break-end') {
    closeBreak(shift);
  } else if (action === 'clock-out') {
    closeBreak(shift); /* 休憩中なら休憩も終了してから退勤 */
    shift.end = now.time;
  }
  shift.lastPunchAt = nowIso;
  shift.updatedAt = nowIso;
  payrollUndoByShift.set(shift.id, { action, at: Date.now(), staffId: target.id, surname: target.surname || target.name, name: target.name, prev });
  for (const [k, v] of payrollUndoByShift) if (Date.now() - v.at > 10 * 60 * 1000) payrollUndoByShift.delete(k);
  saveDB();
  req.adminLogNote = '打刻「' + target.name + '」' + PAYROLL_DONE_LABELS[action] + ' ' + now.time;
  send(res, 200, payrollPunchResponse(target, {
    doneAction: action, message: PAYROLL_DONE_LABELS[action], shiftId: shift.id, undoable: true, undoShiftId: shift.id,
  }));
});
route('POST', '/api/admin/payroll/punch/undo', async (req, res) => {
  const current = adminActorOf(req);
  if (!current) return send(res, 401, { ok: false, code: 'admin-login-required', error: '管理ログインが必要です' });
  req.adminActor = current;
  const b = await readBody(req);
  const shiftId = String(b.shiftId || '');
  const undo = payrollUndoByShift.get(shiftId);
  if (!undo || Date.now() - undo.at > 2 * 60 * 1000) {
    payrollUndoByShift.delete(shiftId);
    return send(res, 400, { ok: false, error: '取り消せるのは打刻から2分以内だけです。過ぎた場合はオーナーが勤務記録を手で直してください' });
  }
  const payroll = ensurePayroll();
  const idx = payroll.shifts.findIndex((s) => s.id === shiftId);
  if (idx < 0) { payrollUndoByShift.delete(shiftId); return send(res, 404, { ok: false, error: '勤務記録が見つかりません' }); }
  if (undo.action === 'clock-in') {
    payroll.shifts.splice(idx, 1); /* 出勤取消＝勤務記録を消す */
  } else {
    const shift = payroll.shifts[idx];
    shift.end = undo.prev.end;
    shift.breakMinutes = undo.prev.breakMinutes;
    shift.breaks = undo.prev.breaks;
    shift.lastPunchAt = undo.prev.lastPunchAt;
    shift.updatedAt = new Date().toISOString();
  }
  payrollUndoByShift.delete(shiftId);
  saveDB();
  req.adminLogNote = '打刻を取り消し「' + undo.name + '」' + PAYROLL_DONE_LABELS[undo.action];
  const target = { id: undo.staffId, name: undo.name, surname: undo.surname };
  send(res, 200, payrollPunchResponse(target, { undone: true, message: '取り消しました', undoable: false }));
});
/* ---- シフト管理（予定） ---- */
function shiftScheduleView(e) {
  return { id: e.id, staffId: e.staffId, staffName: e.staffName || payrollPersonName(e.staffId),
    date: e.date, start: e.start || '', end: e.end || '',
    breakMinutes: Math.max(0, Math.floor(Number(e.breakMinutes) || 0)),
    type: e.type === 'off' ? 'off' : 'work', note: e.note || '',
    createdAt: e.createdAt || null, updatedAt: e.updatedAt || null };
}
/* 予定と打刻実績の差。実績は時刻だけ（給料額・時給は含めない） */
function shiftScheduleMonthData(month) {
  const entries = ensureShiftSchedule().filter((e) => String(e.date || '').slice(0, 7) === month)
    .map(shiftScheduleView)
    .sort((a, b) => String(a.date).localeCompare(String(b.date))
      || String(a.start || '99:99').localeCompare(String(b.start || '99:99'))
      || String(a.staffName).localeCompare(String(b.staffName), 'ja'));
  const actuals = ensurePayroll().shifts.filter((s) => String(s.date || '').slice(0, 7) === month)
    .map((s) => ({ id: s.id, staffId: s.staffId, staffName: s.staffName || payrollPersonName(s.staffId),
      date: s.date, start: s.start || '', end: s.end || '',
      breakMinutes: Math.max(0, Math.floor(Number(s.breakMinutes) || 0)),
      working: !s.end,
      onBreak: !s.end && Array.isArray(s.breaks) && s.breaks.length > 0 && !s.breaks[s.breaks.length - 1].end }))
    .sort((a, b) => String(a.date).localeCompare(String(b.date)) || String(a.start).localeCompare(String(b.start)));
  const comparisons = entries.filter((e) => e.type === 'work').map((e) => {
    const mine = actuals.filter((a) => a.staffId === e.staffId && a.date === e.date);
    if (!mine.length) return { entryId: e.id, staffId: e.staffId, date: e.date, status: 'no-actual',
      actualStart: '', actualEnd: '', lateMinutes: null, endDiffMinutes: null };
    const actualStart = mine.map((a) => a.start).filter(Boolean).sort()[0] || '';
    const working = mine.some((a) => a.working);
    const actualEnd = working ? '' : (mine.map((a) => a.end).filter(Boolean).sort().slice(-1)[0] || '');
    const schedStart = payrollTimeToMinutes(e.start), actStart = payrollTimeToMinutes(actualStart);
    let lateMinutes = (schedStart !== null && actStart !== null) ? actStart - schedStart : null;
    if (lateMinutes !== null && lateMinutes < -720) lateMinutes += 1440;
    if (lateMinutes !== null && lateMinutes > 720) lateMinutes -= 1440;
    let endDiffMinutes = null;
    const schedEnd0 = payrollTimeToMinutes(e.end), actEnd0 = payrollTimeToMinutes(actualEnd);
    if (schedEnd0 !== null && actEnd0 !== null) {
      let schedEnd = schedEnd0; if (schedStart !== null && schedEnd < schedStart) schedEnd += 1440;
      let actEnd = actEnd0; if (actStart !== null && actEnd < actStart) actEnd += 1440;
      endDiffMinutes = actEnd - schedEnd; /* 正＝残業、負＝早上がり */
    }
    return { entryId: e.id, staffId: e.staffId, date: e.date,
      status: working ? 'working' : (lateMinutes !== null && lateMinutes > 0 ? 'late' : 'ok'),
      actualStart, actualEnd, lateMinutes, endDiffMinutes };
  });
  const unscheduledActuals = actuals.filter((a) => !entries.some((e) => e.type === 'work' && e.staffId === a.staffId && e.date === a.date));
  return { month, staff: payrollPeople(), entries, actuals, comparisons, unscheduledActuals };
}
function shiftScheduleCopyText(month) {
  const data = shiftScheduleMonthData(month);
  const lines = [month + ' シフト表（予定と打刻実績）'];
  const dates = [...new Set([...data.entries.map((e) => e.date), ...data.actuals.map((a) => a.date)])].sort();
  if (!dates.length) lines.push('予定も実績もありません');
  for (const date of dates) {
    const wd = '日月火水木金土'[new Date(date + 'T00:00:00Z').getUTCDay()];
    lines.push('', date + '（' + wd + '）');
    for (const e of data.entries.filter((x) => x.date === date)) {
      if (e.type === 'off') { lines.push('　' + e.staffName + ' 希望休' + (e.note ? '（' + e.note + '）' : '')); continue; }
      const cmp = data.comparisons.find((c) => c.entryId === e.id);
      let diff = '';
      if (cmp) {
        if (cmp.status === 'no-actual') diff = '／実績なし（欠勤・未打刻）';
        else {
          diff = '／実績 ' + cmp.actualStart + '〜' + (cmp.actualEnd || '勤務中');
          if (cmp.lateMinutes !== null && cmp.lateMinutes > 0) diff += ' 遅刻' + cmp.lateMinutes + '分';
          if (cmp.endDiffMinutes !== null && cmp.endDiffMinutes > 0) diff += ' 残業' + cmp.endDiffMinutes + '分';
          if (cmp.endDiffMinutes !== null && cmp.endDiffMinutes < 0) diff += ' 早上がり' + (-cmp.endDiffMinutes) + '分';
        }
      }
      lines.push('　' + e.staffName + ' ' + e.start + '〜' + e.end + ' 休憩' + e.breakMinutes + '分'
        + (e.note ? '（' + e.note + '）' : '') + diff);
    }
    for (const a of data.unscheduledActuals.filter((x) => x.date === date)) {
      lines.push('　' + a.staffName + ' 予定なし出勤 ' + a.start + '〜' + (a.end || '勤務中') + ' 休憩' + a.breakMinutes + '分');
    }
  }
  return lines.join('\n');
}
route('GET', '/api/admin/shift-schedule', async (req, res) => {
  if (!needAdmin(req, res)) return; /* ログイン済み全員可（給料額・時給は含めない） */
  const month = payrollMonthOf(new URL(req.url, 'http://localhost').searchParams.get('month'));
  send(res, 200, { ok: true, ...shiftScheduleMonthData(month) });
});
route('GET', '/api/admin/shift-schedule/copy', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const month = payrollMonthOf(new URL(req.url, 'http://localhost').searchParams.get('month'));
  send(res, 200, { ok: true, month, text: shiftScheduleCopyText(month) });
});
route('POST', '/api/admin/shift-schedule', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const actor = req.adminActor;
  const b = await readBody(req);
  const list = ensureShiftSchedule();
  let entry = b.id ? list.find((e) => e.id === b.id) : null;
  if (b.id && !entry) return send(res, 404, { ok: false, error: 'シフト予定が見つかりません' });
  const staffId = String(b.staffId || (entry && entry.staffId) || '');
  const type = b.type === 'off' ? 'off' : 'work';
  /* スタッフは自分の希望休とメモだけ。他人の分・勤務予定は403 */
  if (actor.role !== 'owner') {
    if (staffId !== actor.id || type !== 'off' || (entry && (entry.staffId !== actor.id || entry.type !== 'off'))) {
      return send(res, 403, { ok: false, error: 'スタッフが入れられるのは自分の希望休だけです（勤務予定はオーナーが入れます）' });
    }
  }
  const person = payrollPeople().find((p) => p.id === staffId);
  if (!person && !entry) return send(res, 400, { ok: false, error: 'スタッフを選んでください' });
  const date = String(b.date || (entry && entry.date) || '');
  if (!payrollValidDate(date)) return send(res, 400, { ok: false, error: '日付を入れてください' });
  const start = String(b.start !== undefined ? b.start : (entry ? entry.start : '') || '').trim();
  const end = String(b.end !== undefined ? b.end : (entry ? entry.end : '') || '').trim();
  if (type === 'work' && (!payrollValidTime(start) || !payrollValidTime(end))) {
    return send(res, 400, { ok: false, error: '勤務予定は開始・終了時刻を入れてください' });
  }
  if ((start && !payrollValidTime(start)) || (end && !payrollValidTime(end))) {
    return send(res, 400, { ok: false, error: '時刻が不正です' });
  }
  const breakMinutes = b.breakMinutes === '' || b.breakMinutes === null || b.breakMinutes === undefined
    ? (entry ? Math.max(0, Math.floor(Number(entry.breakMinutes) || 0)) : 0) : Number(b.breakMinutes);
  if (!Number.isInteger(breakMinutes) || breakMinutes < 0 || breakMinutes > 1440) {
    return send(res, 400, { ok: false, error: '休憩分は0以上の整数で入力してください' });
  }
  const now = new Date().toISOString();
  if (!entry) {
    entry = { id: uid(), staffId, staffName: person.name, date, start: '', end: '', breakMinutes: 0,
      type, note: '', createdAt: now, updatedAt: now };
    list.push(entry);
  }
  entry.staffId = staffId;
  if (person) entry.staffName = person.name;
  entry.date = date; entry.type = type;
  entry.start = type === 'off' ? start : start;
  entry.end = type === 'off' ? end : end;
  entry.breakMinutes = breakMinutes;
  if (b.note !== undefined) entry.note = String(b.note || '').trim().slice(0, 200);
  entry.updatedAt = now;
  saveDB();
  req.adminLogNote = 'シフト予定' + (b.id ? 'を修正' : 'を追加') + '「' + entry.staffName + '」' + date + (type === 'off' ? ' 希望休' : ' ' + start + '〜' + end);
  send(res, 200, { ok: true, entry: shiftScheduleView(entry) });
});
route('POST', '/api/admin/shift-schedule/delete', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const actor = req.adminActor;
  const b = await readBody(req);
  const list = ensureShiftSchedule();
  const idx = list.findIndex((e) => e.id === b.id);
  if (idx < 0) return send(res, 404, { ok: false, error: 'シフト予定が見つかりません' });
  const entry = list[idx];
  if (actor.role !== 'owner' && (entry.staffId !== actor.id || entry.type !== 'off')) {
    return send(res, 403, { ok: false, error: 'スタッフが消せるのは自分の希望休だけです' });
  }
  list.splice(idx, 1);
  saveDB();
  req.adminLogNote = 'シフト予定を削除「' + (entry.staffName || '') + '」' + entry.date;
  send(res, 200, { ok: true, deleted: { id: entry.id } });
});

/* パスワード変更：管理ログイン＋現在のパスワード再確認が必須 */
route('POST', '/api/admin/change-password', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  if (!verifyPassword(b.currentPassword || '', db.settings.adminPassHash)) return send(res, 401, { ok: false, error: '現在のパスワードが違います' });
  if (!b.newPassword || String(b.newPassword).length < 8) return send(res, 400, { ok: false, error: '新しいパスワードは8文字以上で設定してください' });
  db.settings.adminPassHash = hashPassword(b.newPassword); saveDB();
  send(res, 200, { ok: true });
});
/* 譲渡用リセット：管理ログイン＋現在のパスワード再入力でのみ実行可能。
   管理パスワードと店舗情報を初期化し、買い手が初回設定できる状態に戻す。
   wipeData=true の場合は商品・注文・会員・アップロード画像も全消去する。 */
route('POST', '/api/admin/transfer-reset', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  if (!verifyPassword(b.currentPassword || '', db.settings.adminPassHash)) return send(res, 401, { ok: false, error: '現在のパスワードが違います' });
  const wipe = b.wipeData === true;
  db.settings.adminPassHash = null; db.settings.ownerBarcodeCode = null; db.settings.ownerBarcodeIssuedAt = null; db.settings.staffBarcodePasswordRequired = false; db.staffAccounts = []; if (db.settings) db.settings.maintenance = { enabled: false, message: '', since: null }; db.adminOperationLog = []; db.adminKnownDevices = []; db.adminDeviceAlerts = [];
  // Stripe のキーは所有者が変わるため、データ保持モードでも必ず消去する（次の所有者に残さない）
  db.settings.stripeSecretKey = '';
 resetEmailSettings(); // メール通知のAPIキー・設定・送信ログも所有者に紐付くため必ず消去する
  // Stripe Terminal の登録（リーダー・所在地）も所有者に紐付くため必ず消去する
  db.settings.stripeTerminalEnabled = false;
  db.settings.stripeTerminalReaderId = '';
  db.settings.stripeTerminalLocationId = '';
  // §186 Square のトークン・店舗・端末登録も所有者に紐付くため必ず消去し、決済方法はStripeに戻す
  db.settings.paymentProvider = 'stripe';
  db.settings.squareAccessToken = '';
  db.settings.squareLocationId = '';
  db.settings.squareEnvironment = 'production';
  db.settings.squarePaymentsEnabled = true;
  db.settings.squareTerminalEnabled = false;
  db.settings.squareTerminalDeviceId = '';
  deleteUploadFile(db.settings.shopIcon); db.settings.shopIcon = ''; deleteUploadFile(db.settings.shopIconSquare); db.settings.shopIconSquare = ''; deleteUploadFile(db.settings.shopIconSquareAdmin); db.settings.shopIconSquareAdmin = '';
  db.settings.shopName = 'カードショップ';
  db.settings.address = ''; db.settings.hours = ''; db.settings.legal = '';
  db.settings.phone = ''; db.settings.invoiceNumber = '';
  db.settings.shipFrom = '兵庫県'; db.settings.originPrefecture = '兵庫県';
  db.settings.freeShippingThreshold = 0;
  db.settings.smallDeliveryTotalQtyThreshold = 0; // 合計点数の小型配送しきい値も初期値（なし）に戻す
  db.settings.sizeUpEnabled = true; // 合算サイズアップも初期値（有効）に戻す
  db.settings.unpaidOrderExpiryHours = 48; // 未払い注文の支払い期限も初期値（48時間）に戻す
  db.settings.stripeFeeRatePercent = 3.6; // 純売上集計の概算手数料率も初期値に戻す
  db.settings.stockRuleV2Migrated = true; // 在庫ルール移行は済んだものとして扱う（リセット後に旧方式の在庫戻しをしない）
  db.settings.compactDeliveryMethodMigrated = true; // 宅急便コンパクトは初期プリセット／保持設定側で扱い、移行で再追加しない
  db.settings.deliveryDescriptionMigrated = true; // 配送方法の説明文は初期プリセット／保持設定側で扱い、移行で再投入しない
  db.settings.teigai250Migrated = true; db.settings.teigai250MigratedV2 = true; // 定形外郵便250円は初期プリセット／保持設定側で扱い、移行で再上書き・再追加しない
  db.settings.autoCancelThreadsCompletedMigrated = true; // 強制キャンセル注文のメッセージ完了移行も済んだものとして扱う（再オープン分を完了へ戻さない）
  db.settings.thankYouMessage = DEFAULT_THANK_YOU_MESSAGE; // お礼メッセージも初期文に戻す
  db.settings.packingNotice = DEFAULT_PACKING_NOTICE; // 梱包についてのお知らせも初期文に戻す
  db.settings.headerDisplay = 'logo'; // ヘッダー表示も初期値（ロゴのみ）に戻す（複製用リセットでは設定として残す）
  db.settings.rankingEnabled = true; // ランキング表示も初期値（有効）に戻す（会員の非表示設定は会員ごと消える／データ保持時はそのまま）
  db.settings.deliveryTimeSlotEnabled = true; // 配送希望時間帯の受付も初期値（有効）に戻す（過去注文の希望は注文データに残る）
  db.settings.receiptStoreCopyEnabled = true; // 領収書の店用控えも初期値（有効＝2枚）に戻す
  db.settings.registerReceiptStoreCopyEnabled = false; // 店頭レシートの店用控えも初期値（無効＝1枚）に戻す
  db.settings.registerReceiptDisplay = 'logo'; // §211 店頭レシート上部の表示も初期値（ロゴだけ）に戻す
  db.settings.registerHandlerBarcodeRequired = true; // §218 会計時の店員バーコードも初期値（必須）に戻す
  db.settings.ownerDisplayName = ''; db.settings.ownerSurname = ''; db.settings.ownerGivenName = ''; // §218 オーナーの名前も消す（次の所有者の名前が残らない）
  // 配送方法ごとの梱包料金も初期値（小型50円・大型160円・無料0円）に戻す
  // （商品ごとの梱包料金は、商品が残るデータ保持モードではそのまま。全消去では商品ごと消える）
  if (Array.isArray(db.settings.deliveryMethods)) {
    for (const d of db.settings.deliveryMethods) if (d && typeof d === 'object') { d.packingFee = defaultPackingFeeForMethod(d); d.sizeTable = null; }
  }
  db.settings.taxMode = 'incl'; // 価格表示もデフォルト（消費税込み）に戻す
  // ポイント設定も店舗ポリシーとして初期値に戻す（データ保持時は残高・履歴はそのまま残る）
  db.settings.pointsEnabled = true; db.settings.pointEarnAmount = 300; db.settings.pointEarnPoints = 1;
  db.settings.pointEarnRate300Migrated = true; // 初期値300円へ戻した後は移行で上書きしない
  db.settings.onlinePointsEarnEnabled = true; db.settings.onlinePointsRedeemEnabled = true;
  db.settings.pointRedeemMin = 1; db.settings.pointRedeemMaxPercent = 100;
  for (const t of normalizeRankTiers(db.rankTiers)) deleteUploadFile(t.icon); // ランクアイコン画像も消去する
  db.rankTiers = defaultRankTiers(); // 会員ランク設定も初期値に戻す（商品ごとの制限はデータ保持時はそのまま）
  // CloudPRNT のトークンは所有者に紐付く秘密のため、データ保持モードでも必ず無効化・消去する。
  // 印刷ジョブ（レシート・ラベルの内容を含む）も次の所有者に残さない
  db.settings.cloudPrnt = defaultCloudPrntSettings();
  db.settings.cashRegister = { denominationPromptOnCashSale: false }; // 金種入力も初期値（OFF）に戻す
  db.cashEntries = []; // レジ現金の記録は店舗固有のため消去
  db.printJobs = []; // 印刷ジョブ本体（レシート・ラベルの内容を含む）も必ず消去する（連番だけ戻すと内容が残る）
  resetLinkSettings(); // サイト連携の秘密・キューも必ず消去する
  db.settings.printJobSeq = 0;
  db.labelHistory = []; // ラベル印刷記録の履歴も次の所有者に残さない
  db.markdownHistory = []; // 一括値下げの取り消し用履歴も次の所有者に残さない
  db.settings.label72295 = { offsetX: 0, offsetY: 0, start: 1 }; // ラベル調整も初期値に戻す
  for (const p of (db.products||[])) { p.storageLocation=''; p.storageCase=''; p.storageShelfId=''; p.storageCaseId=''; } /* §197・§198 譲渡リセットで保管場所も消す */
  db.shelves=[]; if(db.settings){db.settings.shelfBarcodeSeq=0;db.settings.caseBarcodeSeq=0;} /* §198 棚・ケース登録（専用区分・メモ含む）も消す */
  db.payroll={rates:{},shifts:[],paidMonths:{}}; db.shiftSchedule=[]; /* 給料管理・シフト予定はデータ保持モードでも必ず消す */
  db.tradeShops=[]; /* §196改良 譲渡リセットで取引先の店の登録も消す */
  for (const r of (db.inventoryRecords||[])) delete r.checkState; /* §197 棚卸しチェック状態も消す */
  if (wipe) {
    db.products = []; db.orders = []; db.members = []; db.inventoryRecords = []; db.tradeSales = []; db.tradeShops = []; db.shelves = []; /* §195・§196・§198 譲渡リセットで棚卸し・取引先販売・店登録・棚登録も消す */ db.pointLedger = []; db.linkActivity = []; db.linkStockMirror = [];
    db.inquiries = []; db.settings.inquirySeq = 0; // お問い合わせ・メッセージも全消去（データ保持モードでは店舗の記録として残る）
    db.additionalCharges = []; db.settings.additionalChargeSeq = 0; // 追加請求も全消去（データ保持モードでは店舗の記録として残る）
    db.auctions = []; db.lotteries = []; db.notices = []; // 抽選・応募も全消去（複製先に引き継がない）
    db.coupons = []; db.couponUsages = []; db.settings.couponBarcodeSeq = 0; // クーポンも全消去（§163）
    db.lotteryCampaigns = []; db.lotteryDraws = []; db.lotteryTickets = []; db.lotteryTickets = []; db.settings.lotteryPrizeSeq = 0; // 店頭抽選も全消去（§164・§165）
    db.settings.orderSeq = 0;
    db.settings.memberSeq = 0; // 会員を全消去したときだけ連番も初期化（データ保持時は番号・連番とも保持）
    db.settings.productBarcodeSeq = 0; // 商品を全消去したときだけ連番も初期化（データ保持時はバーコード・連番とも保持）
    db.settings.deliveryMethods = defaultDeliveryMethods();
    db.sessions = [];
    // レシート保管（仕入・備品・送料）は全消去モードでのみ消す（データ保持モードでは店舗の記録として残す）
    db.purchaseReceipts = [];
    for (const f of fs.readdirSync(UPLOAD_DIR)) { try { fs.unlinkSync(path.join(UPLOAD_DIR, f)); } catch {} }
    try { for (const f of fs.readdirSync(RECEIPT_DIR)) { try { fs.unlinkSync(path.join(RECEIPT_DIR, f)); } catch {} } } catch {}
  } else {
    db.sessions = db.sessions.filter((s) => s.kind !== 'admin');
  }
  saveNow();
  send(res, 200, { ok: true, wiped: wipe });
});
/* 複製用リセット（設定を残して個人・店舗データを消去）：管理ログイン＋現在の
   パスワード再入力でのみ実行可能。譲渡用リセットと違い、配送方法・送料表・
   サイズ別表・梱包料金・送料無料しきい値・合算サイズアップ・発送元都道府県・
   配送希望時間帯・ランク設定（アイコン画像含む）・ポイント設定・税表示・
   ランキング表示・お礼／梱包メッセージ・メール通知のイベント別ON/OFFと
   会員登録メール認証ON/OFF・ラベル72295調整などの「設定」は残し、商品・注文・
   レシート・メッセージ・抽選・オークション・お知らせ・追加請求・印刷ジョブ・
   各種履歴／ログ・仮登録・セッションと、店舗名・住所・特商法表示・インボイス
   番号・店舗アイコン・Stripe／Squareキー・Terminal登録・ResendのAPIキー／送信元／
   店舗宛て通知先／サイトURL・連携の相手URL／トークン／キュー／SSO／会員連携
   （OFFに戻す）・CloudPRNT登録／トークン、管理パスワードを消去する。
   利用規約は固定文（保存設定なし）のためそのまま。商品カテゴリは保存設定が
   無く商品から導出されるため、商品消去と一緒に無くなる。
   inheritMembers=true のときだけ会員アカウント（氏名・メール・電話・住所・
   ニックネーム・パスワードハッシュ・会員番号・退会状態）を残し、ポイントは
   残高だけ「繰越」1件に置き換える（注文・メッセージ・ポイント履歴は消える）。
   ランク実績は消去前に memberRankStats（既存のランク繰越＋支払い済み・
   キャンセル以外の注文の件数と税込合計＋支払い済み追加請求の金額＋連携実績）
   でスナップショットし、member.rankCarryCount / rankCarryAmount に保存する
   ため、注文が消えても現在のランクが維持され、繰り返し実行しても累積する
   （履歴消去後の実績＝繰越だけなので二重計上にならない）。会員を引き継ぐ
   場合は会員番号の連番だけ戻さない（番号の再利用防止）。それ以外の連番は
   すべて0に戻す。inheritMembers=false では会員ごと消えるため繰越も残らない */
route('POST', '/api/admin/clone-reset', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  if (!verifyPassword(b.currentPassword || '', db.settings.adminPassHash)) return send(res, 401, { ok: false, error: '現在のパスワードが違います' });
  if (b.inheritMembers !== undefined && typeof b.inheritMembers !== 'boolean') {
    return send(res, 400, { ok: false, error: '会員引き継ぎの指定が不正です' });
  }
  const inheritMembers = b.inheritMembers === true;
  const s = db.settings;
  // 残す設定を先に確定する（ランクは正規化した形で残し、アイコン画像は消さない）
  const keptRankTiers = normalizeRankTiers(db.rankTiers);
  const keptIconFiles = new Set(keptRankTiers.map((t) => t.icon).filter(Boolean).map((u) => path.basename(u)));
  const prevEmail = normalizeEmailSettings();
  const keptEmail = {
    enabled: prevEmail.enabled, // 通知の有効／無効とイベント別ON/OFFは設定として残す
    apiKey: '', fromName: '', fromAddress: '', adminEmail: '', siteUrl: '', // キー・送信元・店舗宛て・URLは消去
    events: { ...prevEmail.events },
  };
  const prevLink = ensureLink();
  const keptLink = {
    ...defaultLinkSettings(), // 相手URL・トークン・在庫／会員連携ON/OFF・同期状態は消去（連携OFF）
    markupPercent: prevLink.markupPercent, // 推奨価格の倍率だけ設定として残す
    buybackPointEarnAmount: prevLink.buybackPointEarnAmount,
    buybackPointEarnPoints: prevLink.buybackPointEarnPoints,
  };
  // 会員を引き継ぐ場合は残高とランク実績を先に計算する（台帳・注文・追加請求・
  // 連携実績・連携設定を消す前に。残高はメール一致の孤立台帳分も含む。
  // ランク実績は既存の繰越を含む現在の総実績で、そのまま新しい繰越になる）
  const memberBalances = inheritMembers
    ? db.members.map((m) => ({ member: m, balance: pointBalanceOf(m.id), rank: memberRankStats(m.id) })) : [];
  const cleared = {
    products: db.products.length, orders: db.orders.length,
    purchaseReceipts: Array.isArray(db.purchaseReceipts) ? db.purchaseReceipts.length : 0,
    inquiries: Array.isArray(db.inquiries) ? db.inquiries.length : 0,
    lotteries: Array.isArray(db.lotteries) ? db.lotteries.length : 0,
    auctions: db.auctions.length, notices: db.notices.length,
    additionalCharges: Array.isArray(db.additionalCharges) ? db.additionalCharges.length : 0,
    printJobs: Array.isArray(db.printJobs) ? db.printJobs.length : 0,
    members: inheritMembers ? 0 : db.members.length,
  };
  /* --- 店舗・秘密情報の消去（設定は触らない） --- */
  s.adminPassHash = null; s.ownerBarcodeCode = null; s.ownerBarcodeIssuedAt = null; s.staffBarcodePasswordRequired = false; s.ownerDisplayName = ''; s.ownerSurname = ''; s.ownerGivenName = ''; /* §218 オーナーの名前は消す（会計時の店員バーコード必須の設定は店舗設定として残す） */ db.staffAccounts = []; if (db.settings) db.settings.maintenance = { enabled: false, message: '', since: null }; db.adminOperationLog = []; db.adminKnownDevices = []; db.adminDeviceAlerts = []; // 次に開いた方が新しい管理パスワードを設定する（譲渡用リセットと同じ）
  s.stripeSecretKey = '';
  s.stripeTerminalEnabled = false; s.stripeTerminalReaderId = ''; s.stripeTerminalLocationId = '';
  s.paymentProvider = 'stripe'; s.squareAccessToken = ''; s.squareLocationId = '';
  s.squareEnvironment = 'production'; s.squarePaymentsEnabled = true;
  s.squareTerminalEnabled = false; s.squareTerminalDeviceId = '';
  s.cloudPrnt = defaultCloudPrntSettings();
  ensureCashRegister(); db.cashEntries = []; // レジ現金の記録は消去（金種入力のON/OFF設定だけ残す）
  s.email = keptEmail; db.emailLog = []; emailQueue.length = 0;
  // emailVerifyOnRegister は設定として残す（譲渡用リセットと違い初期値へ戻さない）
  s.link = keptLink;
  db.linkOutbox = []; db.linkInboxIds = []; db.linkSentIds = [];
  db.linkActivity = []; db.linkStockMirror = []; db.linkSsoTokens = [];
  deleteUploadFile(s.shopIcon); s.shopIcon = ''; deleteUploadFile(s.shopIconSquare); s.shopIconSquare = ''; deleteUploadFile(s.shopIconSquareAdmin); s.shopIconSquareAdmin = '';
  s.shopName = 'カードショップ';
  s.address = ''; s.hours = ''; s.legal = ''; s.phone = ''; s.invoiceNumber = '';
  // 発送元都道府県は設定として残す。発送元住所（詳細が入っている場合がある）は都道府県だけに戻す
  if (!PREFECTURES.includes(s.originPrefecture)) s.originPrefecture = '兵庫県';
  s.shipFrom = s.originPrefecture;
  s.stockRuleV2Migrated = true;
  s.compactDeliveryMethodMigrated = true; // 残した配送方法を移行で上書き・再追加しない
  s.deliveryDescriptionMigrated = true; // 残した配送方法の説明文を移行で上書き・再投入しない
  s.teigai250Migrated = true; s.teigai250MigratedV2 = true; // 残した定形外郵便の設定を移行で上書き・再追加しない
  s.autoCancelThreadsCompletedMigrated = true;
  s.pointEarnRate300Migrated = true; // 残したポイント付与レートを移行で上書きしない
  db.rankTiers = keptRankTiers;
  /* --- 個人・店舗データの消去 --- */
  db.products = []; db.orders = []; db.purchaseReceipts = []; db.inventoryRecords = []; db.tradeSales = []; db.tradeShops = []; db.shelves = []; /* §195・§196・§198 譲渡リセットで棚卸し・取引先販売・店登録・棚登録も消す */ db.payroll = { rates: {}, shifts: [], paidMonths: {} }; db.shiftSchedule = []; /* 給料管理・シフト予定も消す */ db.inquiries = [];
  db.lotteries = []; db.auctions = []; db.notices = []; db.additionalCharges = [];
  db.coupons = []; db.couponUsages = []; // クーポンは店舗固有のため複製先に引き継がない（§163）
  db.printJobs = []; db.labelHistory = []; db.markdownHistory = [];
  db.pendingRegistrations = []; db.sessions = []; // 管理・会員セッションとも全て無効化
  if (inheritMembers) {
    const now = new Date().toISOString();
    const carryover = [];
    for (const { member, balance, rank } of memberBalances) {
      // 連携由来の同期マーカーは消す（連携先が変わるため。パスワードハッシュ自体は残す）
      delete member.linkSyncHash; delete member.linkUpdatedAt; delete member.linkCreated;
      // ランク実績を繰越として保存する（残高0でもランクは維持する）
      member.rankCarryCount = rank.count;
      member.rankCarryAmount = rank.amount;
      if (balance === 0) continue;
      carryover.push({
        id: uid(), memberId: member.id, memberNumber: member.memberNumber || '', type: 'adjust',
        points: balance, purchaseAmount: null, earnAmount: null, earnPoints: null,
        memo: '複製用リセットによる残高繰越', balanceAfter: balance, createdAt: now, email: member.email || '',
      });
    }
    db.pointLedger = carryover; // 履歴は消し、残高だけ繰越1件で残す
  } else {
    db.members = []; db.pointLedger = [];
  }
  /* --- 連番のリセット（会員を引き継ぐときだけ会員番号の連番は戻さない） --- */
  s.orderSeq = 0; s.productBarcodeSeq = 0; s.inquirySeq = 0; s.couponBarcodeSeq = 0; s.lotteryPrizeSeq = 0; s.shelfBarcodeSeq = 0; s.caseBarcodeSeq = 0; /* §198 */
  db.lotteryCampaigns = []; db.lotteryDraws = [];
  s.additionalChargeSeq = 0; s.printJobSeq = 0;
  if (!inheritMembers) s.memberSeq = 0;
  /* --- 画像ファイル：ランクアイコン以外は全て消す（商品・店舗アイコン・孤立画像含む） --- */
  try {
    for (const f of fs.readdirSync(UPLOAD_DIR)) {
      if (keptIconFiles.has(f)) continue;
      try { fs.unlinkSync(path.join(UPLOAD_DIR, f)); } catch {}
    }
  } catch {}
  try { for (const f of fs.readdirSync(RECEIPT_DIR)) { try { fs.unlinkSync(path.join(RECEIPT_DIR, f)); } catch {} } } catch {}
  saveNow();
  send(res, 200, { ok: true, inheritMembers, keptMembers: inheritMembers ? db.members.length : 0, cleared });
});
/* ---- データの選択削除（店舗管理のみ） ----
   譲渡用リセット（全消去）とは別に、選んだカテゴリだけを消す。会員や送料設定を
   残したまま売り切れ商品・完了注文・レシート等だけ整理するための機能。
   安全策は譲渡用リセットと同等以上：管理ログイン＋現在のパスワード再入力が必須で、
   画面側では件数付きチェックボックス＋選択内容の確認ダイアログを挟む。
   サーバー側でカテゴリキーを検証し、未知のキーは何も消さずに拒否する。
   絶対に触らないもの：送料・配送方法設定、店舗情報、Stripe設定、メール設定、
   ランク設定（settings / rankTiers は一切変更しない。連番カウンタも戻さないため
   注文番号・会員番号・商品バーコード等は再利用されない）。
   整合性のための連動（選択カテゴリ外でも参照が壊れる分だけ処理し、件数を extra で返す）：
   - 注文を消すと、その注文に紐づく追加請求も消す（注文経由でしか表示・支払いできないため）。
     メッセージスレッド・送料レシート・オークションの注文参照は外し、記録自体は残す。
     当選分を購入した注文を消した場合は当選の購入期限を外し、補欠繰り上げが起きないようにする。
   - 商品を消すと、画像ファイルは他（残る商品・抽選・オークション・注文明細・店舗アイコン・
     ランクアイコン）から参照されていない場合だけ消す。レシートの商品紐付けは外す。
     未抽選の抽選の対象商品を消した場合はその抽選を中止扱いにして、抽選で当選専用商品が
     作られないようにする。消した商品を含む未払い注文は既存の商品削除と同じく強制キャンセルする。
   - 抽選・オークションを消すと応募・入札と当選／落札専用商品も消す。未購入の当選枠は
     対象商品の在庫に戻す（抽選時に減らした分）。
   - ポイント履歴だけ消す場合は残高を「繰越」1件に置き換えて残高を保つ。残高リセットだけの
     場合は調整エントリで0にして履歴を残す。両方選ぶと履歴も残高も消える。
   - 会員を消す場合は退会処理と同じ考え方で、注文・メッセージの個人情報を匿名化して
     記録だけ残し、セッション・仮登録・入札・応募・当選／落札専用商品を消し、
     ポイント台帳・追加請求の個人情報も外す。 */
const SELECTIVE_DELETE_CATEGORIES = [
  { key: 'ordersCompleted', label: '注文履歴（完了した注文だけ）', unit: '件', note: 'ステータス「完了」の注文のみ。紐づく追加請求も一緒に消えます' },
  { key: 'ordersAll', label: '注文履歴（全注文）', unit: '件', note: '紐づく追加請求も一緒に消えます。「完了だけ」と同時選択時は全注文が優先されます' },
  { key: 'additionalCharges', label: '追加請求', unit: '件', note: '' },
  { key: 'productsSoldOut', label: '商品（売り切れだけ）', unit: '件', note: '公開中で在庫0の通常商品（落札・当選専用商品は含みません）' },
  { key: 'productsDraft', label: '商品（非公開・下書きだけ）', unit: '件', note: '停止中・価格未設定の下書き（落札・当選専用商品・店頭専用商品は含みません）' },
  { key: 'productsAll', label: '商品（全商品）', unit: '件', note: '落札・当選専用商品も含みます。「売り切れだけ／非公開・下書きだけ」と同時選択時は全商品が優先されます' },
  { key: 'receiptsPurchase', label: 'レシート保管（仕入）', unit: '件', note: '画像ファイルも消えます' },
  { key: 'receiptsSupplies', label: 'レシート保管（備品）', unit: '件', note: '画像ファイルも消えます' },
  { key: 'receiptsShipping', label: 'レシート保管（送料）', unit: '件', note: '画像ファイルも消えます' },
  { key: 'inquiries', label: 'メッセージ・問い合わせ', unit: '件', note: '' },
  { key: 'lotteries', label: '抽選（応募含む）', unit: '件', note: '当選専用商品も一緒に消えます。未購入の当選枠は対象商品の在庫に戻します' },
  { key: 'auctions', label: 'オークション（入札含む）', unit: '件', note: '落札専用商品も一緒に消えます' },
  { key: 'pointLedger', label: 'ポイント履歴', unit: '件', note: '残高は「繰越」として残ります（下の残高リセットも選ぶと残高も0になります）' },
  { key: 'pointBalanceReset', label: '会員のポイント残高も0に戻す', unit: '人', note: '残高がある会員が対象です。履歴は残ります（履歴削除と同時なら両方消えます）' },
  { key: 'labelHistory', label: 'ラベル印刷履歴', unit: '件', note: '「一つ戻る」用の履歴のみ。商品の印刷済み記録は残ります' },
  { key: 'markdownHistory', label: '値下げ履歴', unit: '件', note: '取り消し用の履歴のみ。現在の価格は変わりません' },
  { key: 'notices', label: 'お知らせ', unit: '件', note: '' },
  { key: 'emailLog', label: 'メール送信ログ', unit: '件', note: 'メール設定は消えません' },
  { key: 'cashEntries', label: 'レジ現金の記録', unit: '件', note: '店頭現金販売・補充・引き出しの金種記録を消します（残高は0に戻ります。設定は残ります）' },
  { key: 'members', label: '会員（お客様）', unit: '人', note: '注文・メッセージの個人情報は匿名化して記録だけ残します。セッション・仮登録・入札・応募も消えます' },
];
const SELECTIVE_DELETE_KEYS = new Set(SELECTIVE_DELETE_CATEGORIES.map((c) => c.key));
/* 商品の分類は商品管理タブ（productTabOf）と同じ判定。落札・当選専用商品（prizeFor）は
   「売り切れだけ／非公開・下書きだけ」には含めず、「全商品」でのみ消す */
const selectiveIsSoldOutProduct = (p) => !p.prizeFor && !p.storeOnly && !!p.active && p.priceSet !== false && !p.linkDraft && Number(p.stock || 0) <= 0;
const selectiveIsDraftProduct = (p) => !p.prizeFor && !p.storeOnly && (!p.active || !!p.linkDraft || p.priceSet === false);
function selectiveDeleteCounts() {
  if (!Array.isArray(db.labelHistory)) db.labelHistory = [];
  if (!Array.isArray(db.markdownHistory)) db.markdownHistory = [];
  if (!Array.isArray(db.emailLog)) db.emailLog = [];
  if (!Array.isArray(db.pointLedger)) db.pointLedger = [];
  const receipts = ensurePurchaseReceipts();
  return {
    ordersCompleted: db.orders.filter((o) => o.status === '完了').length,
    ordersAll: db.orders.length,
    additionalCharges: ensureAdditionalCharges().length,
    productsSoldOut: db.products.filter(selectiveIsSoldOutProduct).length,
    productsDraft: db.products.filter(selectiveIsDraftProduct).length,
    productsAll: db.products.length,
    receiptsPurchase: receipts.filter((r) => receiptCategoryOf(r) === 'purchase').length,
    receiptsSupplies: receipts.filter((r) => receiptCategoryOf(r) === 'supplies').length,
    receiptsShipping: receipts.filter((r) => receiptCategoryOf(r) === 'shipping').length,
    inquiries: ensureInquiries().length,
    lotteries: ensureLotteries().length,
    auctions: db.auctions.length,
    pointLedger: db.pointLedger.length,
    pointBalanceReset: db.members.filter((m) => pointBalanceOf(m.id) !== 0).length,
    labelHistory: db.labelHistory.length,
    markdownHistory: db.markdownHistory.length,
    notices: db.notices.length,
    emailLog: db.emailLog.length,
    cashEntries: (ensureCashRegister(), db.cashEntries.length),
    members: db.members.length,
  };
}
function selectiveDeleteCategoryList() {
  const counts = selectiveDeleteCounts();
  return SELECTIVE_DELETE_CATEGORIES.map((c) => ({ ...c, count: counts[c.key] || 0 }));
}
/* 現在どこかから参照されているアップロード画像URLの集合。選択削除で画像ファイルを
   消すときは、ここに無いものだけを消す（注文明細のスナップショット画像や
   抽選・オークションと共有している画像を消して表示を壊さないため） */
function referencedUploadImages() {
  const refs = new Set();
  const add = (u) => { if (typeof u === 'string' && u.startsWith('/uploads/')) refs.add(u); };
  for (const p of db.products) add(p.image);
  for (const a of db.auctions) add(a.image);
  for (const l of ensureLotteries()) add(l.image);
  for (const o of db.orders) for (const it of (o.items || [])) add(it.image);
  add(db.settings.shopIcon); add(db.settings.shopIconSquare); add(db.settings.shopIconSquareAdmin);
  for (const t of (Array.isArray(db.rankTiers) ? db.rankTiers : [])) if (t) add(t.icon);
  return refs;
}
function deleteUnreferencedUploadImages(candidates, extra) {
  const refs = referencedUploadImages();
  for (const u of new Set(candidates || [])) {
    if (u && !refs.has(u)) { deleteUploadFile(u); extra.imageFiles = (extra.imageFiles || 0) + 1; }
  }
}
function executeSelectiveDelete(keys) {
  const deleted = {};
  const extra = {};
  let removedAnyProduct = false;
  /* --- 注文（全注文が完了だけより優先） --- */
  if (keys.has('ordersAll') || keys.has('ordersCompleted')) {
    const all = keys.has('ordersAll');
    const targets = all ? [...db.orders] : db.orders.filter((o) => o.status === '完了');
    const ids = new Set(targets.map((o) => o.id));
    const itemProductIds = new Set();
    for (const o of targets) for (const it of (o.items || [])) if (it.productId) itemProductIds.add(it.productId);
    db.orders = db.orders.filter((o) => !ids.has(o.id));
    deleted[all ? 'ordersAll' : 'ordersCompleted'] = targets.length;
    const chargesBefore = ensureAdditionalCharges().length;
    db.additionalCharges = db.additionalCharges.filter((c) => !ids.has(c.orderId));
    if (chargesBefore > db.additionalCharges.length) extra.additionalChargesOfDeletedOrders = chargesBefore - db.additionalCharges.length;
    for (const t of ensureInquiries()) if (t.orderId && ids.has(t.orderId)) t.orderId = null; // スレッドと注文番号の記録は残す
    for (const r of ensurePurchaseReceipts()) {
      if (Array.isArray(r.orderIds) && r.orderIds.some((id) => ids.has(id))) r.orderIds = r.orderIds.filter((id) => !ids.has(id));
    }
    for (const a of db.auctions) if (a.orderId && ids.has(a.orderId)) a.orderId = null;
    // 当選分を購入した注文を消すと「未購入」に見えて補欠繰り上げが起きるため、購入期限を外して止める
    for (const l of ensureLotteries()) {
      for (const e of (l.entries || [])) {
        if (e.prizeProductId && itemProductIds.has(e.prizeProductId)) { e.deadlineAt = null; e.orderDeleted = true; }
      }
    }
  }
  /* --- 追加請求 --- */
  if (keys.has('additionalCharges')) {
    deleted.additionalCharges = ensureAdditionalCharges().length;
    db.additionalCharges = [];
  }
  /* --- 抽選（応募・当選専用商品ごと） --- */
  if (keys.has('lotteries')) {
    const lots = ensureLotteries();
    deleted.lotteries = lots.length;
    const candidateImages = [];
    for (const l of lots) {
      if (l.image) candidateImages.push(l.image);
      for (const e of (l.entries || [])) {
        if (!e.prizeProductId) continue;
        const prod = db.products.find((x) => x.id === e.prizeProductId);
        if (!prod) continue;
        if (prod.image) candidateImages.push(prod.image);
        // 未購入の当選枠（在庫が残っている専用商品）は、抽選時に減らした対象商品の在庫に戻す
        if (e.status === 'winner' && Number(prod.stock || 0) >= 1 && !e.orderDeleted) {
          const src = db.products.find((x) => x.id === l.productId);
          if (src) { adjustVariantStock(src, '', 1); extra.lotteryStockRestored = (extra.lotteryStockRestored || 0) + 1; }
        }
        db.products = db.products.filter((x) => x.id !== prod.id);
        extra.prizeProducts = (extra.prizeProducts || 0) + 1;
        removedAnyProduct = true;
      }
    }
    db.lotteries = [];
    deleteUnreferencedUploadImages(candidateImages, extra);
  }
  /* --- オークション（入札・落札専用商品ごと） --- */
  if (keys.has('auctions')) {
    deleted.auctions = db.auctions.length;
    const candidateImages = [];
    for (const a of db.auctions) {
      if (a.image) candidateImages.push(a.image);
      if (!a.prizeProductId) continue;
      const prod = db.products.find((x) => x.id === a.prizeProductId);
      if (!prod) continue;
      if (prod.image) candidateImages.push(prod.image);
      db.products = db.products.filter((x) => x.id !== prod.id);
      extra.prizeProducts = (extra.prizeProducts || 0) + 1;
      removedAnyProduct = true;
    }
    db.auctions = [];
    deleteUnreferencedUploadImages(candidateImages, extra);
  }
  /* --- 商品（全商品が部分選択より優先） --- */
  if (keys.has('productsAll') || keys.has('productsSoldOut') || keys.has('productsDraft')) {
    const all = keys.has('productsAll');
    const targets = all ? [...db.products]
      : db.products.filter((p) => (keys.has('productsSoldOut') && selectiveIsSoldOutProduct(p))
        || (keys.has('productsDraft') && selectiveIsDraftProduct(p)));
    const ids = new Set(targets.map((p) => p.id));
    if (all) deleted.productsAll = targets.length;
    else {
      if (keys.has('productsSoldOut')) deleted.productsSoldOut = targets.filter(selectiveIsSoldOutProduct).length;
      if (keys.has('productsDraft')) deleted.productsDraft = targets.filter(selectiveIsDraftProduct).length;
    }
    if (targets.length) removedAnyProduct = true;
    const candidateImages = targets.map((p) => p.image).filter(Boolean);
    db.products = db.products.filter((p) => !ids.has(p.id));
    for (const r of ensurePurchaseReceipts()) {
      if (Array.isArray(r.productIds) && r.productIds.some((id) => ids.has(id))) {
        r.productIds = r.productIds.filter((id) => !ids.has(id));
        r.updatedAt = new Date().toISOString();
      }
    }
    const orderedProductIds = new Set();
    for (const o of db.orders) {
      if (o.status === 'キャンセル') continue;
      for (const it of (o.items || [])) if (it.productId) orderedProductIds.add(it.productId);
    }
    for (const l of ensureLotteries()) {
      // 未抽選の抽選の対象商品が消えたら中止扱いにし、抽選で当選専用商品を作らせない
      if (ids.has(l.productId) && !l.drawnAt && !l.cancelledAt) {
        l.cancelledAt = new Date().toISOString();
        extra.lotteriesCancelled = (extra.lotteriesCancelled || 0) + 1;
      }
      for (const e of (l.entries || [])) {
        if (e.prizeProductId && ids.has(e.prizeProductId)) {
          const prizeProductId = e.prizeProductId;
          e.prizeProductId = null;
          if (e.status === 'winner') {
            e.deadlineAt = null;
            if (!orderedProductIds.has(prizeProductId) && !e.orderDeleted) e.status = 'expired'; // 補欠繰り上げで専用商品を再発行させない
          }
        }
      }
    }
    for (const a of db.auctions) if (a.prizeProductId && ids.has(a.prizeProductId)) a.prizeProductId = null;
    deleteUnreferencedUploadImages(candidateImages, extra);
  }
  /* 消した商品を含む未払い注文は、既存の商品削除と同じく強制キャンセルする
     （ポイント返還やメッセージ作成が後段のポイント・メッセージ・会員処理の対象になるよう、この位置で行う） */
  if (removedAnyProduct) {
    const cancelled = cancelUnfulfillableUnpaidOrders(null);
    if (cancelled) extra.unpaidOrdersCancelled = cancelled;
  }
  /* --- レシート保管（区分ごと・画像ファイルごと） --- */
  {
    const receiptKeys = [['receiptsPurchase', 'purchase'], ['receiptsSupplies', 'supplies'], ['receiptsShipping', 'shipping']]
      .filter(([k]) => keys.has(k));
    if (receiptKeys.length) {
      const cats = new Set(receiptKeys.map(([, cat]) => cat));
      const targets = ensurePurchaseReceipts().filter((r) => cats.has(receiptCategoryOf(r)));
      for (const [k, cat] of receiptKeys) deleted[k] = targets.filter((r) => receiptCategoryOf(r) === cat).length;
      const targetIds = new Set(targets.map((r) => r.id));
      const candidateFiles = targets.flatMap((r) => receiptImageFiles(r));
      db.purchaseReceipts = db.purchaseReceipts.filter((r) => !targetIds.has(r.id));
      const remainingFiles = new Set(db.purchaseReceipts.flatMap((r) => receiptImageFiles(r)));
      const filesToDelete = [...new Set(candidateFiles)].filter((f) => !remainingFiles.has(f));
      if (filesToDelete.length) { deleteReceiptImageFiles(filesToDelete); extra.receiptImageFiles = filesToDelete.length; }
    }
  }
  /* --- メッセージ・問い合わせ --- */
  if (keys.has('inquiries')) {
    const threads = ensureInquiries();
    deleted.inquiries = threads.length;
    const ids = new Set(threads.map((t) => t.id));
    db.inquiries = [];
    for (const c of ensureAdditionalCharges()) if (c.messageThreadId && ids.has(c.messageThreadId)) c.messageThreadId = null;
  }
  /* --- ポイント履歴・残高リセット --- */
  if (keys.has('pointLedger') || keys.has('pointBalanceReset')) {
    if (!Array.isArray(db.pointLedger)) db.pointLedger = [];
    const memberBalances = db.members.map((m) => ({ member: m, balance: pointBalanceOf(m.id) }));
    // 会員に紐付かない台帳（連携でメールだけある分）の残高も落とさない
    const memberEmails = new Set(db.members.map((m) => linkEmailKey(m.email)).filter(Boolean));
    const orphanBalances = new Map();
    for (const e of db.pointLedger) {
      if (e.memberId) continue;
      const email = linkEmailKey(e.email);
      if (!email || memberEmails.has(email)) continue;
      orphanBalances.set(email, (orphanBalances.get(email) || 0) + (Number(e.points) || 0));
    }
    if (keys.has('pointBalanceReset')) {
      deleted.pointBalanceReset = memberBalances.filter((x) => x.balance !== 0).length;
    }
    if (keys.has('pointLedger')) {
      deleted.pointLedger = db.pointLedger.length;
      if (keys.has('pointBalanceReset')) {
        db.pointLedger = [];
      } else {
        // 履歴だけ消して残高を保つため、会員ごとに「繰越」1件へ置き換える
        const now = new Date().toISOString();
        const carryover = [];
        for (const { member, balance } of memberBalances) {
          if (balance === 0) continue;
          carryover.push({
            id: uid(), memberId: member.id, memberNumber: member.memberNumber || '', type: 'adjust',
            points: balance, purchaseAmount: null, earnAmount: null, earnPoints: null,
            memo: '選択削除による残高繰越', balanceAfter: balance, createdAt: now, email: member.email || '',
          });
        }
        for (const [email, balance] of orphanBalances) {
          if (balance === 0) continue;
          carryover.push({
            id: uid(), memberId: null, memberNumber: '', type: 'adjust',
            points: balance, purchaseAmount: null, earnAmount: null, earnPoints: null,
            memo: '選択削除による残高繰越', balanceAfter: balance, createdAt: now, email,
          });
        }
        db.pointLedger = carryover;
        if (carryover.length) extra.pointCarryoverEntries = carryover.length;
      }
    } else if (keys.has('pointBalanceReset')) {
      // 履歴を残したまま調整エントリで残高を0にする
      for (const { member, balance } of memberBalances) {
        if (balance !== 0) addPointEntry(member, 'adjust', -balance, null, '選択削除により残高を0にリセット', null);
      }
      for (const [email, balance] of orphanBalances) {
        if (balance === 0) continue;
        db.pointLedger.push({
          id: uid(), memberId: null, memberNumber: '', type: 'adjust',
          points: -balance, purchaseAmount: null, earnAmount: null, earnPoints: null,
          memo: '選択削除により残高を0にリセット', balanceAfter: 0, createdAt: new Date().toISOString(), email,
        });
      }
    }
  }
  /* --- 履歴・お知らせ・ログ --- */
  if (keys.has('labelHistory')) { if (!Array.isArray(db.labelHistory)) db.labelHistory = []; deleted.labelHistory = db.labelHistory.length; db.labelHistory = []; }
  if (keys.has('markdownHistory')) { if (!Array.isArray(db.markdownHistory)) db.markdownHistory = []; deleted.markdownHistory = db.markdownHistory.length; db.markdownHistory = []; }
  if (keys.has('notices')) { deleted.notices = db.notices.length; db.notices = []; }
  if (keys.has('emailLog')) { if (!Array.isArray(db.emailLog)) db.emailLog = []; deleted.emailLog = db.emailLog.length; db.emailLog = []; }
  if (keys.has('cashEntries')) { ensureCashRegister(); deleted.cashEntries = db.cashEntries.length; db.cashEntries = []; }
  /* --- 会員（お客様） --- */
  if (keys.has('members')) {
    const memberIds = new Set(db.members.map((m) => m.id));
    const memberEmails = new Set(db.members.map((m) => linkEmailKey(m.email)).filter(Boolean));
    deleted.members = db.members.length;
    const memberOrderIds = new Set(db.orders.filter((o) => memberIds.has(o.memberId)).map((o) => o.id));
    // 退会処理と同じく、注文の個人情報を匿名化して取引記録だけ残す
    for (const o of db.orders) {
      if (!memberIds.has(o.memberId)) continue;
      o.customer = { name: WITHDRAWN_NAME, email: '', phone: '', postal: '', prefecture: '', address: '', note: '' };
      o.memberWithdrawn = true;
      o.memberId = null;
    }
    for (const t of ensureInquiries()) {
      if (!memberIds.has(t.memberId) && !(t.orderId && memberOrderIds.has(t.orderId))) continue;
      t.name = WITHDRAWN_NAME; t.email = ''; t.phone = '';
      t.customerUnread = false; t.withdrawn = true; t.memberId = null;
    }
    for (const c of ensureAdditionalCharges()) if (memberIds.has(c.memberId)) c.memberId = null;
    if (!Array.isArray(db.pointLedger)) db.pointLedger = [];
    for (const e of db.pointLedger) {
      if (memberIds.has(e.memberId) || (e.email && memberEmails.has(linkEmailKey(e.email)))) {
        e.memberId = null; e.memberNumber = ''; e.email = ''; e.memo = '';
      }
    }
    const candidateImages = [];
    const deletePrizeProduct = (productId) => {
      const prod = db.products.find((x) => x.id === productId);
      if (!prod) return;
      if (prod.image) candidateImages.push(prod.image);
      db.products = db.products.filter((x) => x.id !== prod.id);
      extra.prizeProducts = (extra.prizeProducts || 0) + 1;
    };
    for (const a of db.auctions) {
      a.bids = (a.bids || []).filter((b) => !memberIds.has(b.memberId));
      if (memberIds.has(a.winnerId)) a.winnerId = null;
      const prize = a.prizeProductId ? db.products.find((x) => x.id === a.prizeProductId) : null;
      if (prize && memberIds.has(prize.prizeWinnerId)) { deletePrizeProduct(prize.id); a.prizeProductId = null; }
    }
    for (const l of ensureLotteries()) {
      for (const e of (l.entries || [])) {
        if (memberIds.has(e.memberId) && e.prizeProductId) deletePrizeProduct(e.prizeProductId);
      }
      l.entries = (l.entries || []).filter((e) => !memberIds.has(e.memberId));
    }
    // 抽選・オークションから参照が外れている当選／落札専用商品も、持ち主の会員ごと消す
    for (const prod of [...db.products]) {
      if (prod.prizeFor && memberIds.has(prod.prizeWinnerId)) deletePrizeProduct(prod.id);
    }
    const sessionsBefore = db.sessions.length;
    db.sessions = db.sessions.filter((s) => s.kind !== 'member');
    if (sessionsBefore > db.sessions.length) extra.sessions = sessionsBefore - db.sessions.length;
    if (!Array.isArray(db.pendingRegistrations)) db.pendingRegistrations = [];
    if (db.pendingRegistrations.length) extra.pendingRegistrations = db.pendingRegistrations.length;
    db.pendingRegistrations = [];
    if (Array.isArray(db.linkOutbox) && db.linkOutbox.length) {
      const before = db.linkOutbox.length;
      db.linkOutbox = db.linkOutbox.filter((ev) => !(ev && ev.payload && ev.payload.email && memberEmails.has(linkEmailKey(ev.payload.email))));
      if (before > db.linkOutbox.length) extra.linkOutbox = before - db.linkOutbox.length;
    }
    if (Array.isArray(db.linkSsoTokens) && db.linkSsoTokens.length) {
      db.linkSsoTokens = db.linkSsoTokens.filter((t) => !memberEmails.has(linkEmailKey(t.email)));
    }
    db.members = [];
    deleteUnreferencedUploadImages(candidateImages, extra);
  }
  return { deleted, extra };
}
route('GET', '/api/admin/selective-delete/counts', async (req, res) => {
  if (!needAdmin(req, res)) return;
  send(res, 200, { ok: true, categories: selectiveDeleteCategoryList() });
});
route('POST', '/api/admin/selective-delete', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  if (!verifyPassword(b.currentPassword || '', db.settings.adminPassHash)) return send(res, 401, { ok: false, error: '現在のパスワードが違います' });
  if (!Array.isArray(b.categories) || !b.categories.length) return send(res, 400, { ok: false, error: '削除する項目を選んでください' });
  const keys = new Set();
  for (const k of b.categories) {
    if (typeof k !== 'string' || !SELECTIVE_DELETE_KEYS.has(k)) {
      return send(res, 400, { ok: false, error: '削除項目が不正です: ' + String(k) });
    }
    keys.add(k);
  }
  const { deleted, extra } = executeSelectiveDelete(keys);
  saveNow();
  send(res, 200, { ok: true, deleted, extra, categories: selectiveDeleteCategoryList() });
});
route('GET', '/api/admin/overview', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const adminActor = req.adminActor;
  const s = db.settings;
  /* 注文・会員の個人情報は注文対応か店頭レジの権限があるスタッフだけ
     （セキュリティ点検）。どちらも無いスタッフには空で返し、画面の土台は保つ。
     仕入単価は adminProduct 側でスタッフ全員から落とす */
  const canSeeOrdersMembers = actorHasPerm(adminActor, 'orders') || actorHasPerm(adminActor, 'register');
  send(res, 200, {
    ok: true, actor: adminActor, maintenance: maintenanceState(),
    products: (() => { const lm = likeCountsMap(); return db.products.map((p) => adminProduct(p, lm, adminActor)); })(),
    labelUndo: labelUndoView(),
    markdownUndo: markdownUndoView(),
    orders: canSeeOrdersMembers ? [...db.orders].sort((a, b) => b.createdAt.localeCompare(a.createdAt)).map((o) => orderAdminView(o, adminActor)) : [],
    members: canSeeOrdersMembers ? db.members.map(adminMemberView) : [],
    settings: {
      shopName: s.shopName, shopIcon: imageUrlOrEmpty(s.shopIcon), shopIconSquare: imageUrlOrEmpty(s.shopIconSquare), shopIconSquareAdmin: imageUrlOrEmpty(s.shopIconSquareAdmin), headerDisplay: headerDisplay(), taxMode: taxModeOf(s.taxMode), address: s.address, hours: s.hours, phone: s.phone || '', invoiceNumber: s.invoiceNumber || '', legal: s.legal, shipFrom: s.shipFrom,
      originPrefecture: s.originPrefecture || '兵庫県',
      freeShippingThreshold: yen(s.freeShippingThreshold),
      smallDeliveryTotalQtyThreshold: Number.isInteger(s.smallDeliveryTotalQtyThreshold) ? s.smallDeliveryTotalQtyThreshold : 0,
      sizeUpEnabled: sizeUpEnabled(),
      unpaidOrderExpiryHours: unpaidOrderExpiryHours(),
      stripeFeeRatePercent: stripeFeeRatePercent(),
      thankYouMessage: thankYouMessage(),
      packingNotice: packingNotice(),
      deliveryNotice: deliveryNoticeSettings().text,
      deliveryNoticeUntil: deliveryNoticeSettings().until,
      receiptStoreCopyEnabled: receiptStoreCopyEnabled(),
      registerReceiptStoreCopyEnabled: registerReceiptStoreCopyEnabled(),
      registerReceiptDisplay: registerReceiptDisplay(),
      registerHandlerBarcodeRequired: registerHandlerBarcodeRequired(), /* §218 会計時の店員バーコード必須（初期値は必須） */
      ownerDisplayName: s.ownerDisplayName || '', ownerSurname: ownerSurname(), ownerGivenName: ownerGivenName(), ownerName: ownerDisplayName(), /* §218 オーナーの苗字・名前 */
      rankingEnabled: rankingEnabled(),
      deliveryTimeSlotEnabled: deliveryTimeSlotEnabled(),
      pointsEnabled: pointSettingsView().enabled,
      pointEarnAmount: pointSettingsView().earnAmount,
      pointEarnPoints: pointSettingsView().earnPoints,
      onlinePointsEarnEnabled: pointSettingsView().onlineEarnEnabled,
      onlinePointsRedeemEnabled: pointSettingsView().onlineRedeemEnabled,
      pointRedeemMin: pointSettingsView().redeemMin,
      pointRedeemMaxPercent: pointSettingsView().redeemMaxPercent,
      label72295: normalizeLabel72295(s.label72295),
    },
    shelves: actorHasPerm(adminActor, 'products') ? shelfRegistryView() : [], /* §198 棚・ケース登録（商品権限のみ） */
    rankTiers: rankTiersView(),
    deliveryMethods: (s.deliveryMethods || []).map(deliveryMethodPublic),
    areas: AREA_NAMES, prefectures: PREFECTURES,
    statuses: ORDER_STATUSES, stripeEnabled: onlinePaymentEnabled(), paymentEnabled: onlinePaymentEnabled(), paymentProvider: paymentProvider(),
    inquiryUnreadCount: actorHasPerm(adminActor, 'messages') ? inquiryAdminUnreadCount() : 0, // 管理メニューの未読バッジ用
    messageUnreadCount: actorHasPerm(adminActor, 'messages') ? inquiryAdminUnreadCount() : 0,
  });
});
/* 会員番号で会員を検索する（店舗管理のみ。完全一致・前方一致）。
   店頭のバーコードリーダーはキーボード入力として会員番号＋Enterを送るため、
   管理画面のお客様一覧の検索欄からそのまま使える。公開側に会員番号の照会口は無い */
route('GET', '/api/admin/members/search', async (req, res) => {
  if (!needAdmin(req, res)) return;
  if (!['orders', 'register', 'points'].some((k) => actorHasPerm(req.adminActor, k))) {
    return send(res, 403, { ok: false, error: 'この操作はあなたの権限ではできません（オーナーに確認してください）' });
  }
  const q = normalizeMemberNumberQuery(new URL(req.url, 'http://localhost').searchParams.get('q'));
  const members = db.members
    .filter((m) => !q || normalizeMemberNumberQuery(m.memberNumber).startsWith(q))
    .map(adminMemberView);
  send(res, 200, { ok: true, query: q, members });
});
/* 会員詳細＋ポイント残高・履歴（店舗管理のみ。会員証バーコードを読み取った後の画面用） */
route('GET', '/api/admin/members/:id/points', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  if (!['orders', 'register', 'points'].some((k) => actorHasPerm(req.adminActor, k))) {
    return send(res, 403, { ok: false, error: 'この操作はあなたの権限ではできません（オーナーに確認してください）' });
  }
  const m = db.members.find((x) => x.id === p.id);
  if (!m) return send(res, 404, { ok: false, error: '会員が見つかりません' });
  send(res, 200, {
    ok: true, member: adminMemberView(m), balance: pointBalanceOf(m.id),
    settings: pointSettingsView(m), history: pointHistoryOf(m.id),
  });
});
/* ポイントの付与・使用・調整（店舗管理のみ。店頭でのみ行う運用で、オンライン注文には関与しない）。
   action: grant=購入金額から設定レートで付与 / use=ポイント使用（減算）/ adjust=手動調整（理由必須）。
   ポイント無効時は付与・使用を止める（調整は誤り訂正のため管理者のみ可能）。退会済み会員には操作できない */
route('POST', '/api/admin/members/:id/points', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const m = db.members.find((x) => x.id === p.id);
  if (!m) return send(res, 404, { ok: false, error: '会員が見つかりません' });
  if (m.withdrawn) return send(res, 400, { ok: false, error: '退会済みの会員にはポイント操作できません' });
  const b = await readBody(req);
  const settings = pointSettingsView(m); // 手動付与もその会員のランクのレートで計算する
  const balance = pointBalanceOf(m.id);
  const memo = typeof b.memo === 'string' ? b.memo.trim() : '';
  let entry;
  if (b.action === 'grant') {
    if (!settings.enabled) return send(res, 400, { ok: false, error: 'ポイント付与は現在停止中です（店舗情報のポイント設定で有効にしてください）' });
    const amount = Number(b.purchaseAmount);
    if (!Number.isInteger(amount) || amount < 1) return send(res, 400, { ok: false, error: '購入金額は1円以上の整数で入力してください' });
    const earned = Math.floor(amount / settings.earnAmount) * settings.earnPoints;
    if (earned < 1) return send(res, 400, { ok: false, error: `購入金額が付与対象（${settings.earnAmount.toLocaleString('ja-JP')}円ごと）に満たないため、ポイントは付きません` });
    entry = addPointEntry(m, 'grant', earned, amount, memo, settings);
  } else if (b.action === 'use') {
    if (!settings.enabled) return send(res, 400, { ok: false, error: 'ポイント使用は現在停止中です（店舗情報のポイント設定で有効にしてください）' });
    const pts = Number(b.points);
    if (!Number.isInteger(pts) || pts < 1) return send(res, 400, { ok: false, error: '使用ポイントは1以上の整数で入力してください' });
    if (pts > balance) return send(res, 400, { ok: false, error: `ポイント残高が不足しています（残高 ${balance.toLocaleString('ja-JP')} ポイント）` });
    entry = addPointEntry(m, 'use', -pts, null, memo, null);
  } else if (b.action === 'adjust') {
    const pts = Number(b.points);
    if (!Number.isInteger(pts) || pts === 0) return send(res, 400, { ok: false, error: '調整ポイントは0以外の整数（増やす場合は正、減らす場合は負）で入力してください' });
    if (!memo) return send(res, 400, { ok: false, error: '調整の理由（メモ）は必須です' });
    if (balance + pts < 0) return send(res, 400, { ok: false, error: `調整後の残高がマイナスになります（残高 ${balance.toLocaleString('ja-JP')} ポイント）` });
    entry = addPointEntry(m, 'adjust', pts, null, memo, null);
  } else {
    return send(res, 400, { ok: false, error: 'ポイント操作の種類が不正です' });
  }
  saveDB();
  send(res, 200, {
    ok: true, member: adminMemberView(m), balance: pointBalanceOf(m.id),
    settings, history: pointHistoryOf(m.id),
    entry: pointHistoryOf(m.id).find((e) => e.id === entry.id),
  });
});
/* バーコードから商品と状態を引く（状態ごとにバーコードが分かれる。
   旧ラベルの商品バーコードは先頭状態のバーコードと一致するためそのまま引ける） */
function findProductByBarcode(code) {
  for (const p of db.products) {
    const v = variantsOf(p).find((x) => x.barcode && x.barcode === code);
    if (v) return { prod: p, variant: v };
    if (p.barcode === code) return { prod: p, variant: defaultVariant(p) };
  }
  return null;
}
/* 統一スキャン照会（店舗管理のみ）：読み取ったコードを接頭辞で振り分ける。
   P…＝商品バーコード → 商品（管理表現）を返す。画面側は店頭レジへ遷移して明細に追加する。
   M…＝会員番号 → 会員を返す。画面側は会員詳細＋ポイント、または店頭レジへの会員紐付けに使う。
   どちらでもないコード・該当なしは 404 で理由を返す。公開側にこの照会口は無い */
route('GET', '/api/admin/scan', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const code = normalizeScanCode(new URL(req.url, 'http://localhost').searchParams.get('q'));
  if (!code) return send(res, 400, { ok: false, error: 'バーコードを読み取ってください' });
  /* §183 全画面読み取り：種類ごとに開ける画面の権限をサーバーでも確かめる
     （権限の無いスタッフが読み取りで隠れた画面の内容を見られないように） */
  const actor = adminActorOf(req);
  const canScan = (...keys) => !actor || keys.some((k) => actorHasPerm(actor, k));
  const scanForbidden = (label) => send(res, 403, { ok: false, error: 'このバーコードの画面を開くには「' + label + '」の権限が必要です。オーナーに確認してください' });
  const ticketNumber = normalizeLotteryTicketNumber(code);
  const entryNumber = normalizeLotteryEntryNumber(code);
  if (ticketNumber || entryNumber) {
    if (!canScan('storeLottery')) return scanForbidden('店頭抽選');
    ensureLotteryCampaigns();
    if (ticketNumber) {
      const ticket = (db.lotteryTickets || []).find((t) => t.number === ticketNumber);
      if (!ticket) return send(res, 404, { ok: false, type: 'ticket', code: ticketNumber, error: `抽選番号「${ticketNumber}」は見つかりませんでした` });
      const draw = db.lotteryDraws.find((d) => d.ticketNumber === ticketNumber);
      return send(res, 200, { ok: true, type: 'ticket', code: ticketNumber,
        ticket: { number: ticket.number, used: !!ticket.usedAt },
        draw: draw ? lotteryDrawScanView(draw) : null });
    }
    const draw = db.lotteryDraws.find((d) => d.entryNumber === entryNumber);
    if (!draw) return send(res, 404, { ok: false, type: 'entry', code: entryNumber, error: `応募受付番号「${entryNumber}」は見つかりませんでした` });
    return send(res, 200, { ok: true, type: 'entry', code: entryNumber, draw: lotteryDrawScanView(draw) });
  }
  /* §181 レシート番号（POS…／EC…）は商品（P…）より先に判定する */
  const receiptNumber = normalizeReceiptNumber(code);
  if (receiptNumber) {
    if (!canScan('storeLottery')) return scanForbidden('店頭抽選');
    ensureLotteryCampaigns();
    const order = db.orders.find((o) => o.number === receiptNumber);
    if (!order) return send(res, 404, { ok: false, type: 'receipt', code: receiptNumber, error: `レシート番号「${receiptNumber}」の購入は見つかりませんでした` });
    return send(res, 200, { ok: true, type: 'receipt', code: receiptNumber, ...receiptLotteryView(order) });
  }
  /* §198 棚（SHELF-…）・ケース（CASE-…）バーコード。在庫（商品）権限で開ける */
  if (/^(SHELF|CASE)\d{6,}$/.test(code)) {
    if (!canScan('products')) return scanForbidden('商品登録・編集・在庫変更');
    const found = findShelfByBarcode(code);
    if (!found) return send(res, 404, { ok: false, type: code.startsWith('CASE') ? 'case' : 'shelf', code, error: `棚・ケースバーコード「${formatShelfBarcode(code)}」は見つかりませんでした` });
    return send(res, 200, { ok: true, type: found.kind, code: found.barcode, shelf: shelfView(found),
      cases: found.kind === 'shelf' ? ensureShelves().filter((x) => x.kind === 'case' && x.parentShelfId === found.id).map(shelfView) : [] });
  }
  if (code.startsWith('P')) {
    if (!canScan('register')) return scanForbidden('店頭レジ・現金');
    const found = findProductByBarcode(code);
    if (!found) return send(res, 404, { ok: false, type: 'product', code, error: `商品バーコード「${code}」の商品は見つかりませんでした` });
    return send(res, 200, { ok: true, type: 'product', code, product: adminProduct(found.prod, null, req.adminActor),
      variantId: found.variant ? found.variant.id : '', variantName: found.variant ? (found.variant.name || '') : '' });
  }
  if (code.startsWith('M')) {
    if (!canScan('register', 'points')) return scanForbidden('店頭レジ・現金／ポイント');
    const m = db.members.find((x) => x.memberNumber === code);
    if (!m) return send(res, 404, { ok: false, type: 'member', code, error: `会員番号「${code}」の会員は見つかりませんでした` });
    return send(res, 200, { ok: true, type: 'member', code, member: adminMemberView(m) });
  }
  if (code.startsWith('W')) {
    if (!canScan('storeLottery')) return scanForbidden('店頭抽選');
    ensureLotteryCampaigns();
    const draw = db.lotteryDraws.find((d) => d.prizeBarcode === code && d.result === 'win');
    if (!draw) return send(res, 404, { ok: false, type: 'prize', code, error: `当選バーコード「${code}」は見つかりませんでした` });
    return send(res, 200, { ok: true, type: 'prize', code, draw });
  }
  if (code.startsWith('K')) {
    if (!canScan('register')) return scanForbidden('店頭レジ・現金');
    const cpn = findCouponByBarcode(code);
    if (!cpn) return send(res, 404, { ok: false, type: 'coupon', code, error: `クーポンバーコード「${code}」のクーポンは見つかりませんでした` });
    /* §219 会員証を先に読み取っている場合は、その会員の使用回数を返す
       （紙クーポンでも「この人はもう1回使った」を会計前に出すため） */
    const memberNumber = normalizeScanCode(new URL(req.url, 'http://localhost').searchParams.get('memberNumber') || '');
    const scanMember = memberNumber ? db.members.find((x) => x.memberNumber === memberNumber) : null;
    const memberCouponUsage = scanMember ? { memberNumber: scanMember.memberNumber,
      usedCount: couponUsageCount(cpn.id, scanMember.id),
      limitPerMember: cpn.usageLimitPerMember || 0 } : null;
    return send(res, 200, { ok: true, type: 'coupon', code, coupon: couponAdminView(cpn), memberCouponUsage });
  }
  return send(res, 404, { ok: false, type: 'unknown', code, error: `バーコード「${code}」は商品（P…）でも会員（M…）でもクーポン（K…）でも当選バーコード（W…）でもレシート番号（POS…）でも抽選番号（LT-…）でも応募受付番号（EN-…）でも棚（SHELF-…）・ケース（CASE-…）でもありません` });
});
/* 店頭レジの支払い方法（現金・カード等は記録のみ。Stripe Terminal は実際に決済する） */
const STORE_PAYMENT_METHODS = ['現金', 'カード', '電子マネー', 'QRコード決済', 'その他'];
const TERMINAL_PAYMENT_METHOD = 'Stripe Terminal（カード）';
/* 店頭販売の明細検証と金額計算（確定はしない）。
   商品バーコード（または商品ID）と数量の明細を受け取り、価格・税区分はサーバー側の
   現在の商品情報で確定する（画面側の表示価格は使わない）。在庫不足の明細が1つでも
   あれば一切変更せずに理由を返す。公開停止中の商品も店頭販売できる（オンライン公開と独立）。
   個数制限・ランク制限は管理者の裁量販売として店頭レジでは適用しない（在庫のみ判定）。
   ただし店頭販売分も会員の累計購入個数・ランク実績には数える。
   オークション落札分の非公開商品は店頭レジでは販売できない。
   成功時は { member, items, subtotal, taxMode, taxableBase, taxAmount, total }、
   失敗時は { errorStatus, error } を返す */
/* §180 店頭レジの明細価格変更：単価変更／1点あたり○円引き／○%引き。
   元の単価はサーバーの現在価格で確定し、画面から送られた元の価格は使わない。
   %引きの割引額はクーポンと同じく切り捨て。ポイント限定商品は対象外 */
function normalizeRegisterPriceAdjustment(raw, originalUnitPrice, itemName) {
  if (raw === undefined || raw === null) return null;
  if (typeof raw !== 'object' || Array.isArray(raw)) return { error: `「${itemName}」の価格変更が不正です` };
  const type = String(raw.type || '');
  const value = raw.value;
  if (!['unit', 'yen', 'percent'].includes(type) || !Number.isInteger(value)) {
    return { error: `「${itemName}」の価格変更が不正です` };
  }
  let unitPrice;
  if (type === 'unit') {
    if (value < 0 || value > 99999999) return { error: `「${itemName}」の変更後の単価は0〜99,999,999円の整数で入力してください` };
    unitPrice = value;
  } else if (type === 'yen') {
    if (value < 1 || value > originalUnitPrice) return { error: `「${itemName}」の値引き額は1円〜通常単価（${originalUnitPrice.toLocaleString('ja-JP')}円）の整数で入力してください` };
    unitPrice = originalUnitPrice - value;
  } else {
    if (value < 1 || value > 100) return { error: `「${itemName}」の値引き率は1〜100%の整数で入力してください` };
    unitPrice = originalUnitPrice - Math.floor(originalUnitPrice * value / 100);
  }
  if (unitPrice === originalUnitPrice) return null; /* 変更なしは記録しない */
  return { type, value, originalUnitPrice, unitPrice, discountPerUnit: originalUnitPrice - unitPrice };
}
function prepareRegisterSale(b, actor, req) {
  if (!Array.isArray(b.items) || !b.items.length) return { errorStatus: 400, error: '商品が読み取られていません' };
  // 明細を商品＋状態ごとに合算する（同じ状態を複数回読み取った分・重複行をまとめる。
  // 状態が違えば価格・在庫が違うため別明細にする。バーコードは状態を特定する）
  const merged = new Map();
  for (const it of b.items) {
    const code = normalizeScanCode(it && it.barcode);
    const found = code ? findProductByBarcode(code) : null;
    const prod = code ? (found && found.prod)
      : db.products.find((x) => x.id === (it && it.productId));
    if (!prod) return { errorStatus: 404, error: code ? `商品バーコード「${code}」の商品は見つかりませんでした` : '商品が見つかりません' };
    const variant = code ? found.variant : findVariant(prod, (it && it.variantId) || '');
    if (!variant) return { errorStatus: 400, error: `「${prod.name}」の状態が見つかりません` };
    if (prod.prizeFor) return { errorStatus: 400, error: `「${prod.name}」はオークション落札分のため店頭レジで販売できません` };
    if (prod.linkDraft || (prod.linkKey && !prod.priceSet)) return { errorStatus: 400, error: `「${prod.name}」は販売価格未設定の下書きのため店頭レジで販売できません。連携商品一覧で価格を設定して公開してください` };
    const qty = Number(it.qty);
    if (!Number.isInteger(qty) || qty < 1 || qty > 999) return { errorStatus: 400, error: `「${orderItemName(prod, variant)}」の数量が不正です` };
    /* §216 金額バーコードはレジでその場で品名を入力・変更できる（任意・会計は止めない）。
       通常商品の品名は画面から変えられない */
    let customName = '';
    if (it && it.customName !== undefined && it.customName !== null && String(it.customName).trim() !== '') {
      if (!prod.amountOnly) return { errorStatus: 400, error: '品名をその場で変えられるのは金額バーコードだけです' };
      if (String(it.customName).trim().length > 60) return { errorStatus: 400, error: '品名は60文字以内で入れてください' };
      customName = String(it.customName).trim();
      if (customName === prod.name) customName = '';
    }
    /* §180 価格変更は「価格変更・値下げ」権限が要る（店頭レジ権限だけでは不可） */
    let priceAdjustment = null;
    if (it && it.priceAdjustment !== undefined && it.priceAdjustment !== null) {
      if (prod.pointsOnly) return { errorStatus: 400, error: `「${orderItemName(prod, variant)}」はポイント限定商品のため価格変更できません` };
      priceAdjustment = normalizeRegisterPriceAdjustment(it.priceAdjustment, variantEffectivePrice(variant), orderItemName(prod, variant));
      if (priceAdjustment && priceAdjustment.error) return { errorStatus: 400, error: priceAdjustment.error };
      if (priceAdjustment && !actorHasPerm(actor, 'price')) {
        return { errorStatus: 403, error: 'レジで値段を変えるには「価格変更・値下げ」の権限が必要です（オーナーに確認してください）' };
      }
    }
    /* 同じ商品でも価格変更が違えば別明細にする（在庫判定は下で合算する） */
    const adjKey = priceAdjustment ? priceAdjustment.type + ':' + priceAdjustment.value : '';
    const key = prod.id + '\u0000' + variant.id + '\u0000' + adjKey + '\u0000' + customName;
    const prev = merged.get(key);
    merged.set(key, { prod, variant, priceAdjustment, customName, qty: (prev ? prev.qty : 0) + qty });
  }
  const stockQtyByVariant = new Map();
  for (const { prod, variant, qty } of merged.values()) {
    const k = prod.id + '\u0000' + variant.id;
    const totalQty = (stockQtyByVariant.get(k) || 0) + qty;
    stockQtyByVariant.set(k, totalQty);
    if (!prod.amountOnly && totalQty > Number(variant.stock || 0)) return { errorStatus: 400, error: `「${orderItemName(prod, variant)}」の在庫が不足しています（在庫 ${variant.stock} 点・会計 ${totalQty} 点）。数量を減らすか在庫を直してください` }; /* §202 金額バーコードは在庫なしで何度でも読める */
  }
  // 会員の紐付け（任意）：会員番号（バーコード読取）または会員IDで指定する
  let member = null;
  const memberCode = normalizeScanCode(b.memberNumber);
  if (memberCode || b.memberId) {
    member = memberCode ? db.members.find((x) => x.memberNumber === memberCode)
      : db.members.find((x) => x.id === b.memberId);
    if (!member) return { errorStatus: 404, error: memberCode ? `会員番号「${memberCode}」の会員は見つかりませんでした` : '会員が見つかりません' };
    if (member.withdrawn) return { errorStatus: 400, error: '退会済みの会員にはポイントを付与できません' };
  }
  // ポイント限定商品は会員紐付け必須で、残高が足りる場合だけ店頭でも交換できる
  const pointsOnlyPoints = [...merged.values()].reduce((sum, { prod, qty }) =>
    sum + (prod.pointsOnly ? (Number.isInteger(prod.requiredPoints) && prod.requiredPoints > 0 ? prod.requiredPoints : 0) * qty : 0), 0);
  if ([...merged.values()].some(({ prod }) => prod.pointsOnly)) {
    if (!member) return { errorStatus: 400, error: 'ポイント限定商品は会員証を読み取って会員を紐付けてください' };
    if (!pointSettingsView(member).enabled) return { errorStatus: 400, error: 'ポイントは現在停止中のため、ポイント限定商品は交換できません' };
    if (pointsOnlyPoints < 1) return { errorStatus: 400, error: 'ポイント限定商品の必要ポイント数が設定されていません' };
    const bal = pointBalanceOf(member.id);
    if (pointsOnlyPoints > bal) return { errorStatus: 400, error: `ポイントが不足しています（必要 ${pointsOnlyPoints.toLocaleString('ja-JP')} ポイント・残高 ${bal.toLocaleString('ja-JP')} ポイント）` };
  }
  const siteTaxMode = taxModeOf(db.settings.taxMode);
  const items = [...merged.values()].map(({ prod, variant, qty, priceAdjustment, customName }) => ({
    productId: prod.id, variantId: variant.id, variantName: variant.name || '',
    name: customName || orderItemName(prod, variant), qty,
    /* §216 レジで品名を変えた分は元の品名も記録に残す */
    ...(customName ? { originalName: orderItemName(prod, variant) } : {}),
    originalUnitPrice: prod.pointsOnly ? 0 : variantEffectivePrice(variant),
    unitPrice: prod.pointsOnly ? 0 : (priceAdjustment ? priceAdjustment.unitPrice : variantEffectivePrice(variant)),
    priceAdjustment: priceAdjustment || null, image: imageUrlOrEmpty(prod.image),
    taxMode: prod.pointsOnly ? 'incl' : effectiveTaxMode(prod, siteTaxMode),
    storeOnly: !!prod.storeOnly, // §179 店頭専用商品の明細（売上記録・台帳印刷で分かるように）
    amountOnly: !!prod.amountOnly, // §202 金額バーコードの明細（在庫を減らさない）
    pointsOnly: !!prod.pointsOnly,
    requiredPoints: prod.pointsOnly ? (Number.isInteger(prod.requiredPoints) && prod.requiredPoints > 0 ? prod.requiredPoints : 0) : 0,
    packSnapshot: packSnapshotOf(prod), // 福袋・オリパの中身明細用（注文時点）
  }));
  const subtotal = items.reduce((sum, it) => sum + it.unitPrice * it.qty, 0);
  const originalSubtotal = items.reduce((sum, it) => sum + it.originalUnitPrice * it.qty, 0);
  const registerPriceAdjustmentTotal = originalSubtotal - subtotal; /* 正＝値引き、負＝値上げ */
  const adjustedItems = items.filter((it) => it.priceAdjustment);
  /* クーポン（§163）：レジでバーコードをスキャンして適用する。割引は対象小計から先に引き、
     消費税は割引後の税別分で計算し直す。使えない理由は会計前に返す */
  let couponEval = null;
  const couponBarcodeIn = String(b.couponBarcode || '').trim();
  if (couponBarcodeIn) {
    const cpn = findCouponByBarcode(couponBarcodeIn);
    if (!cpn) return { errorStatus: 404, error: 'このクーポンバーコードは見つかりませんでした' };
    couponEval = evaluateCoupon(cpn, { member, channel: 'store', items });
    if (couponEval.error) return { errorStatus: 400, error: couponEval.error };
  }
  const couponDiscount = couponEval ? couponEval.discount : 0;
  const exclBase = items.reduce((sum, it) => sum + (it.taxMode === 'excl' ? it.unitPrice * it.qty : 0), 0);
  const taxableBase = Math.max(0, exclBase - (couponEval ? couponEval.discountOnExcl : 0));
  const taxAmount = Math.floor(taxableBase / 10);
  const hasExcl = items.some((it) => it.taxMode === 'excl');
  const hasIncl = items.some((it) => it.taxMode !== 'excl');
  const taxMode = !hasExcl ? 'incl' : (!hasIncl ? 'excl' : 'mixed');
  /* §218 レジ担当：会計ごとに店員バーコード（オーナー含む）を読み取って担当を決める。
     必須設定（初期値）の間は、担当が決まっていない会計を現金・カード端末とも拒否する
     （海斗「会計する時に絶対店員バーコードを読まないと会計出来ないように」
     「でもそれだと店長以外の人がしてもそうなる」＝§217のログイン担当は取りやめ）。
     必須を切った店だけ§217どおり未読取ならログイン中の人が担当になる。
     担当名は役職ではなくその人の名前（オーナーは表示名、未設定なら「オーナー」） */
  const barcodeHandler = req ? staffBarcodeHandlerFromToken(b.handlerToken, actor, req) : null;
  if (registerHandlerBarcodeRequired() && !barcodeHandler) {
    return { errorStatus: 400, errorCode: 'register-handler-required',
      error: '店員バーコードを読み取ってください。担当が決まっていないと会計できません（名札のバーコードを読み取ると、その人の名前が担当に表示されます）' };
  }
  const registerHandler = barcodeHandler
    ? { ...barcodeHandler, via: 'barcode' }
    : (actor ? { role: actor.role, id: actor.id, name: actor.name, surname: handlerSurname(actor), givenName: actor.givenName || '', confirmedAt: null, via: 'login' } : null);
  return { member, items, subtotal, originalSubtotal, registerPriceAdjustmentTotal,
    registerHandler, checkoutActor: actor ? { role: actor.role, id: actor.id, name: actor.name } : null,
    priceAdjustedBy: adjustedItems.length && actor ? { role: actor.role, id: actor.id, name: actor.name } : null,
    priceAdjustmentLogNote: [adjustedItems.length
      ? 'レジ価格変更 ' + adjustedItems.length + '明細 ' + (registerPriceAdjustmentTotal >= 0 ? '-' : '+')
        + Math.abs(registerPriceAdjustmentTotal).toLocaleString('ja-JP') + '円' : '',
      /* §216 品名変更も操作ログに残す */
      ...items.filter((it) => it.originalName).map((it) => '品名変更 ' + it.originalName + '→' + it.name),
    ].filter(Boolean).join('／'),
    taxMode, taxableBase, taxAmount,
    total: Math.max(0, subtotal - couponDiscount + taxAmount), pointsOnlyPoints,
    coupon: couponEval ? couponEval.coupon : null, couponDiscount };
}
/* 店頭販売の確定：注文履歴に店頭販売（channel='store'・ステータス完了）として記録し、
   在庫を減らして、会員が紐付いていれば購入金額（税込合計）に応じてポイントを付与する。
   確定直前に在庫を再確認し、不足していれば何も変更せずに { error } を返す
   （Stripe Terminal の支払い待ちの間に在庫が動いた場合の二重販売防止） */
function finalizeRegisterSale(prep, paymentMethod, paymentIds) {
  const stockQtyByVariant = new Map();
  for (const it of prep.items) {
    const prod = db.products.find((x) => x.id === it.productId);
    const variant = prod ? findVariant(prod, it.variantId || '') : null;
    const k = it.productId + '\u0000' + (it.variantId || '');
    const totalQty = (stockQtyByVariant.get(k) || 0) + it.qty;
    stockQtyByVariant.set(k, totalQty);
    if (!prod || !variant || (!(it.amountOnly || prod.amountOnly) && totalQty > Number(variant.stock || 0))) {
      return { error: `「${it.name}」の在庫が不足しています（在庫 ${variant ? variant.stock : 0} 点・会計 ${totalQty} 点）。数量を減らすか在庫を直してください` };
    }
  }
  const member = prep.member;
  // クーポンの使用上限を確定直前にも確認する（Terminal支払い待ちの間に上限へ達した場合）
  if (prep.coupon) {
    const ev = evaluateCoupon(prep.coupon, { member, channel: 'store', items: prep.items });
    if (ev.error) return { error: ev.error };
  }
  const pointsOnlyPoints = Math.max(0, parseInt(prep.pointsOnlyPoints, 10) || 0);
  if (pointsOnlyPoints > 0 && (!member || pointBalanceOf(member.id) < pointsOnlyPoints)) {
    return { error: 'ポイント残高が不足しているため、ポイント限定商品を交換できません' };
  }
  db.settings.orderSeq += 1;
  const order = {
    id: uid(), number: 'POS-' + String(db.settings.orderSeq).padStart(6, '0'),
    channel: 'store', // 店頭販売（オンライン注文と区別する）
    memberId: member ? member.id : null,
    memberNumber: member ? member.memberNumber : '',
    customer: member
      ? { name: member.name, email: member.email, phone: member.phone, postal: '', prefecture: '', address: '', note: '店頭販売' }
      : { name: '店頭のお客様', email: '', phone: '', postal: '', prefecture: '', address: '', note: '店頭販売' },
    items: prep.items,
    deliveryMethodId: null, deliveryMethodName: '店頭販売', parcelSize: '', shippingSize: '', deliveryTimeSlot: '', parcelTotalQty: 0, parcelSizeUnits: 0, parcelSmallQty: 0, parcelSmallUnits: 0, effectiveParcelSize: '', // 店頭販売はサイズアップ・配送希望時間帯の対象外
    subtotal: prep.subtotal, originalSubtotal: prep.originalSubtotal,
    registerPriceAdjustmentTotal: prep.registerPriceAdjustmentTotal,
    priceAdjustedBy: prep.priceAdjustedBy || null,
    registerHandler: prep.registerHandler ? { role: prep.registerHandler.role, id: prep.registerHandler.id, name: prep.registerHandler.name, surname: handlerSurname(prep.registerHandler), givenName: prep.registerHandler.givenName || '', confirmedAt: prep.registerHandler.confirmedAt || null, via: prep.registerHandler.via || 'barcode' } : null, /* §218 記録はフルネーム＋苗字（上部・レシートは苗字だけ） */
    shippingFee: 0, packingFee: 0, packingBreakdown: null,
    taxMode: prep.taxMode, taxableBase: prep.taxableBase,
    taxAmount: prep.taxAmount, total: prep.total,
    status: '完了', // 店頭で受け渡し済みのため完了として履歴に入る
    payMethod: 'store', paymentMethod,
    paid: true, paidAt: new Date().toISOString(), stripeSessionId: null,
    stripePaymentIntentId: (paymentIds && paymentIds.stripePaymentIntentId) || null, stripeRefundId: null,
    squarePaymentLinkId: null, squareOrderId: null,
    squarePaymentId: (paymentIds && paymentIds.squarePaymentId) || null, squarePaymentLinkUrl: null, squareRefundId: null,
    stockDeducted: false,
    pointsGranted: 0, pointEntryId: null, pointsUsed: 0, pointsOnlyPoints,
    coupon: prep.coupon ? couponSnapshot(prep.coupon, prep.couponDiscount) : null,
    couponDiscount: Math.max(0, parseInt(prep.couponDiscount, 10) || 0),
    packedAt: null, // 店頭販売は梱包作業の対象外（項目だけ揃える）
    shipMemo: '', trackingNumber: '', trackingCarrier: '', createdAt: new Date().toISOString(),
  };
  deductStock(order);
  db.orders.push(order);
  if (prep.coupon) recordCouponUsage(prep.coupon, order, member, prep.couponDiscount, 'store');
  // ポイント限定商品の交換分を差し引く（付与はお金で払った分だけ）
  if (pointsOnlyPoints > 0 && member) {
    addPointEntry(member, 'use', -pointsOnlyPoints, null, 'ポイント限定商品と交換（店頭） ' + order.number, null);
  }
  // ポイント付与：購入金額（税込合計）に対して、その会員のランクのレートで付与する
  const settings = pointSettingsView(member, order.id); // この販売自体でランクアップしても前のランクのレート
  let granted = 0;
  if (member && settings.enabled) {
    granted = Math.floor(prep.total / settings.earnAmount) * settings.earnPoints;
    if (granted >= 1) {
      const entry = addPointEntry(member, 'grant', granted, prep.total, '店頭販売 ' + order.number, settings);
      order.pointsGranted = granted;
      order.pointEntryId = entry.id;
    } else granted = 0;
  }
  // CloudPRNT レシートプリンターが有効なら、会計確定と同時にレシートを印刷キューへ入れる
  // （無効なら enqueuePrintJob が null を返して何もしない。ブラウザ印刷は従来どおり）
  try {
    const receiptOpts = { pointsGranted: granted, pointBalance: member ? pointBalanceOf(member.id) : null };
    const built = buildOrderReceipt(order, receiptOpts);
    enqueuePrintJob('receipt', 'pos-receipt', 'レシート ' + order.number, built.buffer, built.textPreview);
    // 店頭レシートの店用控え設定が有効なときだけ、店用控えも続けてキューへ入れる（初期値は無効＝1枚）
    if (registerReceiptStoreCopyEnabled()) {
      const copyBuilt = buildOrderReceipt(order, { ...receiptOpts, copyLabel: '店用控え' });
      enqueuePrintJob('receipt', 'pos-receipt', 'レシート（店用控え） ' + order.number, copyBuilt.buffer, copyBuilt.textPreview);
    }
  } catch (e) { console.error('CloudPRNTレシートのキュー投入に失敗しました:', e); }
  const drawerJob = maybeKickDrawerForCashSale(order); // 現金販売でレジを開く（失敗しても会計は止めない）
  ensureCashRegister();
  const cashDenominationPrompt = !!db.settings.cashRegister.denominationPromptOnCashSale
    && paymentMethod === '現金' && yen(order.total) > 0;
  linkOrderPaid(order); linkPushOrderStock(order);
  // 店頭販売で売り切れて満たせなくなった未払い注文は強制キャンセルする
  cancelUnfulfillableUnpaidOrders(order.id);
  consumeStaffBarcodeHandler(prep.registerHandler); /* §204 担当確認は会計1回分で使い切る */
  saveDB();
  return {
    order,
    member: member ? adminMemberView(member) : null,
    points: member ? { granted, balance: pointBalanceOf(member.id), settings } : null,
    drawerKickQueued: !!drawerJob, cashDenominationPrompt, cashSaleAmount: yen(order.total),
  };
}
route('POST', '/api/admin/register/sale', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  const paymentMethod = b.paymentMethod === undefined ? '現金' : String(b.paymentMethod);
  if (!STORE_PAYMENT_METHODS.includes(paymentMethod)) return send(res, 400, { ok: false, error: '支払い方法が不正です' });
  const prep = prepareRegisterSale(b, req.adminActor, req);
  if (prep.error) return send(res, prep.errorStatus || 400, { ok: false, error: prep.error, code: prep.errorCode || undefined });
  const done = finalizeRegisterSale(prep, paymentMethod, null);
  if (done.error) return send(res, 400, { ok: false, error: done.error });
  req.adminLogNote = '店頭レジ会計 ' + done.order.number + ' ' + yen(done.order.total).toLocaleString('ja-JP') + '円（' + paymentMethod + '）担当：'
    + (done.order.registerHandler ? done.order.registerHandler.name : '担当者未記録')
    + (prep.priceAdjustmentLogNote ? '／' + prep.priceAdjustmentLogNote : '');
  send(res, 200, { ok: true, order: orderAdminView(done.order, req.adminActor), member: done.member, points: done.points, drawerKickQueued: !!done.drawerKickQueued, cashDenominationPrompt: !!done.cashDenominationPrompt, cashSaleAmount: done.cashSaleAmount });
});
/* ---- Stripe Terminal（店頭カード決済・Reader S700等のサーバー主導型） ----
   店頭レジの合計金額で PaymentIntent（card_present）を作成し、登録済みリーダーへ
   送信する。支払いが成功したときだけ店頭販売を確定する（在庫・ポイント・売上記録）。
   失敗・キャンセル・タイムアウトでは何も変更せず、明細はそのまま再試行できる。
   二重送信・二重課金防止：画面側が会計ごとに発行する checkoutKey を冪等キーに使い、
   同じキーの再送は同じチェックアウトを返す。カード情報はサーバーを通らない */
const terminalCheckouts = new Map(); // checkoutKey -> チェックアウト状態（メモリ上のみ）
const TERMINAL_MIN_AMOUNT = 50; // Stripeの日本円の最低請求額（円）
function terminalErrorMessage(e) {
  const code = e && e.code ? String(e.code) : '';
  const msg = e && e.message ? String(e.message) : '';
  if (code === 'resource_missing' || /no such/i.test(msg)) return 'Stripeに登録されたリーダー／所在地が見つかりません。Stripe設定で登録内容を確認してください';
  if (/offline/i.test(msg) || code === 'terminal_reader_offline') return 'カードリーダーがオフラインです。電源とWi-Fi接続を確認してください';
  if (/busy/i.test(msg)) return 'カードリーダーが他の処理中です。少し待ってからもう一度お試しください';
  if (e && e.type === 'StripeAuthenticationError') return 'Stripeキーが正しくありません。Stripe設定を確認してください';
  if (e && e.type === 'StripeConnectionError') return 'Stripeに接続できませんでした。ネットワークを確認して、もう一度お試しください';
  return 'Stripeでエラーが発生しました：' + (msg || '不明なエラー');
}
function terminalCheckoutView(c) {
  return {
    checkoutKey: c.key, provider: c.provider || 'stripe', paymentIntentId: c.paymentIntentId || null, amount: c.amount,
    status: c.status, // waiting（端末で支払い待ち）/ processing / succeeded / failed / canceled
    message: c.message || '',
    order: c.order ? orderAdminView(c.order) : null,
    member: c.member || null, points: c.points || null,
  };
}
/* チェックアウトの現在状態をStripeに問い合わせ、成功していれば店頭販売を確定する（1回だけ）。
   確定時に在庫不足だった場合は自動で返金し、販売は記録しない */
/* §186 Square Terminal チェックアウトの状態確認。COMPLETED で販売を確定し、
   在庫不足で確定できない場合は Square へ自動返金する */
async function refreshSquareTerminalCheckout(c) {
  let data;
  try { data = await squareApi('GET', '/v2/terminals/checkouts/' + encodeURIComponent(c.squareCheckoutId)); }
  catch (e) { c.message = squareErrorMessage(e); return c; }
  const checkout = data && data.checkout;
  if (!checkout) { c.message = 'Square Terminalの状態を取得できませんでした'; return c; }
  if (checkout.status === 'COMPLETED') {
    const paymentId = (checkout.payment_ids && checkout.payment_ids[0]) || null;
    if (!c.order) {
      const done = finalizeRegisterSale(c.prep, TERMINAL_PAYMENT_METHOD_SQUARE, { squarePaymentId: paymentId });
      if (done.error) {
        try {
          const refund = await squareRefund(paymentId, c.amount, 'pos-terminal-stock-refund-' + c.key);
          c.status = 'failed';
          c.message = '支払いは完了しましたが、' + done.error + ' 代金は自動で返金しました（返金ID：' + refund.id + '）。';
        } catch (e2) {
          c.status = 'failed';
          c.message = '支払いは完了しましたが在庫不足で販売を確定できず、自動返金も失敗しました。Squareダッシュボードで返金してください（決済ID：' + paymentId + '）。';
        }
        return c;
      }
      c.order = done.order; c.member = done.member; c.points = done.points;
      logAdminOperation(c.prep.checkoutActor || null, 'POST', '/api/admin/register/terminal/checkout', 200,
        '店頭レジ会計 ' + done.order.number + ' ' + yen(done.order.total).toLocaleString('ja-JP') + '円（カード端末）担当：'
        + (done.order.registerHandler ? done.order.registerHandler.name : '担当者未記録'));
    }
    c.status = 'succeeded'; c.message = '';
    return c;
  }
  if (checkout.status === 'CANCELED') {
    c.status = 'canceled';
    c.message = checkout.cancel_reason === 'TIMED_OUT'
      ? '端末の支払いが時間切れでキャンセルされました。明細はそのままです。もう一度お試しください'
      : '支払いがキャンセルされました。明細はそのままです';
    return c;
  }
  c.status = checkout.status === 'IN_PROGRESS' ? 'processing' : 'waiting';
  return c;
}
function squareErrorMessage(e) {
  const msg = e && e.message ? String(e.message) : '';
  if (e && (e.squareStatus === 401 || e.squareStatus === 403)) return 'Squareアクセストークンが正しくありません。Square設定を確認してください';
  if (/device|terminal/i.test(msg) && /not found|unavailable|offline/i.test(msg)) return 'Square Terminalが見つからないかオフラインです。電源とWi-Fi接続、ペアリングを確認してください';
  return 'Squareでエラーが発生しました：' + (msg || '不明なエラー');
}
async function refreshTerminalCheckout(c) {
  if (c.status === 'succeeded' || c.status === 'failed' || c.status === 'canceled') return c;
  if (c.provider === 'square') return refreshSquareTerminalCheckout(c);
  const stripe = stripeTerminalClient() || stripeClientForKey(stripeKeySource().key);
  if (!stripe) { c.status = 'failed'; c.message = 'Stripeキーが設定されていません'; return c; }
  let pi;
  try { pi = await stripe.paymentIntents.retrieve(c.paymentIntentId); }
  catch (e) { c.message = terminalErrorMessage(e); return c; } // 一時的な取得失敗では状態を確定させない
  if (pi.status === 'succeeded') {
    if (!c.order) {
      const done = finalizeRegisterSale(c.prep, TERMINAL_PAYMENT_METHOD, { stripePaymentIntentId: pi.id });
      if (done.error) {
        // 支払い済みなのに在庫不足で確定できない場合は、自動返金して販売を記録しない
        try {
          const refund = await stripe.refunds.create(
            { payment_intent: pi.id, reason: 'requested_by_customer' },
            { idempotencyKey: 'pos-terminal-stock-refund-' + c.key });
          c.status = 'failed';
          c.message = '支払いは完了しましたが、' + done.error + ' 代金は自動で返金しました（返金ID：' + refund.id + '）。';
        } catch (e2) {
          c.status = 'failed';
          c.message = '支払いは完了しましたが在庫不足で販売を確定できず、自動返金も失敗しました。Stripeダッシュボードで返金してください（決済ID：' + pi.id + '）。';
        }
        return c;
      }
      c.order = done.order; c.member = done.member; c.points = done.points;
      logAdminOperation(c.prep.checkoutActor || null, 'POST', '/api/admin/register/terminal/checkout', 200,
        '店頭レジ会計 ' + done.order.number + ' ' + yen(done.order.total).toLocaleString('ja-JP') + '円（カード端末）担当：'
        + (done.order.registerHandler ? done.order.registerHandler.name : '担当者未記録'));
    }
    c.status = 'succeeded'; c.message = '';
    return c;
  }
  if (pi.status === 'canceled') { c.status = 'canceled'; c.message = '支払いがキャンセルされました'; return c; }
  if (pi.status === 'processing') { c.status = 'processing'; return c; }
  // requires_payment_method / requires_confirmation など：リーダーのアクション結果を見る
  try {
    const reader = await stripe.terminal.readers.retrieve(c.readerId);
    const action = reader && reader.action;
    if (action && action.status === 'failed') {
      const failure = action.failure_message || (pi.last_payment_error && pi.last_payment_error.message) || '';
      c.status = 'failed';
      c.message = 'カード決済が完了しませんでした' + (failure ? '（' + failure + '）' : '') + '。明細はそのままです。もう一度お試しください';
      return c;
    }
    if (action && action.status === 'in_progress') { c.status = 'waiting'; return c; }
  } catch (e) { /* リーダー取得の失敗は致命的でないため、支払い待ちのままにする */ }
  if (pi.last_payment_error && pi.status === 'requires_payment_method') {
    c.status = 'failed';
    c.message = 'カード決済が完了しませんでした（' + (pi.last_payment_error.message || 'カードが利用できませんでした') + '）。明細はそのままです。もう一度お試しください';
    return c;
  }
  c.status = 'waiting';
  return c;
}
route('POST', '/api/admin/register/terminal/checkout', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  const checkoutKey = String(b.checkoutKey || '').trim();
  if (!/^[A-Za-z0-9_-]{8,80}$/.test(checkoutKey)) return send(res, 400, { ok: false, error: '会計キーが不正です。画面を再読み込みしてください' });
  // 同じ会計キーの再送（連打・通信再送）は既存チェックアウトを返す（二重課金防止）
  const existing = terminalCheckouts.get(checkoutKey);
  if (existing) {
    await refreshTerminalCheckout(existing);
    return send(res, 200, { ok: true, checkout: terminalCheckoutView(existing) });
  }
  // 別の会計が支払い待ちの間は新しいカード会計を始めない（リーダーは1台前提）
  for (const c of terminalCheckouts.values()) {
    if (c.status === 'waiting' || c.status === 'processing') {
      return send(res, 409, { ok: false, error: '別のカード会計が支払い待ちです。端末の支払いを完了するか、キャンセルしてからお試しください' });
    }
  }
  const provider = paymentProvider();
  /* §218 担当（店員バーコード）の確認を端末設定の確認より先に行い、
     担当なしのカード会計は理由が分かる形で拒否する */
  const prep = prepareRegisterSale(b, req.adminActor, req);
  if (prep.error) return send(res, prep.errorStatus || 400, { ok: false, error: prep.error, code: prep.errorCode || undefined });
  if (!terminalConfigured()) {
    return send(res, 400, { ok: false, error: provider === 'square'
      ? 'Square Terminalが設定されていません。店舗情報のSquare設定で、Terminalを有効にして端末をペアリングしてください'
      : 'Stripe Terminalが設定されていません。店舗情報のStripe設定で、Terminalを有効にしてリーダーを登録してください' });
  }
  req.adminLogNote = '店頭レジ カード会計開始 ' + yen(prep.total).toLocaleString('ja-JP') + '円 担当：'
    + (prep.registerHandler ? prep.registerHandler.name : '担当者未記録')
    + (prep.priceAdjustmentLogNote ? '／' + prep.priceAdjustmentLogNote : '');
  const minAmount = provider === 'square' ? 1 : TERMINAL_MIN_AMOUNT;
  if (prep.total < minAmount) {
    return send(res, 400, { ok: false, error: `${paymentProviderName(provider)} Terminalの最低請求額は${minAmount}円です（合計 ${prep.total} 円）。現金など他の支払い方法をお使いください` });
  }
  if (provider === 'square') {
    let data;
    try {
      data = await squareApi('POST', '/v2/terminals/checkouts', {
        idempotency_key: 'pos-terminal-' + checkoutKey,
        checkout: {
          amount_money: { amount: prep.total, currency: 'JPY' },
          device_options: { device_id: db.settings.squareTerminalDeviceId, skip_receipt_screen: false },
          reference_id: checkoutKey.slice(0, 40),
          note: (db.settings.shopName || 'カードショップ') + ' 店頭販売',
          payment_options: { autocomplete: true },
        },
      });
    } catch (e) { return send(res, 502, { ok: false, error: squareErrorMessage(e) }); }
    const checkout = data && data.checkout;
    if (!checkout || !checkout.id) return send(res, 502, { ok: false, error: 'Square Terminalへ金額を送れませんでした' });
    const c = {
      key: checkoutKey, provider: 'square', squareCheckoutId: checkout.id, paymentIntentId: null,
      amount: prep.total, prep, status: 'waiting', message: '', order: null, member: null, points: null,
      createdAt: Date.now(),
    };
    terminalCheckouts.set(checkoutKey, c);
    if (checkout.status === 'COMPLETED' || checkout.status === 'CANCELED') await refreshTerminalCheckout(c);
    return send(res, 200, { ok: true, checkout: terminalCheckoutView(c) });
  }
  const stripe = stripeTerminalClient();
  const readerId = db.settings.stripeTerminalReaderId;
  // 先にリーダーの状態を確認し、オフラインなら決済を作らずに理由を返す
  let reader;
  try { reader = await stripe.terminal.readers.retrieve(readerId); }
  catch (e) { return send(res, 502, { ok: false, error: terminalErrorMessage(e) }); }
  if (reader && reader.status === 'offline') {
    return send(res, 502, { ok: false, error: 'カードリーダーがオフラインです。電源とWi-Fi接続を確認してください' });
  }
  let pi;
  try {
    pi = await stripe.paymentIntents.create({
      amount: prep.total, currency: 'jpy',
      payment_method_types: ['card_present'], capture_method: 'automatic',
      description: (db.settings.shopName || 'カードショップ') + ' 店頭販売',
      metadata: { source: 'pos-register', checkout_key: checkoutKey },
    }, { idempotencyKey: 'pos-terminal-pi-' + checkoutKey });
  } catch (e) { return send(res, 502, { ok: false, error: terminalErrorMessage(e) }); }
  const c = {
    key: checkoutKey, provider: 'stripe', paymentIntentId: pi.id, readerId, amount: prep.total,
    prep, status: 'waiting', message: '', order: null, member: null, points: null,
    createdAt: Date.now(),
  };
  terminalCheckouts.set(checkoutKey, c);
  try {
    await stripe.terminal.readers.processPaymentIntent(readerId, { payment_intent: pi.id });
  } catch (e) {
    c.status = 'failed'; c.message = terminalErrorMessage(e);
    // 端末へ送れなかった決済は、後から課金されないよう取り消しておく
    try { await stripe.paymentIntents.cancel(pi.id); } catch {}
    return send(res, 502, { ok: false, error: c.message, checkout: terminalCheckoutView(c) });
  }
  send(res, 200, { ok: true, checkout: terminalCheckoutView(c) });
});
route('GET', '/api/admin/register/terminal/checkout/:key', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const c = terminalCheckouts.get(String(p.key || ''));
  if (!c) return send(res, 404, { ok: false, error: '会計情報が見つかりません。もう一度会計してください' });
  await refreshTerminalCheckout(c);
  send(res, 200, { ok: true, checkout: terminalCheckoutView(c) });
});
route('POST', '/api/admin/register/terminal/checkout/:key/cancel', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const c = terminalCheckouts.get(String(p.key || ''));
  if (!c) return send(res, 404, { ok: false, error: '会計情報が見つかりません' });
  await refreshTerminalCheckout(c);
  if (c.status === 'succeeded') {
    return send(res, 200, { ok: true, checkout: terminalCheckoutView(c), note: '支払いが完了していたため、会計を確定しました' });
  }
  if (c.status === 'failed' || c.status === 'canceled') {
    return send(res, 200, { ok: true, checkout: terminalCheckoutView(c) });
  }
  if (c.provider === 'square') {
    try { await squareApi('POST', '/v2/terminals/checkouts/' + encodeURIComponent(c.squareCheckoutId) + '/cancel', {}); } catch {}
  } else {
    const stripe = stripeTerminalClient() || stripeClientForKey(stripeKeySource().key);
    if (stripe) {
      try { await stripe.terminal.readers.cancelAction(c.readerId); } catch {}
      try { await stripe.paymentIntents.cancel(c.paymentIntentId); } catch {}
    }
  }
  // キャンセル直前に支払いが完了していた場合は、確定側に倒す
  await refreshTerminalCheckout(c);
  if (c.status !== 'succeeded') { c.status = 'canceled'; c.message = '支払いをキャンセルしました。明細はそのままです'; }
  send(res, 200, { ok: true, checkout: terminalCheckoutView(c) });
});
/* 店頭販売の取消（店舗管理のみ）：在庫を戻し、付与したポイントを取り消して
   ステータスをキャンセルにする。ポイントは全額を取り消すため、既に使われていた場合は
   残高がマイナスになることがある（次回以降の付与で相殺される）。退会済み会員は
   退会時に残高が失効済みのため、二重取消を避けてポイント取消を行わない。
   カード端末で支払われた販売は、先に決済サービスへ返金を試み、返金に失敗したら
   取消自体を行わずに理由を返す（返金なしで在庫だけ戻る状態を作らない） */
route('POST', '/api/admin/register/sale/:id/void', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const o = db.orders.find((x) => x.id === p.id);
  if (!o || o.channel !== 'store') return send(res, 404, { ok: false, error: '店頭販売の記録が見つかりません' });
  if (o.status === 'キャンセル') return send(res, 400, { ok: false, error: 'この店頭販売は既に取消済みです' });
  let refund = null;
  if (o.squarePaymentId && !o.squareRefundId) {
    if (!squareTokenSource().token) return send(res, 400, { ok: false, error: 'Squareアクセストークンが設定されていないため返金できません。Square設定を確認してから取り消してください' });
    try {
      refund = await squareRefund(o.squarePaymentId, o.total, 'pos-void-refund-' + o.id);
    } catch (e) {
      return send(res, 502, { ok: false, error: 'Squareへの返金に失敗したため、取消を行いませんでした。' + squareErrorMessage(e) });
    }
    o.squareRefundId = refund.id;
    o.refundedAt = new Date().toISOString();
  }
  if (o.stripePaymentIntentId && !o.stripeRefundId) {
    const stripe = stripeClientForKey(stripeKeySource().key);
    if (!stripe) return send(res, 400, { ok: false, error: 'Stripeキーが設定されていないため返金できません。Stripe設定を確認してから取り消してください' });
    try {
      refund = await stripe.refunds.create(
        { payment_intent: o.stripePaymentIntentId, reason: 'requested_by_customer' },
        { idempotencyKey: 'pos-void-refund-' + o.id });
    } catch (e) {
      return send(res, 502, { ok: false, error: 'Stripeへの返金に失敗したため、取消を行いませんでした。' + terminalErrorMessage(e) });
    }
    o.stripeRefundId = refund.id;
    o.refundedAt = new Date().toISOString();
  }
  // 返金待ちの間に別のスタッフが取消済みなら、ポイント・在庫を二重に戻さない（§155）
  if (o.status === 'キャンセル') return send(res, 409, { ok: false, code: 'conflict', error: 'この店頭販売は既に取消済みです' });
  restoreStock(o);
  releaseCouponUsage(o); // クーポンの使用回数も戻す（§163）
  o.status = 'キャンセル';
  o.voidedAt = new Date().toISOString();
  let pointsReversed = 0;
  const member = o.memberId ? db.members.find((x) => x.id === o.memberId) : null;
  if (member && !member.withdrawn && Number(o.pointsGranted) > 0) {
    pointsReversed = Number(o.pointsGranted);
    addPointEntry(member, 'adjust', -pointsReversed, null, '店頭販売取消 ' + o.number, null);
  }
  o.pointsReversed = pointsReversed;
  // ポイント限定商品の交換分は返還する
  const pointsOnlyBack = orderPointsOnlyPoints(o);
  if (member && !member.withdrawn && pointsOnlyBack > 0) {
    addPointEntry(member, 'adjust', pointsOnlyBack, null, 'ポイント返還（店頭販売取消） ' + o.number, null);
  }
  // 金種記録済みの現金販売を取り消したら、同じ金種で引き出しとして戻す（残高を合わせる）
  ensureCashRegister();
  const saleEntry = db.cashEntries.find((e) => e.type === 'sale' && e.orderId === o.id);
  if (saleEntry && !db.cashEntries.some((e) => e.type === 'sale-void' && e.orderId === o.id)) {
    db.cashEntries.push({
      id: uid(), createdAt: new Date().toISOString(), type: 'sale-void', direction: 'out',
      amount: saleEntry.amount, denominations: { ...saleEntry.denominations },
      orderId: o.id, orderNumber: o.number || '', note: '店頭販売取消 ' + (o.number || ''),
    });
  }
  linkOrderReversed(o); linkPushOrderStock(o);
  saveDB();
  send(res, 200, {
    ok: true, order: orderAdminView(o, req.adminActor), pointsReversed,
    refunded: !!(o.stripeRefundId || o.squareRefundId), stripeRefundId: o.stripeRefundId || null, squareRefundId: o.squareRefundId || null,
    member: member ? adminMemberView(member) : null,
    balance: member ? pointBalanceOf(member.id) : null,
  });
});
function productFromBody(b, base) {
  const p = base || {};
  if (b.name !== undefined) p.name = String(b.name).trim();
  if (b.category !== undefined) p.category = String(b.category).trim();
  if (b.rarity !== undefined) p.rarity = String(b.rarity).trim().slice(0, 100);
  if (b.productCode !== undefined) p.productCode = String(b.productCode).trim().slice(0, 100);
  if (b.series !== undefined) p.series = String(b.series).trim().slice(0, 100);
  if (b.variants !== undefined) {
    // 状態別価格・在庫（検証は呼び出し側の validateProductLimits で済ませる）
    const parsed = parseVariantsInput(b.variants, p);
    if (!parsed.error) p.variants = parsed.variants;
  } else if (b.price !== undefined || b.salePrice !== undefined || b.stock !== undefined || b.condition !== undefined) {
    // 旧形式（単一価格・在庫・状態）：先頭状態へ反映する（単一状態商品は従来どおり）
    ensureProductVariants(p);
    const v = p.variants[0];
    if (b.price !== undefined) v.price = yen(b.price);
    if (b.salePrice !== undefined) v.salePrice = optPriceOrNull(b.salePrice);
    if (b.stock !== undefined) v.stock = Math.max(0, parseInt(b.stock, 10) || 0);
    if (b.condition !== undefined && p.variants.length === 1) v.name = String(b.condition).trim().slice(0, 50);
  }
  if (Array.isArray(p.variants) && p.variants.length) syncProductAggregates(p);
  if (b.description !== undefined) p.description = String(b.description);
  if (b.newBadge !== undefined) {
    if (!b.newBadge) { p.newBadge = false; p.newBadgeAt = null; }
    else {
      // 期限切れ・未設定から付け直した時だけ3日の起点を更新する（表示中の編集では延ばさない）
      if (!newBadgeEffective(p)) p.newBadgeAt = new Date().toISOString();
      p.newBadge = true;
    }
  }
  if (b.parcelSize !== undefined && parcelSizeOf(b.parcelSize)) {
    p.parcelSize = b.parcelSize;
    p.noSmallDelivery = p.parcelSize !== 'small'; // 小型配送不可フラグと常に同期する
  } else if (b.noSmallDelivery !== undefined) {
    p.noSmallDelivery = !!b.noSmallDelivery;
    p.parcelSize = p.noSmallDelivery ? '60' : 'small'; // 旧クライアント互換
  }
  if (b.taxMode !== undefined) p.taxMode = productTaxModeOf(b.taxMode);
  if (b.maxQtyPerOrder !== undefined) p.maxQtyPerOrder = (b.maxQtyPerOrder === '' || b.maxQtyPerOrder === null) ? 0 : Number(b.maxQtyPerOrder);
  if (b.maxQtyPerMember !== undefined) p.maxQtyPerMember = (b.maxQtyPerMember === '' || b.maxQtyPerMember === null) ? 0 : Number(b.maxQtyPerMember);
  if (b.minRank !== undefined) p.minRank = isValidMinRank(b.minRank) ? b.minRank : '';
  if (b.smallDeliveryQtyThreshold !== undefined) p.smallDeliveryQtyThreshold = (b.smallDeliveryQtyThreshold === '' || b.smallDeliveryQtyThreshold === null) ? 0 : Number(b.smallDeliveryQtyThreshold);
  if (b.packingFeeMode !== undefined) p.packingFeeMode = productPackingModeOf(b.packingFeeMode);
  if (b.packingFee !== undefined) p.packingFee = (b.packingFee === '' || b.packingFee === null) ? 0 : Number(b.packingFee);
  if (b.allowedDeliveryMethodIds !== undefined) p.allowedDeliveryMethodIds = normalizeAllowedDeliveryMethodIds(b.allowedDeliveryMethodIds);
  if (b.pointsOnly !== undefined) p.pointsOnly = !!b.pointsOnly;
  if (b.requiredPoints !== undefined) p.requiredPoints = (b.requiredPoints === '' || b.requiredPoints === null) ? 0 : Number(b.requiredPoints);
  if (b.productType !== undefined) p.productType = PRODUCT_TYPES.includes(b.productType) ? b.productType : '';
  if (b.packTotal !== undefined) p.packTotal = Number(b.packTotal||0);
  if (b.packContents !== undefined) { const pc=parsePackContents(b.packContents); if(!pc.error)p.packContents=pc.contents; }
  if (b.packMinGuarantee !== undefined) p.packMinGuarantee = Number(b.packMinGuarantee||0);
  if (b.packContents !== undefined && p.productType && productStockTotal(p)>=(Number(p.packTotal)||0)) delete p.packContentsRemaining;
  if (b.lastOnePrize !== undefined) { const lp=parseLastOnePrize(b.lastOnePrize); if(!lp.error)p.lastOnePrize=lp.prize; }
  if (!p.productType) { p.packTotal=0; p.packContents=[]; p.packContentsRemaining=[]; p.packMinGuarantee=0; p.lastOnePrize=null; }
  else if (p.productType==='fukubukuro') { p.packContents=(p.packContents||[]).map(t=>({...t,isHit:false})); p.packContentsRemaining=[]; p.packMinGuarantee=0; p.lastOnePrize=null; }
  else if (!Number.isInteger(p.packTotal)||p.packTotal<productStockTotal(p)) p.packTotal=productStockTotal(p);
  if (b.active !== undefined) p.active = !!b.active;
  /* §179 店頭専用：リストに載せないため公開状態は常に停止に固定し、
     新着バッジも付けない。解除（storeOnly:false）後は通常商品として公開できる */
  if (b.storeOnly !== undefined) p.storeOnly = !!b.storeOnly;
  if (b.amountOnly !== undefined) p.amountOnly = !!b.amountOnly;
  /* §202 金額バーコード：金額だけの店頭専用。在庫・公開・ポイント限定・オリパ福袋にはしない */
  if (p.amountOnly) {
    p.storeOnly = true; p.active = false; p.newBadge = false; p.newBadgeAt = null;
    p.pointsOnly = false; p.requiredPoints = 0; p.productType = '';
    p.packTotal = 0; p.packContents = []; p.packContentsRemaining = []; p.packMinGuarantee = 0; p.lastOnePrize = null;
    if (Array.isArray(p.variants)) for (const v of p.variants) v.stock = 0;
    p.stock = 0;
    if (!p.category) p.category = '金額バーコード';
  }
  if (p.storeOnly) { p.active = false; p.newBadge = false; p.newBadgeAt = null; }
  return p;
}
/* 個数制限・ランク制限・梱包料金の入力検証（不正値は保存前に400で弾く） */
function validateProductLimits(b, base) {
  if (b.variants !== undefined) {
    const parsed = parseVariantsInput(b.variants, base || {});
    if (parsed.error) return parsed.error;
  }
  for (const k of ['maxQtyPerOrder', 'maxQtyPerMember', 'smallDeliveryQtyThreshold']) {
    if (b[k] !== undefined && b[k] !== '' && b[k] !== null) {
      const v = Number(b[k]);
      if (!Number.isInteger(v) || v < 0 || v > 9999) return '個数制限・小型配送不可の個数は0〜9,999の整数で入力してください（0＝制限なし）';
    }
  }
  if (b.minRank !== undefined && !isValidMinRank(b.minRank)) return 'ランク制限の設定が不正です';
  if (b.packingFeeMode !== undefined && !PRODUCT_PACKING_MODES.includes(b.packingFeeMode)) return '梱包料金の区分が不正です';
  if (b.parcelSize !== undefined && !parcelSizeOf(b.parcelSize)) return '荷物サイズが不正です';
  if (b.packingFee !== undefined && b.packingFee !== '' && b.packingFee !== null && !isValidPackingFee(Number(b.packingFee))) {
    return '梱包料金は0〜999,999円の整数で入力してください';
  }
  if (b.requiredPoints !== undefined && b.requiredPoints !== '' && b.requiredPoints !== null) {
    const v = Number(b.requiredPoints);
    if (!Number.isInteger(v) || v < 0 || v > 10000000) return '必要ポイント数は0〜10,000,000の整数で入力してください';
  }
  if (b.pointsOnly === true) {
    const v = Number(b.requiredPoints);
    if (!Number.isInteger(v) || v < 1) return 'ポイント限定商品には必要ポイント数（1以上）を入力してください';
  }
  if (b.allowedDeliveryMethodIds !== undefined && b.allowedDeliveryMethodIds !== null) {
    if (!Array.isArray(b.allowedDeliveryMethodIds)
      || b.allowedDeliveryMethodIds.some((id) => typeof id !== 'string'
        || !(db.settings.deliveryMethods || []).some((d) => d && d.id === id))) {
      return '発送できる配送方法の設定が不正です';
    }
  }
  if (b.productType !== undefined && !PRODUCT_TYPES.includes(b.productType)) return '商品区分が不正です';
  if (b.storeOnly === true && b.productType) return '店頭専用商品はオリパ・福袋にはできません（通常商品として登録してください）';
  if (b.amountOnly === true && b.productType) return '金額バーコードはオリパ・福袋にはできません';
  if (b.amountOnly === true && b.pointsOnly === true) return '金額バーコードはポイント限定商品にはできません';
  if (b.productType) {
    const total=Number(b.packTotal);
    if(!Number.isInteger(total)||total<1||total>999999)return b.productType==='fukubukuro'?'福袋の個数は1以上の整数で入力してください':'全口数は1以上の整数で入力してください';
    const pc=parsePackContents(b.packContents||[]); if(pc.error)return pc.error;
    if(b.productType==='oripa'&&pc.contents.reduce((a,c)=>a+c.count,0)>total)return '中身の本数の合計が全口数を超えています';
    const lp=parseLastOnePrize(b.lastOnePrize||null); if(lp.error)return lp.error;
    if(b.packMinGuarantee!==undefined&&(!Number.isInteger(Number(b.packMinGuarantee))||Number(b.packMinGuarantee)<0))return '最低保証は0以上の整数で入力してください';
    if(Array.isArray(b.variants)&&b.variants.reduce((a,v)=>a+(Number(v&&v.stock)||0),0)>total)return b.productType==='fukubukuro'?'残り個数が福袋の個数を超えています':'残り口数が全口数を超えています';
  }
  return null;
}
route('POST', '/api/admin/products', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  if (!b.name || !String(b.name).trim()) return send(res, 400, { ok: false, error: '商品名が必要です' });
  if (b.taxMode !== undefined && !PRODUCT_TAX_MODES.includes(b.taxMode)) return send(res, 400, { ok: false, error: '消費税の区分が不正です' });
  const limitErr = validateProductLimits(b, null);
  if (limitErr) return send(res, 400, { ok: false, error: limitErr });
  /* §195改良 在庫欄・棚卸し欄からの商品追加：仕入単価と保管場所も一緒に登録できる。
     仕入単価・保管場所は従来どおりオーナーのみ（スタッフが送っても反映しない） */
  const isOwner = req.adminActor && req.adminActor.role === 'owner';
  let costPrice = 0;
  if (isOwner && b.costPrice !== undefined && b.costPrice !== '' && b.costPrice !== null) {
    costPrice = Number(b.costPrice);
    if (!Number.isInteger(costPrice) || costPrice < 0 || costPrice > 100000000) return send(res, 400, { ok: false, error: '仕入単価は0以上の整数（円）で入れてください' });
  }
  const p = productFromBody(b, {
    id: uid(), name: '', category: '', rarity: '', productCode: '', series: '', price: 0, salePrice: null, stock: 0,
    condition: '', description: '', newBadge: false, noSmallDelivery: false, parcelSize: 'small', taxMode: '',
    maxQtyPerOrder: 0, maxQtyPerMember: 0, minRank: '', smallDeliveryQtyThreshold: 0,
    packingFeeMode: '', packingFee: 0, allowedDeliveryMethodIds: null, pointsOnly: false, requiredPoints: 0, productType:'', packTotal:0, packContents:[], lastOnePrize:null, active: true, storeOnly: false, image: imageUrlOrEmpty(b.image),
    createdAt: new Date().toISOString(),
  });
  // 画像URLが指定された場合は、その画像を取得して商品画像として設定する（ファイルアップロードより優先）
  if (b.imageUrl) {
    try { p.image = await fetchImageToUploads(b.imageUrl, 'product-' + p.id); }
    catch (e) { return send(res, 400, { ok: false, error: '画像URLから読み込めませんでした：' + e.message }); }
  }
  if (isOwner) {
    p.costPrice = costPrice;
    if (b.storageLocation !== undefined || b.storageCase !== undefined
      || b.storageShelfId !== undefined || b.storageCaseId !== undefined) applyStorageSelection(p, b);
  }
  if (p.amountOnly && effectivePrice(p) < 1) return send(res, 400, { ok: false, error: '金額バーコードの金額は1円以上で入れてください' });
  // 商品バーコードは登録時に自動発行する（入力での指定・変更は受け付けない）。
  // 状態ごとのバーコードもここで発行し、先頭状態が商品バーコードになる
  ensureProductVariants(p); // 先頭状態のバーコードが商品バーコードになる
  if (p.amountOnly) { for (const v of p.variants) v.stock = 0; p.stock = 0; syncProductAggregates(p); }
  db.products.push(p); saveDB();
  send(res, 200, { ok: true, product: adminProduct(p, null, req.adminActor) });
});
/* §202 金額バーコードの発行（100円・500円・1000円など金額だけ）。
   店頭専用商品（§179）の仕組みを使い、amountOnly で在庫管理から外す。
   同じ金額が既にあれば作り直さず既存を返す（二重に作らない）。
   権限は商品登録（products）。レジで読むとその金額が明細に入り、在庫は減らない */
route('POST', '/api/admin/products/amount-barcodes', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  const raw = Array.isArray(b.amounts) ? b.amounts : (b.amount !== undefined ? [b.amount] : []);
  const amounts = [...new Set(raw.map((v) => Number(v)))];
  /* §216改 発行は従来どおり金額だけ（品名は会計時にレジ明細で記入する） */
  if (!amounts.length || amounts.length > 50
    || amounts.some((v) => !Number.isInteger(v) || v < 1 || v > 99999999)) {
    return send(res, 400, { ok: false, error: '金額は1〜99,999,999円の整数で入れてください（まとめて50件まで）' });
  }
  const products = [], created = [], existing = [];
  for (const amount of amounts) {
    const wantName = amount.toLocaleString('ja-JP') + '円';
    const found = (db.products || []).find((x) => x.amountOnly && effectivePrice(x) === amount);
    if (found) { products.push(adminProduct(found, null, req.adminActor)); existing.push(amount); continue; }
    const p = productFromBody({
      name: wantName, category: '金額バーコード',
      variants: [{ name: '', price: amount, salePrice: null, stock: 0 }],
      amountOnly: true, storeOnly: true, active: false,
    }, {
      id: uid(), name: '', category: '', rarity: '', productCode: '', series: '', price: 0, salePrice: null, stock: 0,
      condition: '', description: '', newBadge: false, noSmallDelivery: false, parcelSize: 'small', taxMode: '',
      maxQtyPerOrder: 0, maxQtyPerMember: 0, minRank: '', smallDeliveryQtyThreshold: 0,
      packingFeeMode: '', packingFee: 0, allowedDeliveryMethodIds: null, pointsOnly: false, requiredPoints: 0,
      productType: '', packTotal: 0, packContents: [], lastOnePrize: null, active: false, storeOnly: true,
      amountOnly: true, costPrice: 0, storageLocation: '', storageCase: '', storageShelfId: '', storageCaseId: '',
      image: '', createdAt: new Date().toISOString(),
    });
    ensureProductVariants(p);
    for (const v of p.variants) v.stock = 0;
    p.stock = 0; syncProductAggregates(p);
    db.products.push(p);
    products.push(adminProduct(p, null, req.adminActor)); created.push(amount);
  }
  saveDB();
  req.adminLogNote = '金額バーコード発行 ' + products.map((x) => x.name + '（' + effectivePrice(x).toLocaleString('ja-JP') + '円）').join('・');
  send(res, 200, { ok: true, products, created, existing });
});
route('PUT', '/api/admin/products/:id', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const prod = db.products.find((x) => x.id === p.id);
  if (!prod) return send(res, 404, { ok: false, error: '商品が見つかりません' });
  const b = await readBody(req);
  if (b.name !== undefined && !String(b.name).trim()) return send(res, 400, { ok: false, error: '商品名が必要です' });
  if (b.taxMode !== undefined && !PRODUCT_TAX_MODES.includes(b.taxMode)) return send(res, 400, { ok: false, error: '消費税の区分が不正です' });
  const limitErr = validateProductLimits(b, prod);
  if (limitErr) return send(res, 400, { ok: false, error: limitErr });
  if (b.storeOnly === true && prod.linkKey) return send(res, 400, { ok: false, error: '買取連携の商品は店頭専用にできません（連携商品一覧で公開・非公開を切り替えてください）' });
  if (b.storeOnly === true && prod.prizeFor) return send(res, 400, { ok: false, error: '落札・当選専用商品は店頭専用にできません' });
  const priceBefore = effectivePrice(prod);
  productFromBody(b, prod);
  ensureProductVariants(prod); // 新しく増えた状態へバーコードを発行し集計値を同期する
  if (effectivePrice(prod) !== priceBefore) recordPriceChange(prod, '価格を変更', priceBefore, effectivePrice(prod));
  // 連携下書きは価格が決まるまで公開できない。価格入力で priceSet、公開操作で下書き解除
  if (prod.linkKey) {
    if (b.price !== undefined && yen(b.price) >= 1) prod.priceSet = true;
    if (Array.isArray(b.variants) && b.variants.some((v) => v && Number(v.price) >= 1)) prod.priceSet = true;
    if (prod.pointsOnly && Number.isInteger(prod.requiredPoints) && prod.requiredPoints >= 1) prod.priceSet = true;
    if (prod.active && prod.priceSet) prod.linkDraft = false;
    if (prod.active && !prod.priceSet) prod.active = false;
    if (!prod.active) prod.linkDraft = true;
  }
  // 商品バーコードは発行後に固定（編集リクエストに含まれていても変更しない）。
  // 万一バーコードが無い商品（移行漏れ）だけ、ここで発行して補う
  if (!isValidProductBarcode(prod.barcode) || db.products.some((x) => x !== prod && x.barcode === prod.barcode)) prod.barcode = nextProductBarcode();
  if (b.image !== undefined) { const v = imageUrlOrEmpty(b.image); if (prod.image && prod.image !== v) deleteUploadFile(prod.image); prod.image = v; }
  if (b.imageUrl) {
    try {
      const v = await fetchImageToUploads(b.imageUrl, 'product-' + prod.id);
      if (prod.image && prod.image !== v) deleteUploadFile(prod.image);
      prod.image = v;
    } catch (e) { return send(res, 400, { ok: false, error: '画像URLから読み込めませんでした：' + e.message }); }
  }
  // 在庫を減らす編集で満たせなくなった未払い注文は強制キャンセルする
  cancelUnfulfillableUnpaidOrders(null);
  saveDB();
  linkPushStock(prod);
  send(res, 200, { ok: true, product: adminProduct(prod, null, req.adminActor) });
});
route('DELETE', '/api/admin/products/:id', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const prod = db.products.find((x) => x.id === p.id);
  if (prod) deleteUploadFile(prod.image);
  db.products = db.products.filter((x) => x.id !== p.id);
  if (prod) linkPushStockDeleted(prod); /* §240 連携商品なら買取側表示も0点に */
  // レシート自体は店舗の記録として残し、削除した商品への紐付けだけ外す
  for (const r of ensurePurchaseReceipts()) {
    if (Array.isArray(r.productIds) && r.productIds.includes(p.id)) {
      r.productIds = r.productIds.filter((id) => id !== p.id);
      r.updatedAt = new Date().toISOString();
    }
  }
  // 削除した商品を含む未払い注文は満たせないため強制キャンセルする
  cancelUnfulfillableUnpaidOrders(null);
  saveDB();
  send(res, 200, { ok: true });
});
/* 商品の一括削除（店舗管理のみ）。{ids:[...]} で選択した商品を、{soldOut:true} で
   売り切れ（公開中・在庫0の通常商品。商品管理の「売り切れ」タブと同じ判定）を全部消す。
   安全のため、落札・当選専用商品（prizeFor）と、抽選販売中（未抽選、または抽選済みで
   当選者の購入手続きが残っている）の対象商品、開催中オークションに紐づく商品は
   消さずに skipped として理由を返す。注文履歴は明細スナップショットのまま残り、
   画像ファイルは他（残る商品・抽選・オークション・注文明細等）から参照されて
   いない場合だけ消す。レシートの商品紐付けは外し、消した商品を含む未払い注文は
   既存の商品削除と同じく強制キャンセルする */
route('POST', '/api/admin/products/bulk-delete', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  const soldOutMode = b.soldOut === true;
  if (!soldOutMode && (!Array.isArray(b.ids) || !b.ids.length || b.ids.length > 1000
    || b.ids.some((id) => typeof id !== 'string' || !id))) {
    return send(res, 400, { ok: false, error: '削除する商品を1〜1000件選んでください' });
  }
  processLotteries();
  finalizeAuctions();
  const targetIds = soldOutMode
    ? db.products.filter(selectiveIsSoldOutProduct).map((p) => p.id)
    : [...new Set(b.ids)];
  const deleted = [], skipped = [], candidateImages = [];
  const deleteIds = new Set();
  for (const id of targetIds) {
    const prod = db.products.find((x) => x.id === id);
    if (!prod) { skipped.push({ id, name: '', reason: '商品が見つかりません' }); continue; }
    if (prod.prizeFor) { skipped.push({ id, name: prod.name, reason: '落札・当選専用商品のため削除できません' }); continue; }
    const lottery = ensureLotteries().find((l) => l.productId === id && !l.cancelledAt
      && (!l.drawnAt || (l.entries || []).some((e) => e.status === 'winner' && !lotteryEntryOrder(e))));
    if (lottery) { skipped.push({ id, name: prod.name, reason: '抽選販売中のため削除できません' }); continue; }
    const auction = db.auctions.find((a) => !a.finalizedAt && (a.prizeProductId === id || a.productId === id));
    if (auction) { skipped.push({ id, name: prod.name, reason: 'オークション開催中のため削除できません' }); continue; }
    deleteIds.add(id);
    deleted.push({ id, name: prod.name });
    if (prod.image) candidateImages.push(prod.image);
  }
  if (deleteIds.size) {
    const deletedLinked = db.products.filter((x) => deleteIds.has(x.id) && x.linkKey);
    db.products = db.products.filter((x) => !deleteIds.has(x.id));
    for (const prod of deletedLinked) linkPushStockDeleted(prod); /* §240 */
    // レシート自体は店舗の記録として残し、削除した商品への紐付けだけ外す
    for (const r of ensurePurchaseReceipts()) {
      if (Array.isArray(r.productIds) && r.productIds.some((id) => deleteIds.has(id))) {
        r.productIds = r.productIds.filter((id) => !deleteIds.has(id));
        r.updatedAt = new Date().toISOString();
      }
    }
    // 削除した商品を含む未払い注文は満たせないため強制キャンセルする
    cancelUnfulfillableUnpaidOrders(null);
  }
  const extra = {};
  deleteUnreferencedUploadImages(candidateImages, extra);
  saveDB();
  send(res, 200, {
    ok: true, deleted, deletedCount: deleted.length,
    skipped, skippedCount: skipped.length,
    imageFilesDeleted: extra.imageFiles || 0,
  });
});
/* 商品画像のアップロード（base64 方式。切り取り済み画像が送られてくる） */
route('POST', '/api/admin/products/:id/image', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const prod = db.products.find((x) => x.id === p.id);
  if (!prod) return send(res, 404, { ok: false, error: '商品が見つかりません' });
  const b = await readBody(req);
  const parsed = parseImageData(b.data, 10 * 1024 * 1024, false);
  if (!parsed) return send(res, 400, { ok: false, error: 'JPEG/PNG画像が必要です（10MBまで）' });
  const fname = `product-${prod.id}-${Date.now()}-${crypto.randomBytes(8).toString('hex')}.${parsed.ext}`;
  fs.writeFileSync(path.join(UPLOAD_DIR, fname), parsed.buf);
  deleteUploadFile(prod.image);
  prod.image = '/uploads/' + fname;
  saveDB();
  send(res, 200, { ok: true, url: prod.image, product: adminProduct(prod, null, req.adminActor) });
});
route('DELETE', '/api/admin/products/:id/image', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const prod = db.products.find((x) => x.id === p.id);
  if (!prod) return send(res, 404, { ok: false, error: '商品が見つかりません' });
  deleteUploadFile(prod.image);
  prod.image = '';
  saveDB();
  send(res, 200, { ok: true, product: adminProduct(prod, null, req.adminActor) });
});
/* ---- 一括値下げ・セール解除・インライン価格変更（店舗管理のみ） ----
   値下げは通常価格（price）を変えず、セール価格（salePrice）にだけ入れる。
   percent/amount は現在の販売価格（セール価格優先）から引くので、繰り返すとさらに下がる。
   ラベル価格はセール価格優先のため、値下げすると既存の「価格変更あり」判定にそのまま入る。
   dryRun=true はプレビューだけ返して保存しない。適用時は変更前セール価格を
   markdownHistory に残し、直前1回分を undo で戻せる */
route('POST', '/api/admin/products/markdown', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  const mode = b.mode;
  if (!['percent', 'amount', 'fixed', 'clear'].includes(mode)) {
    return send(res, 400, { ok: false, error: '値下げの種類が不正です' });
  }
  const rounding = b.rounding === undefined ? 'yen' : b.rounding;
  if (!['yen', '10', '99'].includes(rounding)) {
    return send(res, 400, { ok: false, error: '丸め方の指定が不正です' });
  }
  let value = null;
  if (mode !== 'clear') {
    value = Number(b.value);
    if (mode === 'percent' && (!Number.isInteger(value) || value < 1 || value > 99)) {
      return send(res, 400, { ok: false, error: '割引率は1〜99%の整数で入力してください' });
    }
    if (mode !== 'percent' && (!Number.isInteger(value) || value < 1 || value > 9999999)) {
      return send(res, 400, { ok: false, error: mode === 'fixed' ? 'セール価格は1〜9,999,999円の整数で入力してください' : '値下げ額は1〜9,999,999円の整数で入力してください' });
    }
  }
  if (!Array.isArray(b.ids) || !b.ids.length || b.ids.length > 500 || b.ids.some((id) => typeof id !== 'string' || !id)) {
    return send(res, 400, { ok: false, error: '対象商品を1〜500件選んでください' });
  }
  const ids = [...new Set(b.ids)];
  const label = mode === 'clear' ? 'セール解除（一括）'
    : mode === 'percent' ? `一括値下げ ${value}%引き`
    : mode === 'amount' ? `一括値下げ ${value.toLocaleString('ja-JP')}円引き`
    : `一括値下げ セール価格${value.toLocaleString('ja-JP')}円`;
  const items = [], skipped = [];
  for (const id of ids) {
    const prod = db.products.find((x) => x.id === id);
    if (!prod) { skipped.push({ id, name: '', reason: '商品が見つかりません' }); continue; }
    if (prod.prizeFor) { skipped.push({ id, name: prod.name, reason: 'オークション落札分は対象外です' }); continue; }
    if (prod.priceSet === false) { skipped.push({ id, name: prod.name, reason: '価格未設定の下書きは対象外です' }); continue; }
    if (prod.pointsOnly) { skipped.push({ id, name: prod.name, reason: 'ポイント限定商品は対象外です' }); continue; }
    // 状態ごとに値下げする（%引き・円引きは状態ごとの現在価格から、固定額は全状態に同額。
    // 通常価格以上になる状態・変わらない状態はその状態だけ対象外にする）
    const variantChanges = [];
    for (const v of variantsOf(prod)) {
      const cur = variantEffectivePrice(v);
      let target;
      if (mode === 'clear') {
        if (v.salePrice == null) continue;
        target = null;
      } else {
        target = markdownTargetPrice(v, mode, value, rounding);
        if (target == null || target < 1 || target >= yen(v.price) || target === cur) continue;
      }
      variantChanges.push({ variantId: v.id, variantName: v.name || '', price: yen(v.price),
        currentPrice: cur, prevSalePrice: v.salePrice == null ? null : yen(v.salePrice),
        newSalePrice: target, afterPrice: target == null ? yen(v.price) : target });
    }
    if (!variantChanges.length) {
      skipped.push({ id, name: prod.name, reason: mode === 'clear'
        ? 'セール価格が設定されていません' : '値下げできる状態がありません（通常価格以上・価格が変わらない等）' });
      continue;
    }
    const curMin = Math.min(...variantsOf(prod).map(variantEffectivePrice));
    const afterMin = Math.min(...variantsOf(prod).map((v) => {
      const c = variantChanges.find((x) => x.variantId === v.id);
      return c ? c.afterPrice : variantEffectivePrice(v);
    }));
    const cheap = cheapestVariant(prod);
    items.push({ id, name: prod.name, price: yen(cheap.price), currentPrice: curMin,
      prevSalePrice: cheap.salePrice == null ? null : yen(cheap.salePrice),
      newSalePrice: (variantChanges.find((x) => x.variantId === cheap.id) || {}).newSalePrice ?? (cheap.salePrice == null ? null : yen(cheap.salePrice)),
      afterPrice: afterMin, variants: variantChanges,
      discountPercent: yen(cheap.price) > 0 ? Math.round((1 - afterMin / yen(cheap.price)) * 100) : 0 });
  }
  if (b.dryRun === true) {
    return send(res, 200, { ok: true, dryRun: true, label, count: items.length, items, skipped, markdownUndo: markdownUndoView() });
  }
  if (!items.length) {
    return send(res, 400, { ok: false, error: '値下げできる商品がありません', skipped });
  }
  const snapshot = [];
  for (const it of items) {
    const prod = db.products.find((x) => x.id === it.id);
    ensureProductVariants(prod);
    snapshot.push({ id: it.id, prevSalePrice: it.prevSalePrice, newSalePrice: it.newSalePrice,
      variants: it.variants.map((c) => ({ variantId: c.variantId, prevSalePrice: c.prevSalePrice, newSalePrice: c.newSalePrice })) });
    for (const c of it.variants) {
      const v = prod.variants.find((x) => x.id === c.variantId);
      if (v) v.salePrice = c.newSalePrice;
    }
    syncProductAggregates(prod);
    recordPriceChange(prod, label, it.currentPrice, it.afterPrice);
  }
  if (!Array.isArray(db.markdownHistory)) db.markdownHistory = [];
  db.markdownHistory.push({ id: uid(), at: new Date().toISOString(), type: mode === 'clear' ? 'clear' : 'markdown', label, items: snapshot });
  if (db.markdownHistory.length > 20) db.markdownHistory = db.markdownHistory.slice(-20);
  saveDB();
  send(res, 200, { ok: true, label, count: items.length, items, skipped,
    products: items.map((it) => adminProduct(db.products.find((x) => x.id === it.id), null, req.adminActor)),
    markdownUndo: markdownUndoView() });
});
/* 直前の一括値下げ・セール解除を取り消す（変更後に手で直した商品は上書きしない） */
route('POST', '/api/admin/products/markdown/undo', async (req, res) => {
  if (!needAdmin(req, res)) return;
  if (!Array.isArray(db.markdownHistory) || !db.markdownHistory.length) {
    return send(res, 400, { ok: false, error: '取り消せる一括値下げがありません' });
  }
  const h = db.markdownHistory.pop();
  const updated = [], skipped = [];
  for (const it of h.items) {
    const prod = db.products.find((x) => x.id === it.id);
    if (!prod) { skipped.push({ id: it.id, reason: '商品が見つかりません' }); continue; }
    ensureProductVariants(prod);
    // 状態別スナップショットがあれば状態ごとに、旧形式は先頭状態で戻す
    const changes = Array.isArray(it.variants) && it.variants.length ? it.variants
      : [{ variantId: prod.variants[0].id, prevSalePrice: it.prevSalePrice, newSalePrice: it.newSalePrice }];
    const stale = changes.some((c) => {
      const v = prod.variants.find((x) => x.id === c.variantId);
      return !v || (v.salePrice == null ? null : yen(v.salePrice)) !== c.newSalePrice;
    });
    if (stale) { skipped.push({ id: it.id, name: prod.name, reason: 'その後に価格が変更されているため戻しませんでした' }); continue; }
    const before = effectivePrice(prod);
    for (const c of changes) {
      const v = prod.variants.find((x) => x.id === c.variantId);
      if (v) v.salePrice = c.prevSalePrice;
    }
    syncProductAggregates(prod);
    recordPriceChange(prod, (h.label || '一括値下げ') + 'を取り消し', before, effectivePrice(prod));
    updated.push(prod);
  }
  saveDB();
  send(res, 200, { ok: true, label: h.label || '', count: updated.length, skipped,
    products: updated.map((p) => adminProduct(p, null, req.adminActor)), markdownUndo: markdownUndoView() });
});
/* 商品一覧からのインライン価格変更（通常価格＋セール価格だけを保存する） */
route('POST', '/api/admin/products/:id/price', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const prod = db.products.find((x) => x.id === p.id);
  if (!prod) return send(res, 404, { ok: false, error: '商品が見つかりません' });
  if (prod.prizeFor) return send(res, 400, { ok: false, error: 'オークション落札分の価格は変更できません' });
  const b = await readBody(req);
  const price = Number(b.price);
  if (!Number.isInteger(price) || price < 0 || price > 99999999) {
    return send(res, 400, { ok: false, error: '価格は0〜99,999,999円の整数で入力してください' });
  }
  let salePrice = null;
  if (b.salePrice !== undefined && b.salePrice !== null && b.salePrice !== '') {
    salePrice = Number(b.salePrice);
    if (!Number.isInteger(salePrice) || salePrice < 1 || salePrice > 99999999) {
      return send(res, 400, { ok: false, error: 'セール価格は1〜99,999,999円の整数で入力してください（空欄＝セールなし）' });
    }
    if (salePrice >= price) return send(res, 400, { ok: false, error: 'セール価格は通常価格より安くしてください' });
  }
  ensureProductVariants(prod);
  if (prod.variants.length > 1) {
    return send(res, 400, { ok: false, error: '状態が複数ある商品は、編集画面で状態ごとに価格を変更してください' });
  }
  const before = effectivePrice(prod);
  prod.variants[0].price = price;
  prod.variants[0].salePrice = salePrice;
  syncProductAggregates(prod);
  // 連携下書きは価格が決まるまで公開できない（編集画面と同じ扱い）
  if (prod.linkKey) {
    if (price >= 1) prod.priceSet = true;
    if (prod.active && prod.priceSet) prod.linkDraft = false;
    if (prod.active && !prod.priceSet) prod.active = false;
    if (!prod.active) prod.linkDraft = true;
  } else if (price >= 1) {
    prod.priceSet = true;
  }
  if (effectivePrice(prod) !== before) recordPriceChange(prod, '価格を変更', before, effectivePrice(prod));
  saveDB();
  send(res, 200, { ok: true, product: adminProduct(prod, null, req.adminActor) });
});
/* §189 在庫欄：在庫数だけをその場で変更する（状態ごと）。
   オリパ・福袋は残り口数と連動するためここでは変えられない */
route('POST', '/api/admin/products/:id/stock', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const prod = db.products.find((x) => x.id === p.id);
  if (!prod) return send(res, 404, { ok: false, error: '商品が見つかりません' });
  if (prod.prizeFor) return send(res, 400, { ok: false, error: 'オークション落札分の在庫は変更できません' });
  if (prod.productType) return send(res, 400, { ok: false, error: 'オリパ・福袋の在庫は商品管理の編集で変更してください' });
  const b = await readBody(req);
  const stock = Number(b.stock);
  if (!Number.isInteger(stock) || stock < 0 || stock > 999999) {
    return send(res, 400, { ok: false, error: '在庫は0〜999,999の整数で入力してください' });
  }
  ensureProductVariants(prod);
  const variant = b.variantId ? prod.variants.find((v) => v.id === b.variantId) : prod.variants[0];
  if (!variant) return send(res, 404, { ok: false, error: '状態が見つかりません' });
  variant.stock = stock;
  syncProductAggregates(prod);
  cancelUnfulfillableUnpaidOrders(null);
  saveDB();
  linkPushStock(prod);
  send(res, 200, { ok: true, product: adminProduct(prod, null, req.adminActor) });
});
/* ---- レシート保管 API（仕入／備品／送料・店舗管理のみ） ---- */
route('GET', '/api/admin/purchase-receipts', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const params = new URL(req.url, 'http://localhost').searchParams;
  const q = String(params.get('q') || '');
  const sort = params.get('sort') || 'dateDesc';
  const category = params.get('category') || 'all';
  if (!['all', 'purchase', 'supplies', 'shipping'].includes(category)) {
    return send(res, 400, { ok: false, error: '区分の指定が不正です' });
  }
  let list = ensurePurchaseReceipts().map(purchaseReceiptView);
  if (category !== 'all') list = list.filter((r) => r.category === category);
  if (q.trim()) {
    const nq = kanaNormalize(q);
    list = list.filter((r) => nq && [r.categoryLabel, r.item, r.number, r.store, r.memo, ...r.products.map((p) => p.name),
      ...r.orders.flatMap((o) => [o.number, o.customerName, o.trackingNumber])]
      .some((s) => kanaNormalize(s).includes(nq)));
  }
  const byDate = (a, b) => String(a.date || '').localeCompare(String(b.date || ''))
    || String(a.createdAt).localeCompare(String(b.createdAt));
  if (sort === 'dateAsc') list.sort(byDate);
  else if (sort === 'createdDesc') list.sort((a, b) => String(b.createdAt).localeCompare(String(a.createdAt)));
  else list.sort((a, b) => byDate(b, a));
  send(res, 200, { ok: true, receipts: list, summary: purchaseReceiptSummary() });
});
/* 帳簿用CSV出力（区分・品目・番号・店名・日付・金額・紐付け商品・紐付け注文）。管理認証必須 */
route('GET', '/api/admin/purchase-receipts/export.csv', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const escCsv = (v) => '"' + String(v == null ? '' : v).replace(/"/g, '""') + '"';
  const rows = [['区分', '品目・用途', 'レシート番号', '購入店名', '購入日', '購入金額', 'メモ', '画像', '画像枚数', '紐付け商品', '紐付け注文', '登録日時']];
  const list = ensurePurchaseReceipts().map(purchaseReceiptView)
    .sort((a, b) => String(a.date || '').localeCompare(String(b.date || '')) || String(a.createdAt).localeCompare(String(b.createdAt)));
  for (const r of list) {
    rows.push([r.categoryLabel, r.item, r.number, r.store, r.date, r.amount, r.memo, r.hasImage ? 'あり' : 'なし', r.imageCount,
      r.products.map((p) => p.name).join(' / '), r.orders.map((o) => o.number).join(' / '), r.createdAt]);
  }
  const csv = '﻿' + rows.map((row) => row.map(escCsv).join(',')).join('\r\n') + '\r\n';
  res.writeHead(200, {
    'Content-Type': 'text/csv; charset=utf-8',
    'Content-Disposition': 'attachment; filename="purchase-receipts.csv"',
    'Cache-Control': 'private, no-store',
  });
  res.end(csv);
});
/* §201 レシート保管コピー（全部・早い順／月ごと／種類ごと）。権限はレシート保管と同じ */
route('GET', '/api/admin/purchase-receipts/copy', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const q = new URL(req.url, 'http://localhost').searchParams;
  const year = q.get('year') ? parseInt(q.get('year'), 10) : null;
  const month = q.get('month') || '';
  const category = q.get('category') || '';
  if (year != null && !(year >= 2000 && year <= 2100)) return send(res, 400, { ok: false, error: '年を指定してください' });
  if (month && !/^\d{4}-\d{2}$/.test(month)) return send(res, 400, { ok: false, error: '月はYYYY-MMで指定してください' });
  if (category && !RECEIPT_CATEGORIES[category]) return send(res, 400, { ok: false, error: '種類は仕入・備品・送料のいずれかを指定してください' });
  send(res, 200, { ok: true, text: purchaseReceiptCopyText(year, month, category) });
});
/* §178 仕入記録（レシート保管）を印刷済みとして記録する（店舗管理のみ・最大100件）。
   買取の取引記録・販売の売上記録と同じく、印刷ページで確認したときだけ呼ばれる */
route('POST', '/api/admin/purchase-receipts/record-printed', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  if (!Array.isArray(b.ids) || !b.ids.length) return send(res, 400, { ok: false, error: '印刷したレシートを指定してください' });
  if (b.ids.length > 100) return send(res, 400, { ok: false, error: '一度に記録できるのは100件までです' });
  const now = new Date().toISOString();
  let count = 0;
  for (const id of b.ids) {
    const r = ensurePurchaseReceipts().find((x) => x.id === id);
    if (!r) return send(res, 404, { ok: false, error: 'レシートが見つかりません' });
    r.recordPrintedAt = now;
    count += 1;
  }
  saveDB();
  send(res, 200, { ok: true, count, recordPrintedAt: now });
});
route('POST', '/api/admin/purchase-receipts', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  const parsed = parsePurchaseReceiptBody(b, null);
  if (parsed.error) return send(res, 400, { ok: false, error: parsed.error });
  const newImages = receiptImageDataList(b);
  if (!parsed.fields.number && !newImages.length) {
    return send(res, 400, { ok: false, error: 'レシート番号か画像のどちらかが必要です' });
  }
  if (newImages.length > RECEIPT_IMAGE_MAX) {
    return send(res, 400, { ok: false, error: 'レシート画像は' + RECEIPT_IMAGE_MAX + '枚までです' });
  }
  const now = new Date().toISOString();
  const r = { id: uid(), ...parsed.fields, imageFiles: [], createdAt: now, updatedAt: now };
  if (newImages.length) {
    try { r.imageFiles = saveReceiptImages(r.id, newImages); }
    catch (e) { return send(res, e.status || 400, { ok: false, error: e.message }); }
  }
  ensurePurchaseReceipts().push(r);
  saveDB();
  send(res, 200, { ok: true, receipt: purchaseReceiptView(r) });
});
route('PUT', '/api/admin/purchase-receipts/:id', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const r = ensurePurchaseReceipts().find((x) => x.id === p.id);
  if (!r) return send(res, 404, { ok: false, error: 'レシートが見つかりません' });
  const b = await readBody(req);
  const parsed = parsePurchaseReceiptBody(b, r);
  if (parsed.error) return send(res, 400, { ok: false, error: parsed.error });
  const currentFiles = receiptImageFiles(r);
  const removeIdx = new Set(Array.isArray(b.removeImageIndexes)
    ? b.removeImageIndexes.filter((i) => Number.isInteger(i) && i >= 0 && i < currentFiles.length) : []);
  if (b.removeImage === true) currentFiles.forEach((f, i) => removeIdx.add(i)); // 旧形式：全部削除
  const keptFiles = currentFiles.filter((f, i) => !removeIdx.has(i));
  const removedFiles = currentFiles.filter((f, i) => removeIdx.has(i));
  const newImages = receiptImageDataList(b);
  if (keptFiles.length + newImages.length > RECEIPT_IMAGE_MAX) {
    return send(res, 400, { ok: false, error: 'レシート画像は' + RECEIPT_IMAGE_MAX + '枚までです（現在' + keptFiles.length + '枚）' });
  }
  if (!parsed.fields.number && keptFiles.length + newImages.length === 0) {
    return send(res, 400, { ok: false, error: 'レシート番号か画像のどちらかが必要です' });
  }
  let savedFiles = [];
  if (newImages.length) {
    try { savedFiles = saveReceiptImages(r.id, newImages); }
    catch (e) { return send(res, e.status || 400, { ok: false, error: e.message }); }
  }
  Object.assign(r, parsed.fields);
  delete r.imageFile;
  r.imageFiles = [...keptFiles, ...savedFiles];
  deleteReceiptImageFiles(removedFiles);
  r.updatedAt = new Date().toISOString();
  saveDB();
  send(res, 200, { ok: true, receipt: purchaseReceiptView(r) });
});
route('DELETE', '/api/admin/purchase-receipts/:id', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const list = ensurePurchaseReceipts();
  const r = list.find((x) => x.id === p.id);
  if (!r) return send(res, 404, { ok: false, error: 'レシートが見つかりません' });
  deleteReceiptImageFiles(receiptImageFiles(r));
  db.purchaseReceipts = list.filter((x) => x.id !== p.id);
  saveDB();
  send(res, 200, { ok: true });
});
/* レシート画像の配信（管理認証必須。公開URLにはしない）。
   複数枚は /images/:index、旧形式の /image は1枚目を返す */
function sendReceiptImage(req, res, receiptId, index) {
  if (!needAdmin(req, res)) return;
  const r = ensurePurchaseReceipts().find((x) => x.id === receiptId);
  const files = r ? receiptImageFiles(r) : [];
  const fname = files[index];
  if (!fname) return send(res, 404, { ok: false, error: 'レシート画像が見つかりません' });
  const f = path.join(RECEIPT_DIR, fname);
  if (!fs.existsSync(f)) return send(res, 404, { ok: false, error: 'レシート画像が見つかりません' });
  const ext = path.extname(fname).toLowerCase();
  const type = ext === '.png' ? 'image/png' : ext === '.webp' ? 'image/webp' : 'image/jpeg';
  res.writeHead(200, { 'Content-Type': type, 'Cache-Control': 'private, no-store', 'X-Content-Type-Options': 'nosniff', 'Content-Security-Policy': "default-src 'none'; sandbox" });
  fs.createReadStream(f).pipe(res);
}
route('GET', '/api/admin/purchase-receipts/:id/images/:index', async (req, res, p) => {
  sendReceiptImage(req, res, p.id, Number(p.index));
});
route('GET', '/api/admin/purchase-receipts/:id/image', async (req, res, p) => {
  sendReceiptImage(req, res, p.id, 0);
});
/* 画像の追加（複数枚まで。旧形式の1枚送信も追加として受ける） */
route('POST', '/api/admin/purchase-receipts/:id/image', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const r = ensurePurchaseReceipts().find((x) => x.id === p.id);
  if (!r) return send(res, 404, { ok: false, error: 'レシートが見つかりません' });
  const b = await readBody(req);
  const newImages = receiptImageDataList(b);
  if (!newImages.length) return send(res, 400, { ok: false, error: 'JPEG/PNG/WebP画像が必要です' });
  const currentFiles = receiptImageFiles(r);
  if (currentFiles.length + newImages.length > RECEIPT_IMAGE_MAX) {
    return send(res, 400, { ok: false, error: 'レシート画像は' + RECEIPT_IMAGE_MAX + '枚までです（現在' + currentFiles.length + '枚）' });
  }
  let savedFiles;
  try { savedFiles = saveReceiptImages(r.id, newImages); }
  catch (e) { return send(res, e.status || 400, { ok: false, error: e.message }); }
  delete r.imageFile;
  r.imageFiles = [...currentFiles, ...savedFiles];
  r.updatedAt = new Date().toISOString();
  saveDB();
  send(res, 200, { ok: true, receipt: purchaseReceiptView(r) });
});
/* 画像1枚の削除。番号が無く最後の1枚は消せない（番号か画像のどちらか必須のため） */
route('DELETE', '/api/admin/purchase-receipts/:id/images/:index', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const r = ensurePurchaseReceipts().find((x) => x.id === p.id);
  if (!r) return send(res, 404, { ok: false, error: 'レシートが見つかりません' });
  const files = receiptImageFiles(r);
  const index = Number(p.index);
  if (!Number.isInteger(index) || index < 0 || index >= files.length) {
    return send(res, 404, { ok: false, error: 'レシート画像が見つかりません' });
  }
  if (!r.number && files.length === 1) {
    return send(res, 400, { ok: false, error: 'レシート番号が無いため、最後の画像は削除できません（番号を入れるか、レシートごと削除してください）' });
  }
  deleteReceiptImageFiles([files[index]]);
  delete r.imageFile;
  r.imageFiles = files.filter((f, i) => i !== index);
  r.updatedAt = new Date().toISOString();
  saveDB();
  send(res, 200, { ok: true, receipt: purchaseReceiptView(r) });
});
/* 旧形式：画像を全部削除（番号がある場合のみ） */
route('DELETE', '/api/admin/purchase-receipts/:id/image', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const r = ensurePurchaseReceipts().find((x) => x.id === p.id);
  if (!r) return send(res, 404, { ok: false, error: 'レシートが見つかりません' });
  if (!r.number) return send(res, 400, { ok: false, error: 'レシート番号が無いため、画像だけは削除できません（番号を入れるか、レシートごと削除してください）' });
  deleteReceiptImageFiles(receiptImageFiles(r));
  delete r.imageFile;
  r.imageFiles = [];
  r.updatedAt = new Date().toISOString();
  saveDB();
  send(res, 200, { ok: true, receipt: purchaseReceiptView(r) });
});
/* 商品側から見た仕入レシート（商品編集画面用。備品・送料レシートは出さない） */
route('GET', '/api/admin/products/:id/purchase-receipts', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const prod = db.products.find((x) => x.id === p.id);
  if (!prod) return send(res, 404, { ok: false, error: '商品が見つかりません' });
  const receipts = ensurePurchaseReceipts()
    .filter((r) => receiptCategoryOf(r) === 'purchase' && (r.productIds || []).includes(p.id))
    .map(purchaseReceiptView)
    .sort((a, b) => String(b.date || '').localeCompare(String(a.date || '')));
  send(res, 200, { ok: true, product: receiptProductSummary(prod), receipts });
});
route('POST', '/api/admin/products/:id/purchase-receipts', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const prod = db.products.find((x) => x.id === p.id);
  if (!prod) return send(res, 404, { ok: false, error: '商品が見つかりません' });
  const b = await readBody(req);
  const r = ensurePurchaseReceipts().find((x) => x.id === b.receiptId);
  if (!r) return send(res, 404, { ok: false, error: 'レシートが見つかりません' });
  if (receiptCategoryOf(r) !== 'purchase') return send(res, 400, { ok: false, error: RECEIPT_CATEGORIES[receiptCategoryOf(r)] + 'レシートは商品に紐付けられません' });
  if (!Array.isArray(r.productIds)) r.productIds = [];
  if (!r.productIds.includes(p.id)) {
    r.productIds.push(p.id);
    r.updatedAt = new Date().toISOString();
    saveDB();
  }
  send(res, 200, { ok: true, receipt: purchaseReceiptView(r) });
});
route('DELETE', '/api/admin/products/:id/purchase-receipts/:receiptId', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const r = ensurePurchaseReceipts().find((x) => x.id === p.receiptId);
  if (!r) return send(res, 404, { ok: false, error: 'レシートが見つかりません' });
  r.productIds = (r.productIds || []).filter((id) => id !== p.id);
  r.updatedAt = new Date().toISOString();
  saveDB();
  send(res, 200, { ok: true, receipt: purchaseReceiptView(r) });
});
/* 注文側から見た送料レシート（注文カード用。送料区分だけ・店頭販売は対象外） */
route('GET', '/api/admin/orders/:id/shipping-receipts', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const o = db.orders.find((x) => x.id === p.id);
  if (!o) return send(res, 404, { ok: false, error: '注文が見つかりません' });
  const receipts = o.channel === 'store' ? [] : shippingReceiptsOfOrder(o.id).map(purchaseReceiptView);
  send(res, 200, { ok: true, order: receiptOrderSummary(o), receipts,
    total: receipts.reduce((sum, r) => sum + yen(r.amount), 0) });
});
route('POST', '/api/admin/orders/:id/shipping-receipts', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const o = db.orders.find((x) => x.id === p.id);
  if (!o) return send(res, 404, { ok: false, error: '注文が見つかりません' });
  if (o.channel === 'store') return send(res, 400, { ok: false, error: '店頭販売には送料レシートを紐付けられません' });
  const b = await readBody(req);
  const r = ensurePurchaseReceipts().find((x) => x.id === b.receiptId);
  if (!r) return send(res, 404, { ok: false, error: 'レシートが見つかりません' });
  if (receiptCategoryOf(r) !== 'shipping') return send(res, 400, { ok: false, error: RECEIPT_CATEGORIES[receiptCategoryOf(r)] + 'レシートは注文に紐付けられません（送料レシートだけです）' });
  if (!Array.isArray(r.orderIds)) r.orderIds = [];
  if (!r.orderIds.includes(p.id)) {
    r.orderIds.push(p.id);
    r.updatedAt = new Date().toISOString();
    saveDB();
  }
  send(res, 200, { ok: true, receipt: purchaseReceiptView(r) });
});
route('DELETE', '/api/admin/orders/:id/shipping-receipts/:receiptId', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const r = ensurePurchaseReceipts().find((x) => x.id === p.receiptId);
  if (!r) return send(res, 404, { ok: false, error: 'レシートが見つかりません' });
  r.orderIds = (r.orderIds || []).filter((id) => id !== p.id);
  r.updatedAt = new Date().toISOString();
  saveDB();
  send(res, 200, { ok: true, receipt: purchaseReceiptView(r) });
});
/* 注文ステータス変更：発送済みのときは発送メモ（追跡番号等）を記録できる。
   在庫は支払いが確定した時点でだけ減らす（未払いの間は確保しない）。
   入金確認（支払い済み等へ変更）の時点で売り切れていた未払い注文は
   強制キャンセルする。キャンセル時は在庫を減らしていた注文だけ戻す
   （未払い注文のキャンセルでは戻さない＝二重に戻らない） */
route('POST', '/api/admin/orders/:id/status', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const o = db.orders.find((x) => x.id === p.id);
  if (!o) return send(res, 404, { ok: false, error: '注文が見つかりません' });
  // 店頭販売は注文ステータスでは変更できない（取消は店頭レジの取消で在庫・ポイントごと戻す）
  if (o.channel === 'store') return send(res, 400, { ok: false, error: '店頭販売のステータスは変更できません。取消は履歴の「店頭販売を取消」から行ってください' });
  const b = await readBody(req);
  if (!ORDER_STATUSES.includes(b.status)) return send(res, 400, { ok: false, error: '不正なステータスです' });
  // 自動キャンセル（売り切れ・支払い期限切れ）された注文は戻せない（再注文してもらう）
  if (o.status === 'キャンセル' && o.autoCancelled && b.status !== 'キャンセル') {
    return send(res, 400, { ok: false, error: `自動キャンセルされた注文は戻せません（${o.cancelReason || '自動キャンセル'}）。お客様に再注文をご案内ください` });
  }
  const markingPaid = ['支払い済み', '発送済み', '完了'].includes(b.status) && !o.paid;
  // 入金確認の時点で売り切れていたら、支払い済みにせず強制キャンセルする
  // （お金を受け取ってしまった場合は店舗で返金対応してもらう前提で理由を返す）
  if (markingPaid && o.status !== 'キャンセル' && !isAuctionOrder(o) && orderStockShortage(o)) {
    forceCancelUnpaidOrder(o, 'soldout');
    saveDB();
    return send(res, 400, {
      ok: false, cancelled: true,
      error: '売り切れのため、この注文は自動的にキャンセルとなりました。入金を受け取っている場合は返金対応をお願いします',
      order: orderAdminView(o, req.adminActor),
    });
  }
  if (markingPaid && o.status === 'キャンセル' && !isAuctionOrder(o) && orderStockShortage(o)) {
    return send(res, 400, { ok: false, error: '在庫が不足しているため、キャンセルされた注文を支払い済みにできません' });
  }
  if (b.shipMemo !== undefined) o.shipMemo = String(b.shipMemo);
  if (b.trackingNumber !== undefined) {
    const tn = String(b.trackingNumber).replace(/[\u0000-\u001f\u007f]/g, '').trim();
    if (tn.length > 40) return send(res, 400, { ok: false, error: '追跡番号が長すぎます' });
    o.trackingNumber = tn;
  }
  if (b.trackingCarrier !== undefined) {
    // '' = 未選択（配送方法から自動判定）、other = リンクなし
    if (!['', 'yamato', 'sagawa', 'japanpost', 'other'].includes(b.trackingCarrier)) {
      return send(res, 400, { ok: false, error: '不正な配送会社です' });
    }
    o.trackingCarrier = b.trackingCarrier;
  }
   const wasPaid =!!o.paid;
const wasCancelled = o.status === 'キャンセル';
const prevStatus = o.status;
  // キャンセルから戻す場合、返還済みの利用ポイントを再度確保できるか先に確認する
  if (wasCancelled && b.status !== 'キャンセル' && orderCouponDiscount(o) > 0) {
    // クーポンの使用上限に達していたらキャンセルから戻せない（§163）
    const cpn = o.coupon ? db.coupons.find((x) => x.id === o.coupon.id) : null;
    if (cpn && ((cpn.usageLimitTotal > 0 && couponUsageCount(cpn.id) >= cpn.usageLimitTotal)
      || (cpn.usageLimitPerMember > 0 && o.memberId && couponUsageCount(cpn.id, o.memberId) >= cpn.usageLimitPerMember))) {
      return send(res, 400, { ok: false, error: 'クーポンの使用上限に達しているため、この注文をキャンセルから戻せません' });
    }
  }
  if (wasCancelled && b.status !== 'キャンセル' && orderTotalPointsDeducted(o) > 0 && o.pointsUsedRestoredAt) {
    const member = orderMember(o);
    if (!member || pointBalanceOf(member.id) < orderTotalPointsDeducted(o)) {
      return send(res, 400, { ok: false, error: '返還済みの利用ポイントを再度確保できる残高がないため、この注文をキャンセルから戻せません' });
    }
  }
o.status = b.status;
  // §178 古物台帳の取引年月日（引渡し）用に発送・完了の日時を記録する
  if (b.status === '発送済み' && prevStatus !== '発送済み') o.shippedAt = new Date().toISOString();
  if (b.status === '支払い済み' || b.status === '注文受付') o.shippedAt = null;
  if (b.status === '完了' && prevStatus !== '完了') o.completedAt = new Date().toISOString();
  if (b.status !== '完了') o.completedAt = null;
  if (b.status === 'キャンセル') {
    restoreStock(o); // 在庫を減らしていた注文（支払い済み）だけキャンセルで戻す
    if (!wasCancelled) {
      restoreOrderPointsUsed(o, '注文キャンセル'); // 利用分を返還
      revokeOnlineOrderPoints(o, '注文キャンセル'); // 付与分を取り消し（マイナス残高も台帳に残す）
      releaseCouponUsage(o); // クーポンの使用回数も戻す（§163）
    }
    if (!wasCancelled) {
      o.cancelledAt = o.cancelledAt || new Date().toISOString();
      if (!o.cancelReason) o.cancelReason = '店舗によるキャンセル';
    }
    if (wasPaid) linkOrderReversed(o);
    linkPushOrderStock(o);
    // 戻った在庫でも満たせない未払い注文が残っていれば強制キャンセルする
    cancelUnfulfillableUnpaidOrders(o.id);
  } else {
    if (markingPaid) {
      o.paid = true;
      if (!o.paidAt) o.paidAt = new Date().toISOString();
    }
    if (wasCancelled) {
      o.cancelledAt = null; o.cancelReason = '';
      redeductOrderPointsUsed(o); // 返還済みの利用ポイントを再度確保する
      reReserveCouponUsage(o); // クーポン使用も再度確保する（上限は上で確認済み）
    }
    // 在庫を減らすのは支払いが確定している注文だけ（注文のみモードの未払いは減らさない）。
    // キャンセルから支払い済みへ戻した場合もここで引き当てる（deductStock は二重に減らさない）
    if (o.paid) deductStock(o);
    if (o.paid) grantOnlineOrderPoints(o); // 入金確認・キャンセルからの復帰で付与（冪等）
    if (o.paid) linkOrderPaid(o);
    linkPushOrderStock(o);
     // この入金確認で売り切れて満たせなくなった他の未払い注文は強制キャンセルする
if (markingPaid) cancelUnfulfillableUnpaidOrders(o.id);
}
saveDB();
// メール通知：入金確認（支払い完了）と発送済みへの変更時だけ送る（同じ状態への再保存では送らない）
if (markingPaid && o.paid && o.status!== 'キャンセル') emailOrderPaid(o);
if (b.status === '発送済み' && prevStatus!== '発送済み') emailOrderShipped(o);
send(res, 200, { ok: true, order: orderPublic(o)});
});
/* 梱包済みの切替（管理画面だけの作業メモ。お客様には一切出さない）。
   支払い済みで未発送の注文だけ付け外しできる。発送済み・完了になった後は
   付けた日時を履歴として残し、ここでは変更できない（戻す場合は先に
   ステータスを支払い済みへ戻す）。キャンセル・店頭販売は対象外。
   ラベル・領収書の印刷では自動で付けない（手動のみ） */
route('POST', '/api/admin/orders/:id/packed', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const o = db.orders.find((x) => x.id === p.id);
  if (!o) return send(res, 404, { ok: false, error: '注文が見つかりません' });
  if (o.channel === 'store') return send(res, 400, { ok: false, error: '店頭販売は梱包済みの対象外です' });
  if (o.status === 'キャンセル') return send(res, 400, { ok: false, error: 'キャンセルされた注文は梱包済みにできません' });
  const b = await readBody(req);
  if (typeof b.packed !== 'boolean') return send(res, 400, { ok: false, error: '不正な指定です' });
  if (!o.paid || o.status !== '支払い済み') {
    return send(res, 400, { ok: false, error: '梱包済みは、支払い済みで未発送の注文だけ付け外しできます' });
  }
  // 既に梱包済みの注文へ再度付けても、最初の日時を上書きしない
  o.packedAt = b.packed ? (o.packedAt || new Date().toISOString()) : null;
  saveDB();
  send(res, 200, { ok: true, order: orderAdminView(o, req.adminActor) });
});
/* §215 領収書の宛名保存：発行時（店頭レジ・注文詳細）に入力した宛名を注文に残し、
   お客様用・店用控え・再発行で同じ宛名を使う。空で保存すると宛名なしに戻り、
   会員名・注文者名があればその名前、無ければ「上様」で発行される */
route('POST', '/api/admin/orders/:id/receipt-name', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const actor = req.adminActor;
  if (!(actorHasPerm(actor, 'orders') || actorHasPerm(actor, 'register') || actorHasPerm(actor, 'print'))) {
    return send(res, 403, { ok: false, error: 'この操作はあなたの権限ではできません（オーナーに確認してください）' });
  }
  const o = db.orders.find((x) => x.id === p.id);
  if (!o) return send(res, 404, { ok: false, error: '注文が見つかりません' });
  const b = await readBody(req);
  const name = normalizeReceiptName(b.receiptName === undefined ? '' : b.receiptName);
  if (name === null) return send(res, 400, { ok: false, error: '宛名は100文字以内で入力してください' });
  o.receiptName = name;
  saveDB();
  send(res, 200, { ok: true, receiptName: o.receiptName, displayName: receiptNameOf(o), order: orderAdminView(o, actor) });
});
/* 店舗アイコン（店名の横に表示する画像）：管理画面から設定・差し替え・削除できる。
   未設定（空文字）のときはお客様画面に何も表示しない（従来どおり店名のみ） */
route('POST', '/api/admin/shop-icon', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  const parsed = parseImageData(b.data, 5 * 1024 * 1024, false);
  if (!parsed) return send(res, 400, { ok: false, error: 'JPEG/PNG画像が必要です（5MBまで）' });
  const fname = `shop-icon-${Date.now()}-${crypto.randomBytes(8).toString('hex')}.${parsed.ext}`;
  fs.writeFileSync(path.join(UPLOAD_DIR, fname), parsed.buf);
  deleteUploadFile(db.settings.shopIcon);
  db.settings.shopIcon = '/uploads/' + fname;
  /* ホーム画面用正方形版（白背景512×512PNG、管理画面が生成）。不正・未送信なら正方形版なし */
  deleteUploadFile(db.settings.shopIconSquare); db.settings.shopIconSquare = '';
  const square = parseImageData(b.squareData, 5 * 1024 * 1024, false);
  if (square && square.ext === 'png') {
    const sfname = `shop-icon-square-${Date.now()}-${crypto.randomBytes(8).toString('hex')}.png`;
    fs.writeFileSync(path.join(UPLOAD_DIR, sfname), square.buf);
    db.settings.shopIconSquare = '/uploads/' + sfname;
  }
  /* 管理画面ホーム画面用正方形版（ロゴ＋下部「管理」帯、管理画面が生成） */
  deleteUploadFile(db.settings.shopIconSquareAdmin); db.settings.shopIconSquareAdmin = '';
  const squareAdmin = parseImageData(b.squareAdminData, 5 * 1024 * 1024, false);
  if (squareAdmin && squareAdmin.ext === 'png') {
    const afname = `shop-icon-square-admin-${Date.now()}-${crypto.randomBytes(8).toString('hex')}.png`;
    fs.writeFileSync(path.join(UPLOAD_DIR, afname), squareAdmin.buf);
    db.settings.shopIconSquareAdmin = '/uploads/' + afname;
  }
  saveDB();
  send(res, 200, { ok: true, url: db.settings.shopIcon });
});
/* §270 既存ロゴから正方形版・管理用正方形版（前のアイコン）だけを作り直す。
   ロゴ本体は変えない。管理画面を開いたときに不足していれば自動で呼ばれる */
route('POST', '/api/admin/shop-icon-square', async (req, res) => {
  if (!needAdmin(req, res)) return;
  if (!db.settings.shopIcon) return send(res, 400, { ok: false, error: '店舗アイコンが未設定です' });
  const b = await readBody(req);
  const square = parseImageData(b.squareData, 5 * 1024 * 1024, false);
  const squareAdmin = parseImageData(b.squareAdminData, 5 * 1024 * 1024, false);
  if (!square || square.ext !== 'png' || !squareAdmin || squareAdmin.ext !== 'png')
    return send(res, 400, { ok: false, error: '正方形アイコン画像が必要です' });
  const sfname = `shop-icon-square-${Date.now()}-${crypto.randomBytes(8).toString('hex')}.png`;
  fs.writeFileSync(path.join(UPLOAD_DIR, sfname), square.buf);
  deleteUploadFile(db.settings.shopIconSquare);
  db.settings.shopIconSquare = '/uploads/' + sfname;
  const afname = `shop-icon-square-admin-${Date.now()}-${crypto.randomBytes(8).toString('hex')}.png`;
  fs.writeFileSync(path.join(UPLOAD_DIR, afname), squareAdmin.buf);
  deleteUploadFile(db.settings.shopIconSquareAdmin);
  db.settings.shopIconSquareAdmin = '/uploads/' + afname;
  saveDB();
  send(res, 200, { ok: true, shopIconSquare: db.settings.shopIconSquare, shopIconSquareAdmin: db.settings.shopIconSquareAdmin });
});
route('DELETE', '/api/admin/shop-icon', async (req, res) => {
  if (!needAdmin(req, res)) return;
  deleteUploadFile(db.settings.shopIcon); db.settings.shopIcon = '';
  deleteUploadFile(db.settings.shopIconSquare); db.settings.shopIconSquare = '';
  deleteUploadFile(db.settings.shopIconSquareAdmin); db.settings.shopIconSquareAdmin = '';
  saveDB();
  send(res, 200, { ok: true, url: '' });
});
/* §182 店舗のインボイス登録番号：空欄＝未登録（印字しない）。
   入力は T＋13桁（13桁だけでも受け付けて T を補う。空白・ハイフンは除く） */
function normalizeShopInvoiceNumber(v) {
  const raw = String(v == null ? '' : v).replace(/[\s\-ー]/g, '').toUpperCase();
  if (!raw) return '';
  if (/^\d{13}$/.test(raw)) return 'T' + raw;
  if (/^T\d{13}$/.test(raw)) return raw;
  return null;
}
route('PUT', '/api/admin/settings', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  let invoiceNumberNorm;
  if (b.invoiceNumber !== undefined) {
    invoiceNumberNorm = normalizeShopInvoiceNumber(b.invoiceNumber);
    if (invoiceNumberNorm === null) return send(res, 400, { ok: false, error: 'インボイス登録番号は T＋13桁の数字で入力してください（未登録の場合は空欄）' });
  }
  if (b.headerDisplay !== undefined && !['logo', 'logoName', 'name'].includes(b.headerDisplay)) return send(res, 400, { ok: false, error: 'ヘッダー表示の設定が不正です' });
  if (b.headerDisplay !== undefined) db.settings.headerDisplay = b.headerDisplay;
  for (const k of ['shopName', 'address', 'hours', 'phone', 'legal', 'shipFrom']) if (b[k] !== undefined) db.settings[k] = b[k];
  if (b.invoiceNumber !== undefined) db.settings.invoiceNumber = invoiceNumberNorm;
  if (typeof db.settings.shopName === 'string') db.settings.shopName = db.settings.shopName.trim();
  if (b.originPrefecture !== undefined) {
    if (!PREFECTURES.includes(b.originPrefecture)) return send(res, 400, { ok: false, error: '発送元都道府県が不正です' });
    db.settings.originPrefecture = b.originPrefecture;
  }
  if (b.freeShippingThreshold !== undefined) {
    const v = (b.freeShippingThreshold === '' || b.freeShippingThreshold === null) ? 0 : Number(b.freeShippingThreshold);
    if (!Number.isInteger(v) || v < 0 || v > 99999999) return send(res, 400, { ok: false, error: '送料無料になる購入金額は0〜99,999,999円の整数で入力してください（0＝なし）' });
    db.settings.freeShippingThreshold = v;
  }
  if (b.smallDeliveryTotalQtyThreshold !== undefined) {
    const v = (b.smallDeliveryTotalQtyThreshold === '' || b.smallDeliveryTotalQtyThreshold === null) ? 0 : Number(b.smallDeliveryTotalQtyThreshold);
    if (!Number.isInteger(v) || v < 0 || v > 9999) return send(res, 400, { ok: false, error: '合計点数による小型配送不可のしきい値は0〜9,999の整数で入力してください（0＝なし）' });
    db.settings.smallDeliveryTotalQtyThreshold = v;
  }
  if (b.sizeUpEnabled !== undefined) {
    if (typeof b.sizeUpEnabled !== 'boolean') return send(res, 400, { ok: false, error: '合算サイズアップの設定が不正です' });
    db.settings.sizeUpEnabled = b.sizeUpEnabled;
  }
  if (b.unpaidOrderExpiryHours !== undefined) {
    const v = Number(b.unpaidOrderExpiryHours);
    if (!Number.isInteger(v) || v < 1 || v > 720) return send(res, 400, { ok: false, error: '未払い注文の支払い期限は1〜720時間の整数で入力してください' });
    db.settings.unpaidOrderExpiryHours = v;
  }
  if (b.stripeFeeRatePercent !== undefined) {
    const v = Number(b.stripeFeeRatePercent);
    if (!Number.isFinite(v) || v < 0 || v > 20) return send(res, 400, { ok: false, error: 'Stripe手数料率（概算）は0〜20%で入力してください' });
    db.settings.stripeFeeRatePercent = Math.round(v * 100) / 100;
  }
  if (b.thankYouMessage !== undefined) {
    if (typeof b.thankYouMessage !== 'string' || b.thankYouMessage.replace(/\r\n?/g, '\n').trim().length > THANK_YOU_MESSAGE_MAX) {
      return send(res, 400, { ok: false, error: 'お礼メッセージは' + THANK_YOU_MESSAGE_MAX + '文字以内で入力してください（空欄で表示なし）' });
    }
    db.settings.thankYouMessage = normalizeThankYouMessage(b.thankYouMessage);
  }
  if (b.packingNotice !== undefined) {
    if (typeof b.packingNotice !== 'string' || b.packingNotice.replace(/\r\n?/g, '\n').trim().length > PACKING_NOTICE_MAX) {
      return send(res, 400, { ok: false, error: '梱包についてのお知らせは' + PACKING_NOTICE_MAX + '文字以内で入力してください（空欄で表示なし）' });
    }
    db.settings.packingNotice = normalizePackingNotice(b.packingNotice);
  }
  if (b.deliveryNotice !== undefined) {
    if (typeof b.deliveryNotice !== 'string' || b.deliveryNotice.replace(/\r\n?/g, '\n').trim().length > PACKING_NOTICE_MAX) {
      return send(res, 400, { ok: false, error: '配送案内は' + PACKING_NOTICE_MAX + '文字以内で入力してください（空欄で表示なし）' });
    }
    db.settings.deliveryNotice = normalizeDeliveryNotice(b.deliveryNotice);
  }
  if (b.deliveryNoticeUntil !== undefined) {
    if (typeof b.deliveryNoticeUntil !== 'string' || (b.deliveryNoticeUntil !== '' && !/^\d{4}-\d{2}-\d{2}$/.test(b.deliveryNoticeUntil))) {
      return send(res, 400, { ok: false, error: '配送案内の終了日が不正です' });
    }
    db.settings.deliveryNoticeUntil = b.deliveryNoticeUntil || DEFAULT_DELIVERY_NOTICE_UNTIL;
  }
  if (b.receiptStoreCopyEnabled !== undefined) {
    if (typeof b.receiptStoreCopyEnabled !== 'boolean') return send(res, 400, { ok: false, error: '領収書の店用控えの設定が不正です' });
    db.settings.receiptStoreCopyEnabled = b.receiptStoreCopyEnabled;
  }
  if (b.registerReceiptStoreCopyEnabled !== undefined) {
    if (typeof b.registerReceiptStoreCopyEnabled !== 'boolean') return send(res, 400, { ok: false, error: '店頭レシートの店用控えの設定が不正です' });
    db.settings.registerReceiptStoreCopyEnabled = b.registerReceiptStoreCopyEnabled;
  }
  if (b.registerReceiptDisplay !== undefined) {
    if (!['logo', 'logoName', 'none'].includes(b.registerReceiptDisplay)) return send(res, 400, { ok: false, error: '店頭レシートの表示の設定が不正です' });
    db.settings.registerReceiptDisplay = b.registerReceiptDisplay;
  }
  if (b.registerHandlerBarcodeRequired !== undefined) {
    if (typeof b.registerHandlerBarcodeRequired !== 'boolean') return send(res, 400, { ok: false, error: '会計時の店員バーコード必須の設定が不正です' });
    db.settings.registerHandlerBarcodeRequired = b.registerHandlerBarcodeRequired;
  }
  if (b.ownerSurname !== undefined || b.ownerGivenName !== undefined || b.ownerDisplayName !== undefined) {
    let surname = b.ownerSurname !== undefined ? String(b.ownerSurname || '').trim() : ownerSurname();
    let givenName = b.ownerGivenName !== undefined ? String(b.ownerGivenName || '').trim() : ownerGivenName();
    if (b.ownerSurname === undefined && b.ownerGivenName === undefined && b.ownerDisplayName !== undefined) {
      const sp = splitPersonName(b.ownerDisplayName); surname = sp.surname; givenName = sp.givenName;
    }
    if (surname.length > 15 || givenName.length > 15) return send(res, 400, { ok: false, error: '苗字・名前はそれぞれ15文字以内で入力してください' });
    db.settings.ownerSurname = surname; db.settings.ownerGivenName = givenName;
    db.settings.ownerDisplayName = personFullName(surname, givenName, '');
  }
  if (b.taxMode !== undefined) {
    if (!TAX_MODES.includes(b.taxMode)) return send(res, 400, { ok: false, error: '価格表示（消費税）の設定が不正です' });
    db.settings.taxMode = b.taxMode;
  }
  // ポイント設定（有効／無効・付与レート・オンライン付与／利用・利用条件）。
  // 変更は今後の注文・付与にだけ効き、過去の台帳・注文スナップショットは変わらない
  if (b.pointsEnabled !== undefined) db.settings.pointsEnabled = !!b.pointsEnabled;
  if (b.onlinePointsEarnEnabled !== undefined) {
    if (typeof b.onlinePointsEarnEnabled !== 'boolean') return send(res, 400, { ok: false, error: 'オンライン注文のポイント付与の設定が不正です' });
    db.settings.onlinePointsEarnEnabled = b.onlinePointsEarnEnabled;
  }
  if (b.onlinePointsRedeemEnabled !== undefined) {
    if (typeof b.onlinePointsRedeemEnabled !== 'boolean') return send(res, 400, { ok: false, error: 'オンライン注文のポイント利用の設定が不正です' });
    db.settings.onlinePointsRedeemEnabled = b.onlinePointsRedeemEnabled;
  }
  if (b.pointRedeemMin !== undefined) {
    const v = Number(b.pointRedeemMin);
    if (!Number.isInteger(v) || v < 1 || v > 1000000) return send(res, 400, { ok: false, error: '最低利用ポイントは1〜1,000,000の整数で入力してください' });
    db.settings.pointRedeemMin = v;
  }
  if (b.pointRedeemMaxPercent !== undefined) {
    const v = Number(b.pointRedeemMaxPercent);
    if (!Number.isInteger(v) || v < 1 || v > 100) return send(res, 400, { ok: false, error: 'ポイント利用の上限は商品小計の1〜100%の整数で入力してください' });
    db.settings.pointRedeemMaxPercent = v;
  }
  if (b.pointEarnAmount !== undefined) {
    const v = Number(b.pointEarnAmount);
    if (!Number.isInteger(v) || v < 1 || v > 1000000) return send(res, 400, { ok: false, error: 'ポイント付与の金額（◯円ごと）は1〜1,000,000の整数で入力してください' });
    db.settings.pointEarnAmount = v;
  }
  if (b.pointEarnPoints !== undefined) {
    const v = Number(b.pointEarnPoints);
    if (!Number.isInteger(v) || v < 1 || v > 100000) return send(res, 400, { ok: false, error: '付与ポイント数は1〜100,000の整数で入力してください' });
    db.settings.pointEarnPoints = v;
  }
  if (b.rankingEnabled !== undefined) {
    if (typeof b.rankingEnabled !== 'boolean') return send(res, 400, { ok: false, error: 'ランキング表示の設定が不正です' });
    db.settings.rankingEnabled = b.rankingEnabled;
  }
  if (b.deliveryTimeSlotEnabled !== undefined) {
    if (typeof b.deliveryTimeSlotEnabled !== 'boolean') return send(res, 400, { ok: false, error: '配送希望時間帯の設定が不正です' });
    db.settings.deliveryTimeSlotEnabled = b.deliveryTimeSlotEnabled;
  }
  if (b.label72295 !== undefined) db.settings.label72295 = normalizeLabel72295(b.label72295);
  saveDB();
  send(res, 200, { ok: true });
});
/* 会員ランク設定の更新（店舗管理のみ）。ランクは2〜10段階で追加・削除でき、
   名前と条件（件数・金額）を変更できる。初期ランク（先頭）は削除できず条件は0に固定し、
   上のランクほど条件が緩くならないよう単調性を検証する。商品のランク制限に
   使われているランクの削除は、保存全体を止めて理由を返す（黙って付け替えない）。
   アイコンは専用APIでのみ変更し、名前・条件の保存ではIDごとに引き継ぐ。
   削除したランクのアイコン画像ファイルは消去する。
   変更は判定に即時反映され、過去の注文記録自体は変わらない */
route('PUT', '/api/admin/rank-tiers', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  if (!Array.isArray(b.tiers)) return send(res, 400, { ok: false, error: 'ランク設定が必要です' });
  if (b.tiers.length < RANK_TIER_MIN || b.tiers.length > RANK_TIER_MAX) {
    return send(res, 400, { ok: false, error: `ランクは${RANK_TIER_MIN}〜${RANK_TIER_MAX}段階で設定してください（現在 ${b.tiers.length} 段階）` });
  }
  const current = normalizeRankTiers(db.rankTiers);
  const currentById = new Map(current.map((t) => [t.id, t]));
  const seen = new Set();
  const tiers = [];
  for (let i = 0; i < b.tiers.length; i++) {
    const t = b.tiers[i];
    if (!t || typeof t !== 'object' || !isValidRankTierId(t.id)) return send(res, 400, { ok: false, error: 'ランク設定が不正です' });
    if (seen.has(t.id)) return send(res, 400, { ok: false, error: 'ランク設定が重複しています' });
    seen.add(t.id);
    const name = typeof t.name === 'string' ? t.name.trim() : '';
    if (!name || name.length > 20) return send(res, 400, { ok: false, error: 'ランク名は1〜20文字で入力してください' });
    const minCount = (t.minCount === '' || t.minCount === null || typeof t.minCount === 'boolean') ? NaN : Number(t.minCount);
    const minAmount = (t.minAmount === '' || t.minAmount === null || typeof t.minAmount === 'boolean') ? NaN : Number(t.minAmount);
    if (!Number.isInteger(minCount) || minCount < 0 || minCount > RANK_MIN_COUNT_MAX) return send(res, 400, { ok: false, error: 'ランク条件の購入回数は0〜100,000の整数で入力してください' });
    if (!Number.isInteger(minAmount) || minAmount < 0 || minAmount > RANK_MIN_AMOUNT_MAX) return send(res, 400, { ok: false, error: 'ランク条件の累計金額は0〜100,000,000の整数で入力してください' });
    const curIcon = (currentById.get(t.id) || {}).icon || '';
    // ランク別ポイント付与レート上書き：両方空欄なら全体レートに従う（null）。
    // 片方だけ入力・不正値は保存全体を止める
    const peaRaw = (t.pointEarnAmount === '' || t.pointEarnAmount === null || t.pointEarnAmount === undefined) ? null : Number(t.pointEarnAmount);
    const pepRaw = (t.pointEarnPoints === '' || t.pointEarnPoints === null || t.pointEarnPoints === undefined) ? null : Number(t.pointEarnPoints);
    if ((peaRaw === null) !== (pepRaw === null)) {
      return send(res, 400, { ok: false, error: `「${name}」のポイント付与レートは「◯円ごとに◯ポイント」の両方を入力するか、両方空欄（全体レートに従う）にしてください` });
    }
    if (peaRaw !== null && (!Number.isInteger(peaRaw) || peaRaw < 1 || peaRaw > 1000000
      || !Number.isInteger(pepRaw) || pepRaw < 1 || pepRaw > 10000)) {
      return send(res, 400, { ok: false, error: `「${name}」のポイント付与レートは対象額1〜1,000,000円・付与1〜10,000ポイントの整数で入力してください` });
    }
    tiers.push({ id: t.id, name, minCount: i === 0 ? 0 : minCount, minAmount: i === 0 ? 0 : minAmount, icon: curIcon,
      pointEarnAmount: peaRaw, pointEarnPoints: pepRaw });
  }
  if (tiers[0].id !== current[0].id) {
    return send(res, 400, { ok: false, error: `初期ランク「${current[0].name}」は削除できません` });
  }
  for (let i = 1; i < tiers.length; i++) {
    if (tiers[i].minCount < tiers[i - 1].minCount || tiers[i].minAmount < tiers[i - 1].minAmount) {
      return send(res, 400, { ok: false, error: '上のランクの条件は、下のランクより緩くできません（購入回数・累計金額とも下のランク以上にしてください）' });
    }
  }
  const deleted = current.filter((t) => !seen.has(t.id));
  for (const t of deleted) {
    const used = db.products.filter((p) => p.minRank === t.id).length;
    if (used > 0) {
      return send(res, 400, { ok: false, error: `「${t.name}」ランクは${used}件の商品のランク制限に使われているため削除できません。先にその商品のランク制限を変更してください` });
    }
  }
  db.rankTiers = tiers;
  const keptIcons = new Set(tiers.map((t) => t.icon).filter(Boolean));
  for (const t of deleted) if (t.icon && !keptIcons.has(t.icon)) deleteUploadFile(t.icon);
  saveDB();
  send(res, 200, { ok: true, rankTiers: rankTiersView() });
});
/* ランクアイコン（ランク名の横に表示する画像）：現在のランクごとに設定・差し替え・削除できる。
   未設定（空文字）のときはランク名のみの従来表示。店舗アイコンと同じ保存方式 */
route('POST', '/api/admin/rank-tiers/:id/icon', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  db.rankTiers = normalizeRankTiers(db.rankTiers);
  const tier = db.rankTiers.find((t) => t.id === p.id);
  if (!tier) return send(res, 404, { ok: false, error: 'ランクが見つかりません' });
  const b = await readBody(req);
  const parsed = parseImageData(b.data, 5 * 1024 * 1024, false);
  if (!parsed) return send(res, 400, { ok: false, error: 'JPEG/PNG画像が必要です（5MBまで）' });
  const fname = `rank-icon-${String(p.id).replace(/[^A-Za-z0-9_-]/g, '-')}-${Date.now()}-${crypto.randomBytes(8).toString('hex')}.${parsed.ext}`;
  fs.writeFileSync(path.join(UPLOAD_DIR, fname), parsed.buf);
  deleteUploadFile(tier.icon);
  tier.icon = '/uploads/' + fname;
  saveDB();
  send(res, 200, { ok: true, url: tier.icon, rankTiers: rankTiersView() });
});
route('DELETE', '/api/admin/rank-tiers/:id/icon', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  db.rankTiers = normalizeRankTiers(db.rankTiers);
  const tier = db.rankTiers.find((t) => t.id === p.id);
  if (!tier) return send(res, 404, { ok: false, error: 'ランクが見つかりません' });
  deleteUploadFile(tier.icon);
  tier.icon = '';
  saveDB();
  send(res, 200, { ok: true, url: '', rankTiers: rankTiersView() });
});
/* 発送元に合わせた送料初期値（目安）：管理画面のボタンから呼ばれ、その時だけ編集欄へ反映するための値を返す。
   ここでは保存しない（実際の保存は配送方法の更新で行う） */
route('GET', '/api/admin/shipping-defaults', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const area = areaOfPref(db.settings.originPrefecture || '兵庫県') || '関西';
  send(res, 200, { ok: true, originArea: area, table: shippingDefaultsForOrigin(area) });
});
/* ---- 配送方法の管理（追加・編集・削除） ---- */
/* サイズ別送料表の入力検証（不正値は保存前に400で弾く） */
function validateSizeTableInput(v) {
  if (v === undefined || v === null) return null;
  if (typeof v !== 'object' || Array.isArray(v)) return 'サイズ別送料表が不正です';
  for (const size of PARCEL_SIZE_TIERS) {
    const row = v[size];
    if (row === undefined) continue;
    if (!row || typeof row !== 'object' || Array.isArray(row)) return 'サイズ別送料表が不正です';
    for (const name of AREA_NAMES) {
      const fee = row[name];
      if (fee !== undefined && fee !== null && fee !== '' && (!Number.isInteger(Number(fee)) || Number(fee) < 0 || Number(fee) > 999999)) {
        return 'サイズ別送料は0〜999,999円の整数で入力してください';
      }
    }
  }
  return null;
}
/* 送料（全国一律・エリア別）の入力検証。小数・負数・巨大値を保存前に弾く
   （小数送料は合計・Stripe明細が小数になり決済が壊れるため） */
function validateDeliveryFeeInput(b) {
  if (b.flatFee !== undefined && b.flatFee !== '' && b.flatFee !== null
    && (!Number.isInteger(Number(b.flatFee)) || Number(b.flatFee) < 0 || Number(b.flatFee) > 999999)) {
    return '全国一律の送料は0〜999,999円の整数で入力してください';
  }
  if (b.table !== undefined && b.table !== null) {
    if (typeof b.table !== 'object' || Array.isArray(b.table)) return 'エリア別送料表が不正です';
    for (const name of AREA_NAMES) {
      const fee = b.table[name];
      if (fee !== undefined && fee !== null && fee !== ''
        && (!Number.isInteger(Number(fee)) || Number(fee) < 0 || Number(fee) > 999999)) {
        return 'エリア別送料は0〜999,999円の整数で入力してください';
      }
    }
  }
  return null;
}
function deliveryMethodFromBody(b, base) {
  const d = base || { table: null };
  if (b.name !== undefined) d.name = String(b.name).trim();
  if (b.type !== undefined && DELIVERY_TYPES.includes(b.type)) d.type = b.type;
  if (b.flatFee !== undefined) d.flatFee = Math.max(0, yen(b.flatFee));
  if (b.packingFee !== undefined && b.packingFee !== '' && b.packingFee !== null) d.packingFee = Number(b.packingFee);
  if (b.small !== undefined) d.small = !!b.small;
  if (b.active !== undefined) d.active = !!b.active;
  // 説明文（補償等）。指定があればそのまま保存（空欄＝表示なし）。
  // 新規追加で未指定のときだけ、方法名から初期値を入れる
  if (b.description !== undefined) d.description = normalizeDeliveryDescription(b.description);
  else if (d.description === undefined) d.description = defaultDeliveryDescription(d);
  // 宅急便コンパクトは専用BOX前提のため、種類・小型扱い・サイズ別表は固定する
  // （名前・エリア別送料・梱包料金・有効／無効は管理画面で編集できる）
  if (isCompactDeliveryMethod(d)) { d.compact = true; d.type = 'regional'; d.small = true; d.sizeTable = null; }
  // 梱包料金が未指定・不正値なら初期値（小型50円・大型160円・無料0円）にする
  if (!isValidPackingFee(d.packingFee)) d.packingFee = defaultPackingFeeForMethod(d);
  if (b.table !== undefined && b.table && typeof b.table === 'object') {
    const t = {};
    for (const name of AREA_NAMES) t[name] = Math.max(0, yen(b.table[name]));
    d.table = t;
  }
  if (d.type === 'regional' && !d.table) d.table = { ...DEFAULT_SHIPPING_TABLE };
  // サイズ別送料表：null＝無効（従来料金）、オブジェクト＝有効（欠けた分は現在の表で補完）。
  // 地域別以外では使わないため常に null にする
  if (b.sizeTable !== undefined) d.sizeTable = b.sizeTable === null ? null : normalizeSizeTable(b.sizeTable, d.table);
  if (d.type !== 'regional' || isCompactDeliveryMethod(d)) d.sizeTable = null;
  else if (d.sizeTable) d.sizeTable = normalizeSizeTable(d.sizeTable, d.table);
  return d;
}
route('POST', '/api/admin/delivery-methods', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  if (!b.name || !String(b.name).trim()) return send(res, 400, { ok: false, error: '配送方法の名前が必要です' });
  if (b.type !== undefined && !DELIVERY_TYPES.includes(b.type)) return send(res, 400, { ok: false, error: '配送方法の種類が不正です' });
  if (b.packingFee !== undefined && b.packingFee !== '' && b.packingFee !== null && !isValidPackingFee(Number(b.packingFee))) return send(res, 400, { ok: false, error: '梱包料金は0〜999,999円の整数で入力してください' });
  const feeErr = validateDeliveryFeeInput(b);
  if (feeErr) return send(res, 400, { ok: false, error: feeErr });
  const sizeErr = validateSizeTableInput(b.sizeTable);
  if (sizeErr) return send(res, 400, { ok: false, error: sizeErr });
  const d = deliveryMethodFromBody(b, { id: uid(), name: '', type: 'flat', table: null, sizeTable: null, flatFee: 0, small: false, active: true });
  db.settings.deliveryMethods.push(d); saveDB();
  send(res, 200, { ok: true, method: deliveryMethodPublic(d) });
});
route('PUT', '/api/admin/delivery-methods/:id', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const d = deliveryMethodById(p.id);
  if (!d) return send(res, 404, { ok: false, error: '配送方法が見つかりません' });
  const b = await readBody(req);
  if (b.name !== undefined && !String(b.name).trim()) return send(res, 400, { ok: false, error: '配送方法の名前が必要です' });
  if (b.type !== undefined && !DELIVERY_TYPES.includes(b.type)) return send(res, 400, { ok: false, error: '配送方法の種類が不正です' });
  if (b.packingFee !== undefined && b.packingFee !== '' && b.packingFee !== null && !isValidPackingFee(Number(b.packingFee))) return send(res, 400, { ok: false, error: '梱包料金は0〜999,999円の整数で入力してください' });
  const feeErr = validateDeliveryFeeInput(b);
  if (feeErr) return send(res, 400, { ok: false, error: feeErr });
  const sizeErr = validateSizeTableInput(b.sizeTable);
  if (sizeErr) return send(res, 400, { ok: false, error: sizeErr });
  deliveryMethodFromBody(b, d);
  saveDB();
  send(res, 200, { ok: true, method: deliveryMethodPublic(d) });
});
route('DELETE', '/api/admin/delivery-methods/:id', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  db.settings.deliveryMethods = db.settings.deliveryMethods.filter((d) => d.id !== p.id);
  // 削除した配送方法のIDは、商品の発送可能配送方法の制限からも取り除く
  // （制限が空になれば null＝全て可に戻る）
  for (const prod of db.products) {
    if (Array.isArray(prod.allowedDeliveryMethodIds) && prod.allowedDeliveryMethodIds.includes(p.id)) {
      prod.allowedDeliveryMethodIds = normalizeAllowedDeliveryMethodIds(
        prod.allowedDeliveryMethodIds.filter((id) => id !== p.id));
    }
  }
  saveDB();
  send(res, 200, { ok: true });
});
/* ヤマト宅急便運賃プリセット（関西発・現金決済・税込、2026-12-27公式確認）を
   この配送方法のサイズ別送料表へ適用する（既存の表は上書き。エリア別送料表は変えない） */
route('POST', '/api/admin/delivery-methods/:id/yamato-preset', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const d = deliveryMethodById(p.id);
  if (!d) return send(res, 404, { ok: false, error: '配送方法が見つかりません' });
  if (isCompactDeliveryMethod(d)) return send(res, 400, { ok: false, error: '宅急便コンパクトは専用BOXのエリア別送料で計算するため、サイズ別送料は使えません' });
  if (d.type !== 'regional') return send(res, 400, { ok: false, error: 'サイズ別送料は地域別の配送方法にだけ適用できます' });
  d.sizeTable = yamatoKansaiSizeTable();
  saveDB();
  send(res, 200, { ok: true, method: deliveryMethodPublic(d) });
});
/* ゆうパック運賃プリセット（兵庫発・基本運賃・税込、2026-12-17公式確認）を
   この配送方法のサイズ別送料表へ適用する（既存の表は上書き。エリア別送料表は変えない） */
route('POST', '/api/admin/delivery-methods/:id/yupack-preset', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const d = deliveryMethodById(p.id);
  if (!d) return send(res, 404, { ok: false, error: '配送方法が見つかりません' });
  if (d.type !== 'regional') return send(res, 400, { ok: false, error: 'サイズ別送料は地域別の配送方法にだけ適用できます' });
  d.sizeTable = yuPackHyogoSizeTable();
  saveDB();
  send(res, 200, { ok: true, method: deliveryMethodPublic(d) });
});
/* ---- オークション管理 ---- */
/* 管理向けのオークション表現（入札者名は実名で出す） */
function auctionAdmin(a) {
  const top = auctionTopBid(a);
  const winner = a.winnerId ? db.members.find((m) => m.id === a.winnerId) : null;
  const order = auctionActiveOrder(a);
  const nickOf = (bid) => {
    if (!bid) return '';
    const mm = db.members.find((x) => x.id === bid.memberId);
    return mm ? (mm.nickname || '') : (bid.nickname || '');
  };
  return {
    ...a,
    image: imageUrlOrEmpty(a.image),
    bids: (a.bids || []).map((b) => ({ ...b, nickname: nickOf(b) })),
    status: auctionStatus(a),
    currentPrice: auctionCurrentPrice(a),
    bidCount: a.bids ? a.bids.length : 0,
    topBidderName: top ? top.name : null,
    topBidderNickname: nickOf(top),
    winnerName: winner ? winner.name : (top && a.winnerId ? top.name : null),
    winnerNickname: winner ? (winner.nickname || '') : nickOf(top && a.winnerId ? top : null),
    orderNumber: order ? order.number : null,
  };
}
function auctionFromBody(b, base) {
  const a = base;
  if (b.title !== undefined) a.title = String(b.title).trim();
  if (b.description !== undefined) a.description = String(b.description);
  if (b.startPrice !== undefined) a.startPrice = Math.max(0, yen(b.startPrice));
  if (b.buyNowPrice !== undefined) a.buyNowPrice = Math.max(0, yen(b.buyNowPrice));
  if (b.increment !== undefined) a.increment = Math.max(1, yen(b.increment) || 100);
  if (b.startsAt !== undefined) a.startsAt = new Date(b.startsAt).toISOString();
  if (b.endsAt !== undefined) a.endsAt = new Date(b.endsAt).toISOString();
  return a;
}
function validateAuction(a, isNew) {
  if (!a.title) return 'タイトルが必要です';
  if (!(yen(a.startPrice) >= 1)) return '開始価格は1円以上で設定してください';
  if (yen(a.buyNowPrice) > 0 && yen(a.buyNowPrice) <= yen(a.startPrice)) return '即決価格は開始価格より高く設定してください（0＝即決なし）';
  if (isNaN(new Date(a.startsAt).getTime()) || isNaN(new Date(a.endsAt).getTime())) return '開始日時・終了日時が不正です';
  if (new Date(a.endsAt).getTime() <= new Date(a.startsAt).getTime()) return '終了日時は開始日時より後に設定してください';
  return null;
}
route('GET', '/api/admin/auctions', async (req, res) => {
  if (!needAdmin(req, res)) return;
  finalizeAuctions();
  const list = [...db.auctions].sort((a, b) => String(b.createdAt).localeCompare(String(a.createdAt))).map(auctionAdmin);
  send(res, 200, { ok: true, auctions: list });
});
route('POST', '/api/admin/auctions', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  const a = auctionFromBody(b, {
    id: uid(), title: '', description: '', image: imageUrlOrEmpty(b.image),
    startPrice: 0, buyNowPrice: 0, increment: 100,
    startsAt: new Date().toISOString(), endsAt: new Date(Date.now() + 3 * 24 * 60 * 60 * 1000).toISOString(),
    bids: [], winnerId: null, prizeProductId: null, orderId: null, finalizedAt: null,
    createdAt: new Date().toISOString(),
  });
  const err = validateAuction(a, true);
  if (err) return send(res, 400, { ok: false, error: err });
  if (b.imageUrl) {
    try { a.image = await fetchImageToUploads(b.imageUrl, 'auction-' + a.id); }
    catch (e) { return send(res, 400, { ok: false, error: '画像URLから読み込めませんでした：' + e.message }); }
  }
  db.auctions.push(a); saveDB();
  send(res, 200, { ok: true, auction: auctionAdmin(a) });
});
route('PUT', '/api/admin/auctions/:id', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  finalizeAuctions();
  const a = db.auctions.find((x) => x.id === p.id);
  if (!a) return send(res, 404, { ok: false, error: 'オークションが見つかりません' });
  if (a.finalizedAt) return send(res, 400, { ok: false, error: '終了したオークションは編集できません' });
  const b = await readBody(req);
  // 入札が入った出品は、価格条件と開始日時の変更を禁止する（入札者との公平性のため）。終了日時の延長と文言の修正は可
  if (a.bids.length) {
    if (b.startPrice !== undefined && yen(b.startPrice) !== yen(a.startPrice)) return send(res, 400, { ok: false, error: '入札がある出品の開始価格は変更できません' });
    if (b.buyNowPrice !== undefined && yen(b.buyNowPrice) !== yen(a.buyNowPrice)) return send(res, 400, { ok: false, error: '入札がある出品の即決価格は変更できません' });
    if (b.increment !== undefined && yen(b.increment) !== yen(a.increment)) return send(res, 400, { ok: false, error: '入札がある出品の入札単位は変更できません' });
    if (b.startsAt !== undefined && new Date(b.startsAt).getTime() !== new Date(a.startsAt).getTime()) return send(res, 400, { ok: false, error: '入札がある出品の開始日時は変更できません' });
    if (b.endsAt !== undefined && new Date(b.endsAt).getTime() < new Date(a.endsAt).getTime()) return send(res, 400, { ok: false, error: '入札がある出品の終了日時は延長のみ可能です' });
  }
  auctionFromBody(b, a);
  const err = validateAuction(a, false);
  if (err) return send(res, 400, { ok: false, error: err });
  if (b.image !== undefined) { const v = imageUrlOrEmpty(b.image); if (a.image && a.image !== v) deleteUploadFile(a.image); a.image = v; }
  if (b.imageUrl) {
    try {
      const v = await fetchImageToUploads(b.imageUrl, 'auction-' + a.id);
      if (a.image && a.image !== v) deleteUploadFile(a.image);
      a.image = v;
    } catch (e) { return send(res, 400, { ok: false, error: '画像URLから読み込めませんでした：' + e.message }); }
  }
  saveDB();
  send(res, 200, { ok: true, auction: auctionAdmin(a) });
});
/* 期限切れ・不落札の再出品（§167）：同じタイトル・説明・価格・画像で新しい出品を作る。
   元の出品は履歴として残り、落札分商品は引き継がない。開始＝今、終了＝3日後（編集で変更可） */
route('POST', '/api/admin/auctions/:id/relist', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  finalizeAuctions();
  const src = db.auctions.find((x) => x.id === p.id);
  if (!src) return send(res, 404, { ok: false, error: 'オークションが見つかりません' });
  if (!src.finalizedAt) return send(res, 400, { ok: false, error: '開催中・開催前の出品は再出品できません' });
  if (auctionActiveOrder(src)) return send(res, 400, { ok: false, error: '落札分の注文が作成されているため再出品できません' });
  const now = Date.now();
  const a = {
    id: uid(), title: src.title, description: src.description || '', image: imageUrlOrEmpty(src.image),
    startPrice: yen(src.startPrice), buyNowPrice: yen(src.buyNowPrice), increment: yen(src.increment) || 100,
    startsAt: new Date(now).toISOString(), endsAt: new Date(now + 3 * 24 * 60 * 60 * 1000).toISOString(),
    bids: [], winnerId: null, prizeProductId: null, orderId: null, finalizedAt: null,
    prizeExpiresAt: null, relistedFrom: src.id,
    createdAt: new Date(now).toISOString(),
  };
  db.auctions.push(a); saveDB();
  send(res, 200, { ok: true, auction: auctionAdmin(a) });
});
route('DELETE', '/api/admin/auctions/:id', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  finalizeAuctions();
  const a = db.auctions.find((x) => x.id === p.id);
  if (!a) return send(res, 404, { ok: false, error: 'オークションが見つかりません' });
  // 安全側：入札がある開催中（未確定）の出品と、落札分の注文が作られた出品は削除できない
  if (a.bids.length && !a.finalizedAt) return send(res, 400, { ok: false, error: '入札がある開催中の出品は削除できません（終了後に削除してください）' });
  if (auctionActiveOrder(a)) return send(res, 400, { ok: false, error: '落札分の注文が作成されているため削除できません' });
  // 未注文の落札分商品が残っていれば一緒に削除する
  if (a.prizeProductId) {
    const prod = db.products.find((x) => x.id === a.prizeProductId);
    if (prod) { deleteUploadFile(prod.image && prod.image !== a.image ? prod.image : ''); db.products = db.products.filter((x) => x.id !== prod.id); }
  }
  deleteUploadFile(a.image);
  db.auctions = db.auctions.filter((x) => x.id !== p.id);
  saveDB();
  send(res, 200, { ok: true });
});
/* オークション画像のアップロード（商品画像と同じ base64＋切り取り方式） */
route('POST', '/api/admin/auctions/:id/image', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const a = db.auctions.find((x) => x.id === p.id);
  if (!a) return send(res, 404, { ok: false, error: 'オークションが見つかりません' });
  const b = await readBody(req);
  const parsed = parseImageData(b.data, 10 * 1024 * 1024, false);
  if (!parsed) return send(res, 400, { ok: false, error: 'JPEG/PNG画像が必要です（10MBまで）' });
  const fname = `auction-${a.id}-${Date.now()}-${crypto.randomBytes(8).toString('hex')}.${parsed.ext}`;
  fs.writeFileSync(path.join(UPLOAD_DIR, fname), parsed.buf);
  deleteUploadFile(a.image);
  a.image = '/uploads/' + fname;
  saveDB();
  send(res, 200, { ok: true, url: a.image, auction: auctionAdmin(a) });
});
route('DELETE', '/api/admin/auctions/:id/image', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const a = db.auctions.find((x) => x.id === p.id);
  if (!a) return send(res, 404, { ok: false, error: 'オークションが見つかりません' });
  deleteUploadFile(a.image);
  a.image = '';
  saveDB();
  send(res, 200, { ok: true, auction: auctionAdmin(a) });
});

/* ---- 抽選販売管理 ---- */
/* 抽選専用画像のファイル削除。当選分商品が同じ画像を参照している間は消さない */
function deleteLotteryImageFile(l) {
  if (l.image && !db.products.some((x) => x.image === l.image)) deleteUploadFile(l.image);
}
function lotteryFromBody(b, base) {
  const l = base;
  if (b.productId !== undefined) l.productId = String(b.productId || '');
  if (b.title !== undefined) l.title = String(b.title).trim();
  if (b.price !== undefined && b.price !== null && b.price !== '') l.price = parseInt(b.price, 10);
  if (b.stock !== undefined && b.stock !== null && b.stock !== '') l.stock = parseInt(b.stock, 10);
  if (b.parcelSize !== undefined) l.parcelSize = String(b.parcelSize || '');
  if (b.description !== undefined) l.description = String(b.description);
  if (b.winnerCount !== undefined) l.winnerCount = parseInt(b.winnerCount, 10);
  if (b.startsAt !== undefined) l.startsAt = new Date(b.startsAt).toISOString();
  if (b.endsAt !== undefined) l.endsAt = new Date(b.endsAt).toISOString();
  if (b.purchaseDeadlineHours !== undefined) l.purchaseDeadlineHours = parseInt(b.purchaseDeadlineHours, 10);
  if (b.minRank !== undefined) l.minRank = String(b.minRank || '');
  if (b.combineAllowed !== undefined) l.combineAllowed = b.combineAllowed === true;
  return l;
}
route('GET', '/api/admin/lotteries', async (req, res) => {
  if (!needAdmin(req, res)) return;
  processLotteries();
  const list = [...ensureLotteries()].sort((a, b) => String(b.createdAt).localeCompare(String(a.createdAt))).map(lotteryAdmin);
  send(res, 200, { ok: true, lotteries: list });
});
route('POST', '/api/admin/lotteries', async (req, res) => {
  if (!needAdmin(req, res)) return;
  processLotteries();
  const b = await readBody(req);
  const prod = db.products.find((x) => x.id === b.productId);
  const l = lotteryFromBody(b, {
    id: uid(), productId: '', title: '', description: '', image: imageUrlOrEmpty(b.image), price: 0, stock: 1, remainingStock: null, parcelSize: '', winnerCount: 1,
    startsAt: new Date().toISOString(), endsAt: new Date(Date.now() + 3 * 24 * 60 * 60 * 1000).toISOString(),
    purchaseDeadlineHours: 48, minRank: '', combineAllowed: true, entries: [], drawnAt: null, cancelledAt: null,
    createdAt: new Date().toISOString(),
  });
  if (prod) { if (!l.title) l.title = prod.name; if (b.price === undefined || b.price === null || b.price === '') l.price = effectivePrice(prod); }
  const err = validateLottery(l, true);
  if (err) return send(res, 400, { ok: false, error: err });
  if (b.imageUrl) {
    try { l.image = await fetchImageToUploads(b.imageUrl, 'lottery-' + l.id); }
    catch (e) { return send(res, 400, { ok: false, error: '画像URLから読み込めませんでした：' + e.message }); }
  }
  ensureLotteries().push(l); saveDB();
  send(res, 200, { ok: true, lottery: lotteryAdmin(l) });
});
route('PUT', '/api/admin/lotteries/:id', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  processLotteries();
  const l = ensureLotteries().find((x) => x.id === p.id);
  if (!l) return send(res, 404, { ok: false, error: '抽選が見つかりません' });
  if (l.drawnAt || l.cancelledAt) return send(res, 400, { ok: false, error: '抽選済み・中止の抽選は編集できません' });
  const b = await readBody(req);
  const before = { ...l };
  lotteryFromBody(b, l);
  if (l.productId !== before.productId) {
    const prod = db.products.find((x) => x.id === l.productId);
    if (prod) { if (!l.title) l.title = prod.name; if (b.price === undefined || b.price === null || b.price === '') l.price = effectivePrice(prod); }
  }
  const err = validateLottery(l, false);
  if (err) { Object.assign(l, before); return send(res, 400, { ok: false, error: err }); }
  if (b.image !== undefined) { const v = imageUrlOrEmpty(b.image); if (l.image && l.image !== v) deleteLotteryImageFile(l); l.image = v; }
  if (b.imageUrl) {
    try {
      const v = await fetchImageToUploads(b.imageUrl, 'lottery-' + l.id);
      if (l.image && l.image !== v) deleteLotteryImageFile(l);
      l.image = v;
    } catch (e) { return send(res, 400, { ok: false, error: '画像URLから読み込めませんでした：' + e.message }); }
  }
  saveDB();
  send(res, 200, { ok: true, lottery: lotteryAdmin(l) });
});
route('POST', '/api/admin/lotteries/:id/cancel', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const l = ensureLotteries().find((x) => x.id === p.id);
  if (!l) return send(res, 404, { ok: false, error: '抽選が見つかりません' });
  if (l.drawnAt) return send(res, 400, { ok: false, error: '抽選済みの抽選は中止できません' });
  if (!l.cancelledAt) {
    l.cancelledAt = new Date().toISOString(); // 対象商品はそのまま通常販売に戻る（在庫は触らない）
    for (const e of (l.entries || [])) {
      if (e.status !== 'entered') continue;
      lotteryNotify(db.members.find((x) => x.id === e.memberId), '抽選中止のお知らせ',
        `「${l.title}」の抽選は中止になりました。ご応募ありがとうございました。`);
    }
    saveDB();
  }
  send(res, 200, { ok: true, lottery: lotteryAdmin(l) });
});
route('POST', '/api/admin/lotteries/:id/draw', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const l = ensureLotteries().find((x) => x.id === p.id);
  if (!l) return send(res, 404, { ok: false, error: '抽選が見つかりません' });
  if (l.cancelledAt) return send(res, 400, { ok: false, error: '中止した抽選は抽選できません' });
  if (drawLottery(l)) saveDB(); // 抽選済みなら何もしない（冪等）
  send(res, 200, { ok: true, lottery: lotteryAdmin(l) });
});
/* 抽選画像のアップロード（商品・オークション画像と同じ base64＋切り取り方式） */
route('POST', '/api/admin/lotteries/:id/image', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const l = ensureLotteries().find((x) => x.id === p.id);
  if (!l) return send(res, 404, { ok: false, error: '抽選が見つかりません' });
  const b = await readBody(req);
  const parsed = parseImageData(b.data, 10 * 1024 * 1024, false);
  if (!parsed) return send(res, 400, { ok: false, error: 'JPEG/PNG画像が必要です（10MBまで）' });
  const fname = `lottery-${l.id}-${Date.now()}-${crypto.randomBytes(8).toString('hex')}.${parsed.ext}`;
  fs.writeFileSync(path.join(UPLOAD_DIR, fname), parsed.buf);
  deleteLotteryImageFile(l);
  l.image = '/uploads/' + fname;
  saveDB();
  send(res, 200, { ok: true, url: l.image, lottery: lotteryAdmin(l) });
});
route('DELETE', '/api/admin/lotteries/:id/image', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const l = ensureLotteries().find((x) => x.id === p.id);
  if (!l) return send(res, 404, { ok: false, error: '抽選が見つかりません' });
  deleteLotteryImageFile(l);
  l.image = '';
  saveDB();
  send(res, 200, { ok: true, lottery: lotteryAdmin(l) });
});

/* ---- お知らせ管理（買取サイトと共通仕様） ---- */
function noticeFromBody(b, base) {
  const n = base;
  if (b.title !== undefined) n.title = String(b.title).trim();
  if (b.body !== undefined) n.body = String(b.body);
  if (b.published !== undefined) n.published = !!b.published;
  return n;
}

/* クーポン管理（§163）：一覧・作成・編集・削除。バーコードは作成時に自動発行し固定。
   削除はオーナーのみ（削除系の既存ルール）で、使用履歴も一緒に消す。
   スタッフは coupons 権限がある場合だけ作成・編集できる */
route('GET', '/api/admin/coupons', async (req, res) => {
  if (!needAdmin(req, res)) return;
  ensureCoupons();
  send(res, 200, { ok: true, coupons: db.coupons.map(couponAdminView),
    categories: [...new Set(db.products.map((x) => x.category).filter(Boolean))],
    products: db.products.filter((x) => !x.prizeFor).map((x) => ({ id: x.id, name: x.name, category: x.category || '' })),
    rankTiers: rankTiersView() });
});
route('POST', '/api/admin/coupons', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  const parsed = parseCouponBody(b, null);
  if (parsed.error) return send(res, 400, { ok: false, error: parsed.error });
  const now = new Date().toISOString();
  const cpn = { id: uid(), barcode: nextCouponBarcode(), ...parsed.fields, createdAt: now, updatedAt: now };
  db.coupons.push(cpn);
  saveDB();
  send(res, 200, { ok: true, coupon: couponAdminView(cpn) });
});
route('PUT', '/api/admin/coupons/:id', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  ensureCoupons();
  const cpn = db.coupons.find((x) => x.id === p.id);
  if (!cpn) return send(res, 404, { ok: false, error: 'クーポンが見つかりません' });
  const b = await readBody(req);
  const parsed = parseCouponBody(b, cpn);
  if (parsed.error) return send(res, 400, { ok: false, error: parsed.error });
  Object.assign(cpn, parsed.fields, { updatedAt: new Date().toISOString() });
  saveDB();
  send(res, 200, { ok: true, coupon: couponAdminView(cpn) });
});
route('DELETE', '/api/admin/coupons/:id', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  ensureCoupons();
  const idx = db.coupons.findIndex((x) => x.id === p.id);
  if (idx < 0) return send(res, 404, { ok: false, error: 'クーポンが見つかりません' });
  const [removed] = db.coupons.splice(idx, 1);
  db.couponUsages = db.couponUsages.filter((u) => u.couponId !== removed.id);
  saveDB();
  send(res, 200, { ok: true });
});
route('GET', '/api/admin/notices', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const list = [...db.notices].sort((a, b) => String(b.createdAt).localeCompare(String(a.createdAt)));
  send(res, 200, { ok: true, notices: list });
});
route('POST', '/api/admin/notices', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  if (!b.title || !String(b.title).trim()) return send(res, 400, { ok: false, error: 'タイトルが必要です' });
  const n = noticeFromBody(b, { id: uid(), title: '', body: '', published: false, createdAt: new Date().toISOString(), updatedAt: new Date().toISOString() });
  db.notices.push(n); saveDB();
  send(res, 200, { ok: true, notice: n });
});
route('PUT', '/api/admin/notices/:id', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const n = db.notices.find((x) => x.id === p.id);
  if (!n) return send(res, 404, { ok: false, error: 'お知らせが見つかりません' });
  const b = await readBody(req);
  if (b.title !== undefined && !String(b.title).trim()) return send(res, 400, { ok: false, error: 'タイトルが必要です' });
  noticeFromBody(b, n);
  n.updatedAt = new Date().toISOString();
  saveDB();
  send(res, 200, { ok: true, notice: n });
});
route('DELETE', '/api/admin/notices/:id', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  db.notices = db.notices.filter((x) => x.id !== p.id);
  saveDB();
  send(res, 200, { ok: true });
});

/* ---- Stripe 設定（管理画面） ----
   キーはDBにのみ保持し、レスポンスには設定有無・出所・末尾4文字だけを出す（キー自体は絶対に返さない） */
function stripeStatusView() {
  const { key, source } = stripeKeySource();
  return {
    configured: !!key,
    source, // 'admin' | 'env' | null
    last4: key ? String(key).slice(-4) : null,
    enabled: db.settings.stripePaymentsEnabled !== false,
    active: stripeEnabled(),
  };
}
route('GET', '/api/admin/stripe', async (req, res) => {
  if (!needAdmin(req, res)) return;
  send(res, 200, { ok: true, stripe: stripeStatusView() });
});
route('PUT', '/api/admin/stripe', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  if (b.clearKey === true) db.settings.stripeSecretKey = '';
  else if (b.secretKey !== undefined && String(b.secretKey).trim() !== '') {
    const key = String(b.secretKey).trim();
    if (!/^sk_(live|test)_/.test(key)) return send(res, 400, { ok: false, error: 'Stripeのシークレットキー（sk_live_… または sk_test_…）を入力してください' });
    db.settings.stripeSecretKey = key;
  }
  if (b.enabled !== undefined) db.settings.stripePaymentsEnabled = !!b.enabled;
  saveDB();
  send(res, 200, { ok: true, stripe: stripeStatusView() });
});
/* 接続テスト：保存済みのキー（無ければ環境変数、リクエストで新しいキーが来ていればそのキー）で
   Stripe API に接続できるか確認する。無効なキーはエラーとして返す */
route('POST', '/api/admin/stripe/test', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  const testKey = b.secretKey && String(b.secretKey).trim() ? String(b.secretKey).trim() : stripeKeySource().key;
  const client = stripeClientForKey(testKey);
  if (!client) return send(res, 400, { ok: false, error: 'Stripeキーが設定されていません' });
  try {
    const acct = await client.accounts.retrieve();
    send(res, 200, {
      ok: true, connected: true,
      accountId: acct.id,
      displayName: (acct.business_profile && acct.business_profile.name) || acct.email || '',
      livemode: !!acct.livemode,
    });
  } catch (e) {
    send(res, 400, { ok: false, connected: false, error: 'Stripeに接続できませんでした：' + (e.message || '不明なエラー') });
  }
});

/* ---- §186 決済方法の選択・Square 設定（管理画面） ----
   トークンはDBにのみ保持し、レスポンスには設定有無・出所・末尾4文字だけを出す */
function paymentStatusView() {
  return {
    provider: paymentProvider(),
    onlineEnabled: onlinePaymentEnabled(),
    terminalConfigured: terminalConfigured(),
    terminalLabel: terminalPaymentMethodLabel(),
  };
}
route('GET', '/api/admin/payment', async (req, res) => {
  if (!needAdmin(req, res)) return;
  send(res, 200, { ok: true, payment: paymentStatusView() });
});
route('PUT', '/api/admin/payment', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  if (!['stripe', 'square'].includes(b.provider)) {
    return send(res, 400, { ok: false, error: '決済方法は Stripe か Square を選んでください' });
  }
  db.settings.paymentProvider = b.provider;
  saveDB();
  send(res, 200, { ok: true, payment: paymentStatusView() });
});
function squareStatusView() {
  const { token, source } = squareTokenSource();
  const s = db.settings;
  return {
    configured: !!token,
    source,
    last4: token ? String(token).slice(-4) : null,
    locationId: squareLocationId(),
    environment: squareEnvironment(),
    enabled: s.squarePaymentsEnabled !== false,
    active: squareEnabled(),
    terminal: {
      enabled: s.squareTerminalEnabled === true,
      deviceId: s.squareTerminalDeviceId || '',
      configured: squareTerminalConfigured(),
    },
  };
}
route('GET', '/api/admin/square', async (req, res) => {
  if (!needAdmin(req, res)) return;
  send(res, 200, { ok: true, square: squareStatusView(), payment: paymentStatusView() });
});
route('PUT', '/api/admin/square', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  if (b.clearToken === true) db.settings.squareAccessToken = '';
  else if (b.accessToken !== undefined && String(b.accessToken).trim() !== '') {
    const token = String(b.accessToken).trim();
    if (token.length < 10 || /\s/.test(token)) return send(res, 400, { ok: false, error: 'Squareアクセストークンを入力してください（空白は含められません）' });
    db.settings.squareAccessToken = token;
  }
  if (b.locationId !== undefined) db.settings.squareLocationId = String(b.locationId || '').trim().slice(0, 64);
  if (b.environment !== undefined) {
    if (!['production', 'sandbox'].includes(b.environment)) return send(res, 400, { ok: false, error: '環境は本番かテストを選んでください' });
    db.settings.squareEnvironment = b.environment;
  }
  if (b.enabled !== undefined) db.settings.squarePaymentsEnabled = !!b.enabled;
  if (b.terminalEnabled !== undefined) db.settings.squareTerminalEnabled = !!b.terminalEnabled;
  if (b.terminalDeviceId !== undefined) db.settings.squareTerminalDeviceId = String(b.terminalDeviceId || '').trim().slice(0, 128);
  saveDB();
  send(res, 200, { ok: true, square: squareStatusView(), payment: paymentStatusView() });
});
/* 接続テスト＋店舗（ロケーション）一覧：保存済みトークン（入力中の新しいトークン・環境が
   あればそちら）で Square API に接続し、選べる店舗を返す */
route('POST', '/api/admin/square/test', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  const token = b.accessToken && String(b.accessToken).trim() ? String(b.accessToken).trim() : squareTokenSource().token;
  if (!token) return send(res, 400, { ok: false, error: 'Squareアクセストークンが設定されていません' });
  const environment = ['production', 'sandbox'].includes(b.environment) ? b.environment : squareEnvironment();
  try {
    const data = await squareApi('GET', '/v2/locations', undefined, { token, environment });
    const locations = (data.locations || []).map((l) => ({
      id: l.id, name: l.name || '', status: l.status || '',
      address: l.address ? [l.address.postal_code, l.address.administrative_district_level_1, l.address.locality, l.address.address_line_1].filter(Boolean).join(' ') : '',
    }));
    send(res, 200, { ok: true, connected: true, environment, locations });
  } catch (e) {
    send(res, 400, { ok: false, connected: false, error: 'Squareに接続できませんでした：' + squareErrorMessage(e) });
  }
});
/* Square Terminal ペアリング用デバイスコード発行：端末のサインイン画面で
   「デバイスコード」を選び、表示されたコードを入力するとペアリングされる */
route('POST', '/api/admin/square/terminal/device-code', async (req, res) => {
  if (!needAdmin(req, res)) return;
  if (!squareTokenSource().token) return send(res, 400, { ok: false, error: '先にSquareアクセストークンを設定してください' });
  try {
    const data = await squareApi('POST', '/v2/devices/codes', {
      idempotency_key: crypto.randomUUID(),
      device_code: { name: (db.settings.shopName || 'カードショップ') + ' 店頭レジ', product_type: 'TERMINAL_API' },
    });
    const dc = data && data.device_code;
    if (!dc || !dc.code) return send(res, 502, { ok: false, error: 'デバイスコードを発行できませんでした' });
    send(res, 200, { ok: true, code: dc.code, status: dc.status || '', pairBy: dc.pair_by || null });
  } catch (e) { send(res, 502, { ok: false, error: squareErrorMessage(e) }); }
});
/* ペアリング状態の確認：PAIRED になったデバイスコードからデバイスIDを取り、
   店頭レジで使う端末として保存する */
route('GET', '/api/admin/square/terminal/device-codes', async (req, res) => {
  if (!needAdmin(req, res)) return;
  if (!squareTokenSource().token) return send(res, 400, { ok: false, error: '先にSquareアクセストークンを設定してください' });
  try {
    const data = await squareApi('GET', '/v2/devices/codes?product_type=TERMINAL_API');
    const codes = (data.device_codes || []).map((dc) => ({
      code: dc.code || '', status: dc.status || '', deviceId: dc.device_id || '', name: dc.name || '',
    }));
    const paired = codes.filter((dc) => dc.status === 'PAIRED' && dc.deviceId);
    if (paired.length && db.settings.squareTerminalDeviceId !== paired[paired.length - 1].deviceId) {
      db.settings.squareTerminalDeviceId = paired[paired.length - 1].deviceId;
      saveDB();
    }
    send(res, 200, { ok: true, codes, square: squareStatusView(), payment: paymentStatusView() });
  } catch (e) { send(res, 502, { ok: false, error: squareErrorMessage(e) }); }
});

/* ---- Stripe Terminal 設定（管理画面） ----
   オンライン決済と同じシークレットキーを使う。リーダーID・所在地IDはサーバー側のみ保持し、
   管理画面には設定状態として返す（キー自体は返さない）。譲渡用リセットで消去される。
   日本の所在地は address_kanji（漢字住所）＋ display_name_kanji で登録する */
function stripeTerminalStatusView() {
  const s = db.settings;
  return {
    enabled: s.stripeTerminalEnabled === true,
    readerId: s.stripeTerminalReaderId || '',
    locationId: s.stripeTerminalLocationId || '',
    stripeConfigured: !!stripeKeySource().key,
    configured: stripeTerminalConfigured(),
  };
}
route('GET', '/api/admin/stripe/terminal', async (req, res) => {
  if (!needAdmin(req, res)) return;
  send(res, 200, { ok: true, terminal: stripeTerminalStatusView() });
});
route('PUT', '/api/admin/stripe/terminal', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  if (b.enabled !== undefined) db.settings.stripeTerminalEnabled = !!b.enabled;
  if (b.readerId !== undefined) {
    const v = String(b.readerId || '').trim();
    if (v && !/^tmr_[A-Za-z0-9]+$/.test(v)) return send(res, 400, { ok: false, error: 'リーダーIDは tmr_ で始まる形式で入力してください（空欄で未登録に戻ります）' });
    db.settings.stripeTerminalReaderId = v;
  }
  if (b.locationId !== undefined) {
    const v = String(b.locationId || '').trim();
    if (v && !/^tml_[A-Za-z0-9]+$/.test(v)) return send(res, 400, { ok: false, error: '所在地IDは tml_ で始まる形式で入力してください（空欄で未登録に戻ります）' });
    db.settings.stripeTerminalLocationId = v;
  }
  saveDB();
  send(res, 200, { ok: true, terminal: stripeTerminalStatusView() });
});
function terminalLocationView(loc) {
  const a = loc.address_kanji || loc.address_kana || loc.address || {};
  return {
    id: loc.id,
    displayName: loc.display_name_kanji || loc.display_name_kana || loc.display_name || '',
    address: [a.postal_code, a.state, a.city, a.town, a.line1, a.line2].filter(Boolean).join(' '),
  };
}
route('GET', '/api/admin/stripe/terminal/locations', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const stripe = stripeClientForKey(stripeKeySource().key);
  if (!stripe) return send(res, 400, { ok: false, error: '先にStripeシークレットキーを設定してください' });
  try {
    const list = await stripe.terminal.locations.list({ limit: 100 });
    send(res, 200, { ok: true, locations: (list.data || []).map(terminalLocationView) });
  } catch (e) { send(res, 502, { ok: false, error: terminalErrorMessage(e) }); }
});
route('POST', '/api/admin/stripe/terminal/locations', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  const displayName = String(b.displayName || db.settings.shopName || '').trim();
  const postalCode = String(b.postalCode || '').replace(/[^0-9]/g, '');
  const state = String(b.state || '').trim();
  const city = String(b.city || '').trim();
  const town = String(b.town || '').trim();
  const line1 = String(b.line1 || '').trim();
  if (!displayName || !state || !city || !line1) {
    return send(res, 400, { ok: false, error: '店舗名・都道府県・市区町村・住所（番地まで）を入力してください' });
  }
  const stripe = stripeClientForKey(stripeKeySource().key);
  if (!stripe) return send(res, 400, { ok: false, error: '先にStripeシークレットキーを設定してください' });
  try {
    const loc = await stripe.terminal.locations.create({
      display_name_kanji: displayName,
      address_kanji: {
        country: 'JP', postal_code: postalCode || undefined, state, city,
        town: town || undefined, line1,
      },
    });
    db.settings.stripeTerminalLocationId = loc.id;
    saveDB();
    send(res, 200, { ok: true, location: terminalLocationView(loc), terminal: stripeTerminalStatusView() });
  } catch (e) { send(res, 502, { ok: false, error: terminalErrorMessage(e) }); }
});
route('GET', '/api/admin/stripe/terminal/readers', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const stripe = stripeClientForKey(stripeKeySource().key);
  if (!stripe) return send(res, 400, { ok: false, error: '先にStripeシークレットキーを設定してください' });
  try {
    const list = await stripe.terminal.readers.list({ limit: 100 });
    send(res, 200, {
      ok: true,
      readers: (list.data || []).map((r) => ({
        id: r.id, label: r.label || '', deviceType: r.device_type || '',
        status: r.status || '', locationId: typeof r.location === 'string' ? r.location : (r.location && r.location.id) || '',
      })),
    });
  } catch (e) { send(res, 502, { ok: false, error: terminalErrorMessage(e) }); }
});
/* リーダー登録：端末画面に表示される登録コードと所在地IDで登録し、この店舗のリーダーとして保存する */
route('POST', '/api/admin/stripe/terminal/readers/register', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  const registrationCode = String(b.registrationCode || '').trim();
  const locationId = String(b.locationId || db.settings.stripeTerminalLocationId || '').trim();
  const label = String(b.label || '').trim().slice(0, 64);
  if (!registrationCode) return send(res, 400, { ok: false, error: '端末画面に表示される登録コードを入力してください' });
  if (!/^tml_[A-Za-z0-9]+$/.test(locationId)) return send(res, 400, { ok: false, error: '先に所在地を作成・選択してください' });
  const stripe = stripeClientForKey(stripeKeySource().key);
  if (!stripe) return send(res, 400, { ok: false, error: '先にStripeシークレットキーを設定してください' });
  try {
    const reader = await stripe.terminal.readers.create({
      registration_code: registrationCode, location: locationId,
      label: label || undefined,
    });
    db.settings.stripeTerminalReaderId = reader.id;
    db.settings.stripeTerminalLocationId = locationId;
    saveDB();
    send(res, 200, {
      ok: true,
      reader: { id: reader.id, label: reader.label || '', deviceType: reader.device_type || '', status: reader.status || '' },
      terminal: stripeTerminalStatusView(),
    });
  } catch (e) { send(res, 502, { ok: false, error: terminalErrorMessage(e) }); }
});

/* ---- Star CloudPRNT プリンター用エンドポイント ----
   プリンター本体がポーリング／ジョブ取得／完了確認に来る入口（管理ログインは使わない。
   URL内のトークンが認証）。応答形式は Star CloudPRNT プロトコルに合わせる */
route('POST', '/cloudprnt/:role/:token', async (req, res, p) => {
  const r = cloudPrntAuth(req, res, p.role, p.token);
  if (!r) return;
  // ポーリング本文は空・不正JSONでも受け付ける（機種・ファームウェア差を吸収する）
  let body = {};
  try { body = await readBody(req); } catch { body = {}; }
  const q = new URL(req.url, 'http://localhost').searchParams;
  r.lastPollAt = new Date().toISOString();
  const mac = String((body && body.printerMAC) || q.get('mac') || '').slice(0, 64);
  if (mac) r.mac = mac;
  if (body && body.statusCode !== undefined && body.statusCode !== null) r.statusCode = String(body.statusCode).slice(0, 64);
  const ua = String(req.headers['user-agent'] || '').slice(0, 200);
  if (ua) r.model = ua;
  expirePrintJobs();
  const job = db.printJobs.find((j) => j.role === p.role && j.status === 'queued');
  saveDB();
  if (!job) return send(res, 200, { jobReady: false });
  send(res, 200, { jobReady: true, mediaTypes: [CLOUDPRNT_MEDIA_TYPE], jobToken: job.id });
});
route('GET', '/cloudprnt/:role/:token', async (req, res, p) => {
  const r = cloudPrntAuth(req, res, p.role, p.token);
  if (!r) return;
  const q = new URL(req.url, 'http://localhost').searchParams;
  expirePrintJobs();
  const jobToken = q.get('token');
  let job;
  if (jobToken) {
    job = db.printJobs.find((j) => j.id === jobToken && j.role === p.role);
    if (!job) return send(res, 404, { ok: false, error: 'job not found' });
    // 取得済み・完了済みジョブの再取得は二重印刷防止のため410で断る
    if (job.status !== 'queued') return send(res, 410, { ok: false, error: 'job already delivered' });
  } else {
    // token無しで取りに来る旧ファームウェア向け：最古の未取得ジョブを渡す
    job = db.printJobs.find((j) => j.role === p.role && j.status === 'queued');
    if (!job) return send(res, 404, { ok: false, error: 'no job' });
  }
  job.status = 'sent';
  job.sentAt = new Date().toISOString();
  r.lastPollAt = job.sentAt;
  saveDB();
  const buf = Buffer.from(job.contentB64 || '', 'base64');
  res.writeHead(200, {
    'Content-Type': CLOUDPRNT_MEDIA_TYPE,
    'Content-Length': buf.length,
    'Cache-Control': 'no-store',
  });
  res.end(buf);
});
route('DELETE', '/cloudprnt/:role/:token', async (req, res, p) => {
  const r = cloudPrntAuth(req, res, p.role, p.token);
  if (!r) return;
  req.resume();
  const q = new URL(req.url, 'http://localhost').searchParams;
  const jobToken = q.get('token');
  const code = String(q.get('code') || '');
  const job = jobToken ? db.printJobs.find((j) => j.id === jobToken && j.role === p.role) : null;
  // 不明なジョブでも200を返す（プリンターが確認を繰り返すループを止めるため）
  if (!job) return send(res, 200, { ok: true });
  if (job.status !== 'completed') {
    if (code.startsWith('200')) {
      job.status = 'completed';
      job.completedAt = new Date().toISOString();
      job.error = '';
    } else {
      job.status = 'failed';
      job.completedAt = new Date().toISOString();
      job.error = code ? ('プリンターエラー: ' + code.slice(0, 100)) : '印刷エラー';
    }
    saveDB();
  }
  send(res, 200, { ok: true });
});

/* ---- Star CloudPRNT 管理API（店舗管理のみ） ----
   トークンを含むため管理ログイン必須。公開API・お客様画面には出さない */
route('GET', '/api/admin/cloudprnt', async (req, res) => {
  if (!needAdmin(req, res)) return;
  send(res, 200, { ok: true, ...cloudPrntAdminView(req.adminActor) });
});
route('PUT', '/api/admin/cloudprnt', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  ensureCloudPrnt();
  if (typeof b.drawerKickOnCashSale === 'boolean') db.settings.cloudPrnt.drawerKickOnCashSale = b.drawerKickOnCashSale;
  if (b.role === undefined && typeof b.drawerKickOnCashSale === 'boolean') { saveDB(); return send(res, 200, { ok: true, ...cloudPrntAdminView(req.adminActor) }); }
  const r = cloudPrntRole(b.role);
  if (!r) return send(res, 400, { ok: false, error: 'プリンターの種類が不正です' });
  if (b.enabled !== undefined) {
    r.enabled = !!b.enabled;
    // 有効化時にトークンが無ければ発行する（48桁hex）。無効化してもトークンは保持する
    if (r.enabled && !r.token) r.token = crypto.randomBytes(24).toString('hex');
  }
  saveDB();
  send(res, 200, { ok: true, ...cloudPrntAdminView(req.adminActor) });
});
route('POST', '/api/admin/cloudprnt/:role/regenerate-token', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const r = cloudPrntRole(p.role);
  if (!r) return send(res, 400, { ok: false, error: 'プリンターの種類が不正です' });
  // 再発行すると旧URLは即座に使えなくなる（プリンター側の設定変更が必要）
  r.token = crypto.randomBytes(24).toString('hex');
  saveDB();
  send(res, 200, { ok: true, ...cloudPrntAdminView(req.adminActor) });
});
route('POST', '/api/admin/cloudprnt/:role/test-print', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  const r = cloudPrntRole(p.role);
  if (!r) return send(res, 400, { ok: false, error: 'プリンターの種類が不正です' });
  if (!r.enabled) return send(res, 400, { ok: false, error: 'プリンターが無効です。先に有効にして、表示されたURLをプリンターに設定してください' });
  const built = buildCloudPrntTest(p.role);
  const job = enqueuePrintJob(p.role, 'test', 'テスト印刷（' + (p.role === 'label' ? 'ラベル' : 'レシート') + '）', built.buffer, built.textPreview);
  send(res, 200, { ok: true, job: printJobView(job), ...cloudPrntAdminView(req.adminActor) });
});

/* レジを開く（テスト／手動）：レシートプリンターに繋いだドロアへ駆動コマンドを送る */
route('POST', '/api/admin/cloudprnt/open-drawer', async (req, res) => {
  if (!needAdmin(req, res)) return;
  ensureCloudPrnt();
  if (!db.settings.cloudPrnt.receipt.enabled) return send(res, 400, { ok: false, error: 'レシートプリンターが有効になっていません。先に有効化してください' });
  const job = enqueueDrawerKick('レジを開く（手動）');
  send(res, 200, { ok: true, job: printJobView(job), queued: 1, ...cloudPrntAdminView(req.adminActor) });
});

/* ---- レジ現金の金種記録API（§131・店舗管理のみ） ---- */
route('GET', '/api/admin/cash-register', async (req, res) => {
  if (!needAdmin(req, res)) return;
  if (ensureCashRegister()) saveDB();
  send(res, 200, { ok: true, ...cashRegisterState() });
});
route('PUT', '/api/admin/cash-register', async (req, res) => {
  if (!needAdmin(req, res)) return;
  ensureCashRegister();
  const b = await readBody(req);
  if (typeof b.denominationPromptOnCashSale !== 'boolean') return send(res, 400, { ok: false, error: '金種入力画面のON/OFFが不正です' });
  db.settings.cashRegister.denominationPromptOnCashSale = b.denominationPromptOnCashSale;
  saveDB();
  send(res, 200, { ok: true, ...cashRegisterState() });
});
/* 補充（入れる）・引き出し（出す）の手入力。開店時の釣り銭は補充で入れる */
route('POST', '/api/admin/cash-register/entries', async (req, res) => {
  if (!needAdmin(req, res)) return;
  ensureCashRegister();
  const b = await readBody(req);
  if (!['deposit', 'withdrawal'].includes(b.type)) return send(res, 400, { ok: false, error: '補充／引き出しの指定が不正です' });
  const norm = normalizeDenominations(b.denominations);
  if (norm.error) return send(res, 400, { ok: false, error: norm.error });
  const entry = {
    id: uid(), createdAt: new Date().toISOString(), type: b.type,
    direction: b.type === 'deposit' ? 'in' : 'out',
    amount: norm.total, denominations: norm.denominations,
    orderId: null, orderNumber: '',
    note: String(b.note || '').trim().slice(0, 200),
  };
  db.cashEntries.push(entry);
  saveDB();
  send(res, 200, { ok: true, entry, ...cashRegisterState() });
});
/* 店頭現金販売で入った金種（注文に紐付け・1注文1件）。合計が販売合計と
   合わない場合は記録せず、差額を返して入力し直してもらう */
route('POST', '/api/admin/cash-register/sale', async (req, res) => {
  if (!needAdmin(req, res)) return;
  ensureCashRegister();
  const b = await readBody(req);
  const order = db.orders.find((o) => o.id === b.orderId);
  if (!order) return send(res, 404, { ok: false, error: '注文が見つかりません' });
  if (order.channel !== 'store' || order.paymentMethod !== '現金' || order.status === 'キャンセル') {
    return send(res, 400, { ok: false, error: '現金で店頭販売した注文だけ金種を記録できます' });
  }
  const saleAmount = yen(order.total);
  if (!(saleAmount > 0)) return send(res, 400, { ok: false, error: '合計が0円のため金種の記録は不要です' });
  if (db.cashEntries.some((e) => e.type === 'sale' && e.orderId === order.id)) {
    return send(res, 409, { ok: false, error: 'この販売の金種は記録済みです' });
  }
  const norm = normalizeDenominations(b.denominations);
  if (norm.error) return send(res, 400, { ok: false, error: norm.error });
  if (norm.total !== saleAmount) {
    return send(res, 400, { ok: false, error: `金種の合計 ${norm.total.toLocaleString('ja-JP')}円 が販売合計 ${saleAmount.toLocaleString('ja-JP')}円 と合いません（差額 ${(norm.total - saleAmount).toLocaleString('ja-JP')}円）`, saleAmount, total: norm.total });
  }
  const entry = {
    id: uid(), createdAt: new Date().toISOString(), type: 'sale', direction: 'in',
    amount: norm.total, denominations: norm.denominations,
    orderId: order.id, orderNumber: order.number || '',
    note: String(b.note || '').trim().slice(0, 200),
  };
  db.cashEntries.push(entry);
  saveDB();
  send(res, 200, { ok: true, entry, ...cashRegisterState() });
});

/* 売上記録（履歴の完了注文）を印刷済みとして記録する（§130・店舗管理のみ・最大100件）。
   印刷ページで「印刷済みとして記録する」を押したときだけ呼ばれる */
route('POST', '/api/admin/orders/sales-record-printed', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  if (!Array.isArray(b.ids) || !b.ids.length) return send(res, 400, { ok: false, error: '印刷した注文を指定してください' });
  if (b.ids.length > 100) return send(res, 400, { ok: false, error: '一度に記録できるのは100件までです' });
  const now = new Date().toISOString();
  let count = 0;
  for (const id of b.ids) {
    const o = db.orders.find((x) => x.id === id);
    if (!o) return send(res, 404, { ok: false, error: '注文が見つかりません' });
    o.salesRecordPrintedAt = now;
    count += 1;
  }
  saveDB();
  send(res, 200, { ok: true, count, salesRecordPrintedAt: now });
});
route('POST', '/api/admin/cloudprnt/jobs/:id/cancel', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  ensureCloudPrnt();
  const job = db.printJobs.find((j) => j.id === p.id);
  if (!job) return send(res, 404, { ok: false, error: '印刷ジョブが見つかりません' });
  if (job.status !== 'queued') return send(res, 400, { ok: false, error: '未印刷のジョブだけ取り消せます' });
  job.status = 'cancelled';
  job.completedAt = new Date().toISOString();
  saveDB();
  send(res, 200, { ok: true, job: printJobView(job), ...cloudPrntAdminView(req.adminActor) });
});
route('POST', '/api/admin/cloudprnt/jobs/:id/reprint', async (req, res, p) => {
  if (!needAdmin(req, res)) return;
  ensureCloudPrnt();
  const src = db.printJobs.find((j) => j.id === p.id);
  if (!src) return send(res, 404, { ok: false, error: '印刷ジョブが見つかりません' });
  const r = cloudPrntRole(src.role);
  if (!r || !r.enabled) return send(res, 400, { ok: false, error: '対象のプリンターが無効です。有効にしてから再印刷してください' });
  const job = enqueuePrintJob(src.role, src.kind, src.title, Buffer.from(src.contentB64 || '', 'base64'), src.textPreview);
  send(res, 200, { ok: true, job: printJobView(job), ...cloudPrntAdminView(req.adminActor) });
});
/* 注文のレシート／領収書をレシートプリンターへ送る（店舗管理のみ）。
   領収書は支払い済み・キャンセル以外の注文だけ（A4領収書と同じ条件） */
route('POST', '/api/admin/cloudprnt/print-order', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  const doc = b.doc === 'invoice' ? 'invoice' : (b.doc === 'receipt' || b.doc === undefined ? 'receipt' : null);
  if (!doc) return send(res, 400, { ok: false, error: '印刷する書類の種類が不正です' });
  const o = db.orders.find((x) => x.id === b.orderId);
  if (!o) return send(res, 404, { ok: false, error: '注文が見つかりません' });
  if (doc === 'invoice' && (!o.paid || o.status === 'キャンセル')) {
    return send(res, 400, { ok: false, error: 'お支払い済みの注文のみ領収書を印刷できます' });
  }
  // §215 領収書送信時に宛名が来たら保存してから印字する（再発行でも同じ宛名）
  if (doc === 'invoice' && b.receiptName !== undefined) {
    const name = normalizeReceiptName(b.receiptName);
    if (name === null) return send(res, 400, { ok: false, error: '宛名は100文字以内で入力してください' });
    o.receiptName = name;
    saveDB();
  }
  const r = cloudPrntRole('receipt');
  if (!r || !r.enabled) return send(res, 400, { ok: false, error: 'レシートプリンターが無効です。店舗情報のCloudPRNT設定で有効にしてください' });
  // 店用控え設定が有効なら、お客様用に続けて店用控えも同じ送信でキューへ入れる（1回で2枚）。
  // 領収書は初期値有効、レシート（店頭レジ含む）は別設定で初期値無効
  const storeCopy = doc === 'invoice' ? receiptStoreCopyEnabled() : registerReceiptStoreCopyEnabled();
  const docLabel = doc === 'invoice' ? '領収書' : 'レシート';
  const jobs = [];
  for (const copyLabel of (storeCopy ? ['', '店用控え'] : [''])) {
    const built = doc === 'invoice'
      ? buildOrderInvoice(o, copyLabel ? { copyLabel } : null)
      : buildOrderReceipt(o, copyLabel ? { copyLabel } : null);
    const job = enqueuePrintJob('receipt', doc === 'invoice' ? 'order-invoice' : 'order-receipt',
      docLabel + (copyLabel ? '（' + copyLabel + '）' : '') + ' ' + o.number, built.buffer, built.textPreview);
    if (job) jobs.push(job);
  }
  // jobs は管理画面のジョブ一覧（全件）として cloudPrntAdminView のものを残し、
  // 今回投入した分は queuedJobs（お客様用→店用控えの順）と count で返す
  send(res, 200, {
    ok: true, ...cloudPrntAdminView(req.adminActor),
    job: jobs.length ? printJobView(jobs[0]) : null,
    queuedJobs: jobs.map(printJobView), count: jobs.length, storeCopy,
  });
});
/* 商品ラベルをラベルプリンターへ送る（店舗管理のみ）。商品ごとに1ジョブ、最大200件。
   all=true は落札分を除く全商品。バーコード未発行の商品は対象外として数える */
route('POST', '/api/admin/cloudprnt/print-labels', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  const r = cloudPrntRole('label');
  if (!r || !r.enabled) return send(res, 400, { ok: false, error: 'ラベルプリンターが無効です。店舗情報のCloudPRNT設定で有効にしてください' });
  // ラベルは状態ごとに別項目。items:[{id,variantId}]／productIds（その商品の全状態）／
  // all=true（在庫のある全状態。売り切れ状態は対象外という従来ルール）を受け付ける
  let targets;
  if (b.all === true) {
    targets = db.products.filter((x) => !x.prizeFor)
      .flatMap((prod) => variantsOf(prod).filter((v) => Number(v.stock || 0) > 0).map((variant) => ({ prod, variant })));
  } else if (Array.isArray(b.items) && b.items.length) {
    targets = [];
    for (const it of b.items) {
      const prod = db.products.find((x) => x.id === (it && (it.id || it.productId)));
      if (!prod) return send(res, 404, { ok: false, error: '商品が見つかりません' });
      const variant = findVariant(prod, (it && it.variantId) || '');
      if (!variant) return send(res, 400, { ok: false, error: `「${prod.name}」の状態が見つかりません` });
      if (!targets.some((t) => t.prod === prod && t.variant === variant)) targets.push({ prod, variant });
    }
  } else if (Array.isArray(b.productIds)) {
    targets = [];
    for (const id of b.productIds) {
      const prod = db.products.find((x) => x.id === id);
      if (!prod) return send(res, 404, { ok: false, error: '商品が見つかりません' });
      for (const variant of variantsOf(prod)) {
        if (!targets.some((t) => t.prod === prod && t.variant === variant)) targets.push({ prod, variant });
      }
    }
  } else {
    return send(res, 400, { ok: false, error: '印刷する商品を指定してください' });
  }
  if (!targets.length) return send(res, 400, { ok: false, error: '印刷できる商品がありません（商品を選んでください）' });
  if (targets.length > 200) return send(res, 400, { ok: false, error: '一度に印刷できるラベルは200件までです' });
  const jobs = [];
  const labelBefore = [];
  for (const { prod, variant } of targets) {
    if (!variant.barcode) continue;
    ensureProductVariants(prod);
    const v = prod.variants.find((x) => x.id === variant.id) || variant;
    const built = buildProductLabel(prod, v);
    const job = enqueuePrintJob('label', 'product-label', '商品ラベル：' + orderItemName(prod, v), built.buffer, built.textPreview);
    if (job) { jobs.push(printJobView(job)); labelBefore.push(labelSnapshotOf(prod, v)); markLabelPrinted(prod, undefined, v); } // 送信（キュー投入）成功時点で印刷済みとして記録
  }
  if (!jobs.length) return send(res, 400, { ok: false, error: 'バーコードが発行された商品がありません' });
  pushLabelHistory('print', labelBefore);
  saveDB();
  send(res, 200, { ok: true, count: jobs.length, jobs, labelUndo: labelUndoView(), ...cloudPrntAdminView(req.adminActor) });
});

/* ブラウザ印刷した商品ラベルを印刷済みとして記録する（店舗管理のみ・最大200件）。
   items: [{id, price}] price は印字した価格（null=価格未設定の下書き）。省略時は現在のラベル価格 */
route('POST', '/api/admin/labels/mark-printed', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  if (!Array.isArray(b.items) || !b.items.length) return send(res, 400, { ok: false, error: '印刷した商品を指定してください' });
  if (b.items.length > 200) return send(res, 400, { ok: false, error: '一度に記録できるラベルは200件までです' });
  const updated = [];
  const labelBefore = [];
  for (const it of b.items) {
    const prod = db.products.find((x) => x.id === (it && (it.id || it.productId)));
    if (!prod) return send(res, 404, { ok: false, error: '商品が見つかりません' });
    if (prod.prizeFor) continue;
    ensureProductVariants(prod);
    const variant = findVariant(prod, (it && it.variantId) || '');
    if (!variant || !variant.barcode) continue;
    if (!labelBefore.some((x) => x.id === prod.id && x.variantId === variant.id)) labelBefore.push(labelSnapshotOf(prod, variant));
    let price;
    if (it.price === null) price = null;
    else if (it.price !== undefined) {
      if (!Number.isInteger(it.price) || it.price < 0) return send(res, 400, { ok: false, error: '印字価格が不正です' });
      price = it.price;
    }
    markLabelPrinted(prod, price, variant);
    if (!updated.some((u) => u.id === prod.id)) updated.push(adminProduct(prod, null, req.adminActor));
  }
  if (!updated.length) return send(res, 400, { ok: false, error: 'ラベル印刷の対象商品がありません' });
  pushLabelHistory('print', labelBefore);
  saveDB();
  send(res, 200, { ok: true, count: labelBefore.length, products: updated, labelUndo: labelUndoView() });
});

/* ラベル印刷記録をリセットして「未印刷」に戻す（店舗管理のみ）。
   ids / productIds のどちらでも受け付ける。売り切れ商品も対象にできる。
   実際に記録があった商品だけを数え、変更前を履歴に残す（「一つ戻る」で復元できる） */
route('POST', '/api/admin/labels/reset', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b = await readBody(req);
  // items:[{id,variantId}]（状態別）／ids・productIds（その商品の全状態）を受け付ける
  const targets = [];
  if (Array.isArray(b.items) && b.items.length) {
    if (b.items.length > 1000) return send(res, 400, { ok: false, error: '一度にリセットできるのは1000件までです' });
    for (const it of b.items) {
      const prod = db.products.find((x) => x.id === (it && (it.id || it.productId)));
      if (!prod) return send(res, 404, { ok: false, error: '商品が見つかりません' });
      if (prod.prizeFor) continue;
      ensureProductVariants(prod);
      const variant = findVariant(prod, (it && it.variantId) || '');
      if (variant && !targets.some((t) => t.prod === prod && t.variant === variant)) targets.push({ prod, variant });
    }
  } else {
    const raw = Array.isArray(b.ids) ? b.ids : (Array.isArray(b.productIds) ? b.productIds : []);
    const ids = [...new Set(raw.map((x) => String(x)))];
    if (!ids.length) return send(res, 400, { ok: false, error: 'リセットする商品を指定してください' });
    if (ids.length > 1000) return send(res, 400, { ok: false, error: '一度にリセットできるのは1000件までです' });
    for (const id of ids) {
      const prod = db.products.find((x) => x.id === id);
      if (!prod) return send(res, 404, { ok: false, error: '商品が見つかりません' });
      if (prod.prizeFor) continue;
      ensureProductVariants(prod);
      for (const variant of prod.variants) targets.push({ prod, variant });
    }
  }
  const changed = targets.filter(({ variant }) => variant.labelPrintedAt || variant.labelPrintedPrice != null);
  const labelBefore = changed.map(({ prod, variant }) => labelSnapshotOf(prod, variant));
  for (const { prod, variant } of changed) {
    variant.labelPrintedAt = null; variant.labelPrintedPrice = null;
    syncProductAggregates(prod);
  }
  pushLabelHistory('reset', labelBefore);
  saveDB();
  const targetProducts = [...new Set(targets.map((t) => t.prod))];
  send(res, 200, { ok: true, count: changed.length, products: targetProducts.map((p) => adminProduct(p, null, req.adminActor)), labelUndo: labelUndoView() });
});

/* ラベル印刷記録の直前の変更（印刷記録／リセット）を1つ戻す（店舗管理のみ）。
   戻した操作自体は履歴に積まない（やり直しはしない） */
route('POST', '/api/admin/labels/undo', async (req, res) => {
  if (!needAdmin(req, res)) return;
  await readBody(req);
  if (!Array.isArray(db.labelHistory) || !db.labelHistory.length) return send(res, 400, { ok: false, error: '戻せる操作がありません' });
  const h = db.labelHistory.pop();
  const updated = [];
  for (const it of h.items) {
    const prod = db.products.find((x) => x.id === it.id);
    if (!prod) continue;
    ensureProductVariants(prod);
    const variant = (it.variantId && prod.variants.find((x) => x.id === it.variantId)) || prod.variants[0];
    variant.labelPrintedAt = typeof it.at === 'string' ? it.at : null;
    variant.labelPrintedPrice = Number.isInteger(it.price) ? it.price : null;
    syncProductAggregates(prod);
    if (!updated.some((u) => u.id === prod.id)) updated.push(adminProduct(prod, null, req.adminActor));
  }
  saveDB();
  send(res, 200, { ok: true, count: updated.length, undoneType: h.type, products: updated, labelUndo: labelUndoView() });
});


/* ---- 売上集計（店舗管理のみ・図で集計） ----
   集計は保存済みレコードからその都度計算する（集計用の保存データは持たないため、
   譲渡用リセットの扱いは元データに従う）。公開API・お客様画面には一切出さない。
   売上＝支払い済み（paid）かつキャンセル以外・取消／返金なしの注文＋店頭販売（POS）。
   金額は税込合計（o.total、送料・梱包料金・消費税込み）で、ランク実績と同じ数え方。
   支払い済みの追加請求は支払い日のオンライン売上に含める（注文件数には数えず、KPIに内訳を出す）。
   日付は支払い日時（paidAt、無い旧注文は注文日時）を日本時間の日付で数える。
   商品別・カテゴリ別は明細金額（単価×数量）の合計で、送料・梱包料金・消費税の加算分は含まない。
   仕入・備品・送料レシートは購入日（date）で集計し、購入日が無いものは全期間のときだけ含める。
   純売上＝総売上−Stripe手数料−返金−紛争（Stripe実額、取れなければ概算手数料率）。
   差引＝純売上−仕入−備品−送料レシートは、在庫の増減や未払い分を考えない大まかな目安（送料レシートは発送時に払った運賃の実費。注文の送料収入とは別に引く） */
const ANALYTICS_PERIODS = ['today', 'week', 'month', 'lastMonth', 'year', 'all', 'custom'];
function analyticsJstToday() {
  return new Date(Date.now() + 9 * 60 * 60 * 1000).toISOString().slice(0, 10);
}
function analyticsJstDate(iso) {
  const t = Date.parse(iso || '');
  if (!Number.isFinite(t)) return null;
  return new Date(t + 9 * 60 * 60 * 1000).toISOString().slice(0, 10);
}
function analyticsAddDays(dateStr, days) {
  const d = new Date(dateStr + 'T00:00:00Z');
  d.setUTCDate(d.getUTCDate() + days);
  return d.toISOString().slice(0, 10);
}
function analyticsValidDate(s) {
  if (!/^\d{4}-\d{2}-\d{2}$/.test(String(s || ''))) return false;
  const d = new Date(s + 'T00:00:00Z');
  return !Number.isNaN(d.getTime()) && d.toISOString().slice(0, 10) === s;
}
/* 期間パラメータの解釈。earliest は全期間の開始日（最も古い対象レコードの日付）。
   戻り値 { period, from, to, granularity } または { error }。粒度は92日を超えると月別 */
function analyticsPeriod(params, earliest) {
  const period = ANALYTICS_PERIODS.includes(params.get('period')) ? params.get('period') : 'month';
  const today = analyticsJstToday();
  let from, to;
  if (period === 'today') { from = to = today; }
  else if (period === 'week') {
    const dow = new Date(today + 'T00:00:00Z').getUTCDay(); // 0=日曜
    from = analyticsAddDays(today, -((dow + 6) % 7)); // 月曜始まり
    to = analyticsAddDays(from, 6);
  } else if (period === 'month') { from = today.slice(0, 8) + '01'; to = analyticsAddDays(today.slice(0, 8) + '01', 32).slice(0, 8) + '01'; to = analyticsAddDays(to, -1); }
  else if (period === 'lastMonth') {
    const firstThis = today.slice(0, 8) + '01';
    to = analyticsAddDays(firstThis, -1);
    from = to.slice(0, 8) + '01';
  } else if (period === 'year') { from = today.slice(0, 4) + '-01-01'; to = today.slice(0, 4) + '-12-31'; }
  else if (period === 'custom') {
    from = params.get('from') || '';
    to = params.get('to') || '';
    if (!analyticsValidDate(from) || !analyticsValidDate(to)) return { error: '開始日と終了日を YYYY-MM-DD 形式で指定してください' };
    if (from > to) return { error: '開始日は終了日以前の日付にしてください' };
  } else { // all
    from = earliest && analyticsValidDate(earliest) ? earliest : today;
    to = today;
    if (from > to) from = to;
  }
  const days = Math.round((Date.parse(to + 'T00:00:00Z') - Date.parse(from + 'T00:00:00Z')) / 86400000) + 1;
  return { period, from, to, days, granularity: days > 92 ? 'month' : 'day' };
}
/* 推移グラフのバケット（日別／月別）を期間分すべて用意する（売上0の日も出す） */
function analyticsBuckets(range) {
  const buckets = [];
  if (range.granularity === 'month') {
    let cur = range.from.slice(0, 7);
    const last = range.to.slice(0, 7);
    while (cur <= last && buckets.length < 240) {
      buckets.push({ key: cur, label: cur.replace('-', '/') });
      const d = new Date(cur + '-01T00:00:00Z');
      d.setUTCMonth(d.getUTCMonth() + 1);
      cur = d.toISOString().slice(0, 7);
    }
  } else {
    let cur = range.from;
    while (cur <= range.to && buckets.length < 1200) {
      buckets.push({ key: cur, label: Number(cur.slice(5, 7)) + '/' + Number(cur.slice(8, 10)) });
      cur = analyticsAddDays(cur, 1);
    }
  }
  return buckets;
}
const analyticsBucketKey = (range, dateStr) => (range.granularity === 'month' ? dateStr.slice(0, 7) : dateStr);
/* 純売上（総売上−Stripe手数料−返金−紛争）。
   Stripeキーがあれば残高トランザクション（balance transactions）を期間分取得し、
   Stripeダッシュボードの総売上高／純売上高と同じ考え方で実額を出す
   （総額＝成功したcharge/paymentの合計、純額＝対象トランザクションのnet合計。
   手数料は 総額−返金−紛争−純額 で逆算し、手数料の返還分も含めて一致させる）。
   キーが無い／APIが失敗したときは、サイト内のStripe決済分に概算手数料率を掛けた
   概算として出し、実額とは表示しない。現金等の店頭売上には手数料を引かない */
function stripeFeeRatePercent() {
  const v = db && db.settings ? db.settings.stripeFeeRatePercent : 3.6;
  return (typeof v === 'number' && Number.isFinite(v) && v >= 0 && v <= 20) ? v : 3.6;
}
const stripeNetCache = new Map(); // key: from|to → { at, value }（60秒だけ保持し、集計の連打でAPIを叩きすぎない）
async function fetchStripeNetByDay(from, to) {
  const { key } = stripeKeySource();
  if (!key) return null;
  const cacheKey = from + '|' + to;
  const hit = stripeNetCache.get(cacheKey);
  if (hit && Date.now() - hit.at < 60 * 1000) return hit.value;
  const stripe = stripeClientForKey(key);
  if (!stripe || !stripe.balanceTransactions || typeof stripe.balanceTransactions.list !== 'function') {
    throw new Error('Stripeクライアントを利用できません');
  }
  // 日本時間の期間 [from 00:00, to+1日 00:00) をUnix秒にする
  const gte = Math.floor(Date.parse(from + 'T00:00:00+09:00') / 1000);
  const lt = Math.floor(Date.parse(analyticsAddDays(to, 1) + 'T00:00:00+09:00') / 1000);
  const byDay = new Map();
  const totals = { gross: 0, refunds: 0, disputes: 0, net: 0, count: 0 };
  let startingAfter = null;
  for (let page = 0; page < 50; page++) { // 上限 50ページ×100件=5,000件
    const params = { created: { gte, lt }, limit: 100 };
    if (startingAfter) params.starting_after = startingAfter;
    const list = await stripe.balanceTransactions.list(params);
    const data = (list && list.data) || [];
    for (const tx of data) {
      if (!tx || (tx.currency && tx.currency !== 'jpy')) continue;
      const type = tx.type || '';
      const isCharge = type === 'charge' || type === 'payment';
      const isRefund = type === 'refund' || type === 'payment_refund';
      const isDispute = type === 'dispute' || type === 'dispute_reversal';
      if (!isCharge && !isRefund && !isDispute) continue;
      const amount = yen(tx.amount); // JPYは最小単位＝円
      const net = yen(tx.net);
      const date = analyticsJstDate(new Date(yen(tx.created) * 1000).toISOString());
      if (!date || date < from || date > to) continue;
      const day = byDay.get(date) || { gross: 0, refunds: 0, disputes: 0, net: 0 };
      if (isCharge && amount > 0) { day.gross += amount; totals.gross += amount; totals.count += 1; }
      if (isRefund) { day.refunds += -amount; totals.refunds += -amount; }
      if (isDispute) { day.disputes += -amount; totals.disputes += -amount; }
      day.net += net; totals.net += net;
      byDay.set(date, day);
    }
    if (!list || !list.has_more || !data.length) break;
    startingAfter = data[data.length - 1].id;
    if (!startingAfter) break;
  }
  const value = { byDay, totals, fees: (totals.gross - totals.refunds - totals.disputes) - totals.net };
  stripeNetCache.set(cacheKey, { at: Date.now(), value });
  if (stripeNetCache.size > 20) stripeNetCache.delete(stripeNetCache.keys().next().value);
  return value;
}
function salesPaymentLabel(o) {
  if (o.channel === 'store') return o.paymentMethod || '現金';
  if (o.payMethod === 'stripe') return 'Stripe（オンライン決済）';
  if (o.payMethod === 'square') return 'Square（オンライン決済）';
  return '店舗案内（注文のみ）';
}
async function salesAnalytics(params, forceGranularity) {
  const eligible = db.orders.filter((o) => o.paid && o.status !== 'キャンセル' && !o.voidedAt && !o.stripeRefundId && !o.squareRefundId);
  const dated = eligible
    .map((o) => ({ o, date: analyticsJstDate(o.paidAt || o.createdAt) }))
    .filter((x) => x.date);
  // 支払い済みの追加請求は支払い日の売上に含める（オンライン売上扱い。注文件数には数えない）
  const paidCharges = ensureAdditionalCharges()
    .filter((c) => c.status === 'paid')
    .map((c) => ({ c, order: db.orders.find((o) => o.id === c.orderId), date: analyticsJstDate(c.paidAt || c.createdAt) }))
    .filter((x) => x.date && x.order && x.order.status !== 'キャンセル' && !x.order.voidedAt && !x.order.stripeRefundId && !x.order.squareRefundId);
  const allDates = [...dated.map((x) => x.date), ...paidCharges.map((x) => x.date)].sort();
  const earliest = allDates.length ? allDates[0] : null;
  const range = analyticsPeriod(params, earliest);
  if (range.error) return range;
  if (forceGranularity) range.granularity = forceGranularity;
  const inRange = dated.filter((x) => x.date >= range.from && x.date <= range.to);
  const series = analyticsBuckets(range).map((b) => ({ ...b, total: 0, count: 0, store: 0, online: 0, stripeGross: 0, squareGross: 0, fee: 0, refund: 0, net: 0 }));
  const byKey = new Map(series.map((b) => [b.key, b]));
  const kpi = { total: 0, count: 0, storeTotal: 0, storeCount: 0, onlineTotal: 0, onlineCount: 0, stripeSiteGross: 0, squareSiteGross: 0, pointsDiscount: 0, pointsDiscountCount: 0, pointsOnlyPoints: 0, pointsOnlyCount: 0, pointsOnlyQty: 0 };
  const paymentMap = new Map();
  const categoryMap = new Map();
  const productMap = new Map();
  const productById = new Map(db.products.map((p) => [p.id, p]));
  for (const { o, date } of inRange) {
    const total = yen(o.total); // ポイント利用後の実際に受け取る額（利用分は売上から引かれている）
    if (orderPointsUsed(o) > 0) { kpi.pointsDiscount += orderPointsUsed(o); kpi.pointsDiscountCount += 1; }
    // ポイント限定商品の交換分はお金の売上に入れず、別KPIで数える
    if (orderPointsOnlyPoints(o) > 0) {
      kpi.pointsOnlyPoints += orderPointsOnlyPoints(o);
      kpi.pointsOnlyCount += 1;
      kpi.pointsOnlyQty += (o.items || []).filter((it) => it.pointsOnly).reduce((sum, it) => sum + yen(it.qty), 0);
    }
    const store = o.channel === 'store';
    kpi.total += total; kpi.count += 1;
    if (store) { kpi.storeTotal += total; kpi.storeCount += 1; }
    else { kpi.onlineTotal += total; kpi.onlineCount += 1; }
    const isStripe = o.payMethod === 'stripe' || (store && o.paymentMethod === TERMINAL_PAYMENT_METHOD);
    const isSquare = o.payMethod === 'square' || (store && o.paymentMethod === TERMINAL_PAYMENT_METHOD_SQUARE);
    if (isStripe) kpi.stripeSiteGross += total;
    if (isSquare) kpi.squareSiteGross += total;
    const bucket = byKey.get(analyticsBucketKey(range, date));
    if (bucket) {
      bucket.total += total; bucket.count += 1;
      if (store) bucket.store += total; else bucket.online += total;
      if (isStripe) bucket.stripeGross += total;
      if (isSquare) bucket.squareGross += total;
    }
    const payLabel = salesPaymentLabel(o);
    const pay = paymentMap.get(payLabel) || { label: payLabel, total: 0, count: 0 };
    pay.total += total; pay.count += 1;
    paymentMap.set(payLabel, pay);
    for (const it of o.items || []) {
      if (it.pointsOnly) continue; // ポイント交換分はカテゴリ別・商品別のお金集計に入れない
      const amount = yen(it.unitPrice) * yen(it.qty);
      const prod = productById.get(it.productId);
      const catLabel = (prod && prod.category) || '未分類';
      const cat = categoryMap.get(catLabel) || { label: catLabel, total: 0, qty: 0 };
      cat.total += amount; cat.qty += yen(it.qty);
      categoryMap.set(catLabel, cat);
      const name = it.name || (prod && prod.name) || '（名称なし）';
      const pr = productMap.get(name) || { label: name, total: 0, qty: 0 };
      pr.total += amount; pr.qty += yen(it.qty);
      productMap.set(name, pr);
    }
  }
  const additionalChargesKpi = { count: 0, total: 0 };
  for (const { c, date } of paidCharges) {
    if (date < range.from || date > range.to) continue;
    const amount = yen(c.amount);
    additionalChargesKpi.count += 1;
    additionalChargesKpi.total += amount;
    kpi.total += amount;
    kpi.onlineTotal += amount;
    if (c.payMethod === 'stripe') kpi.stripeSiteGross += amount;
    if (c.payMethod === 'square') kpi.squareSiteGross += amount;
    const bucket = byKey.get(analyticsBucketKey(range, date));
    if (bucket) { bucket.total += amount; bucket.online += amount; if (c.payMethod === 'stripe') bucket.stripeGross += amount; if (c.payMethod === 'square') bucket.squareGross += amount; }
    const payLabel = c.payMethod === 'stripe' ? '追加請求（Stripe）' : c.payMethod === 'square' ? '追加請求（Square）' : '追加請求（店舗案内）';
    const pay = paymentMap.get(payLabel) || { label: payLabel, total: 0, count: 0 };
    pay.total += amount; pay.count += 1;
    paymentMap.set(payLabel, pay);
  }
  const receipts = { purchase: { count: 0, total: 0 }, supplies: { count: 0, total: 0 }, shipping: { count: 0, total: 0 } };
  for (const r of ensurePurchaseReceipts()) {
    const date = analyticsValidDate(r.date) ? r.date : null;
    if (date ? (date < range.from || date > range.to) : range.period !== 'all') continue;
    const cat = receiptCategoryOf(r);
    receipts[cat].count += 1;
    receipts[cat].total += yen(r.amount);
  }
  /* 純売上：サイト総売上のうちStripe決済分を、Stripe側の純額（実額）または
     概算（手数料率）で置き換える。現金等の店頭分・店舗案内分はそのまま。
     返金済み注文はサイト総売上に入っていないため、実額ではStripe純額側で
     返金が引かれ、概算では返金分を二重に引かない */
  const feeRate = stripeFeeRatePercent();
  let netInfo = null;
  try {
    const api = kpi.stripeSiteGross > 0 ? await fetchStripeNetByDay(range.from, range.to) : null;
    if (api) {
      // Stripe分は実額、Square分は概算手数料率で引く（§186）
      const nonCardGross = kpi.total - kpi.stripeSiteGross - kpi.squareSiteGross;
      const squareFees = Math.round(kpi.squareSiteGross * feeRate / 100);
      for (const b of series) {
        // 日別／月別バケットへStripe側の手数料・返金・純額を寄せる
        let fee = 0, refund = 0, stripeNet = 0;
        for (const [date, day] of api.byDay) {
          if (analyticsBucketKey(range, date) !== b.key) continue;
          refund += day.refunds;
          stripeNet += day.net;
          fee += (day.gross - day.refunds - day.disputes) - day.net;
        }
        const bSquareFee = Math.round((b.squareGross || 0) * feeRate / 100);
        b.fee = fee + bSquareFee; b.refund = refund;
        b.net = (b.total - b.stripeGross - (b.squareGross || 0)) + stripeNet + (b.squareGross || 0) - bSquareFee;
      }
      netInfo = {
        source: kpi.squareSiteGross > 0 ? 'mixed' : 'stripe', feeRatePercent: feeRate, error: '',
        fees: api.fees + squareFees, refunds: api.totals.refunds, disputes: api.totals.disputes,
        stripeGross: api.totals.gross, stripeNet: api.totals.net, stripeCount: api.totals.count,
        squareGross: kpi.squareSiteGross, squareFees,
        total: nonCardGross + api.totals.net + kpi.squareSiteGross - squareFees,
      };
    }
  } catch (e) {
    netInfo = { source: 'estimate', feeRatePercent: feeRate, error: 'Stripeの実手数料を取得できませんでした（' + String(e && e.message || e) + '）。概算で表示しています' };
  }
  if (!netInfo) {
    netInfo = { source: 'estimate', feeRatePercent: feeRate, error: (kpi.stripeSiteGross > 0 && !stripeKeySource().key) ? 'Stripeキーが未設定のため概算で表示しています' : '' };
  }
  if (netInfo.source === 'estimate') {
    // サイト内で分かる返金済み注文（総売上には入っていない）の額を返金欄に出す。
    // 手数料の概算は返金分にも掛かっていたものとして、Stripe決済分＋返金分に率を掛ける
    const refundedByBucket = new Map();
    let refundedTotal = 0;
    for (const o of db.orders) {
      if (!((o.stripeRefundId && o.payMethod === 'stripe') || (o.squareRefundId && o.payMethod === 'square'))) continue;
      const date = analyticsJstDate(o.paidAt || o.createdAt);
      if (!date || date < range.from || date > range.to) continue;
      refundedTotal += yen(o.total);
      const bk = analyticsBucketKey(range, date);
      refundedByBucket.set(bk, (refundedByBucket.get(bk) || 0) + yen(o.total));
    }
    let fees = 0;
    for (const b of series) {
      const refunded = refundedByBucket.get(b.key) || 0;
      b.fee = Math.round((b.stripeGross + (b.squareGross || 0) + refunded) * feeRate / 100);
      b.refund = refunded;
      b.net = b.total - b.fee;
      fees += b.fee;
    }
    netInfo = {
      ...netInfo, fees, refunds: refundedTotal, disputes: 0,
      stripeGross: kpi.stripeSiteGross + kpi.squareSiteGross + refundedTotal,
      stripeNet: kpi.stripeSiteGross + kpi.squareSiteGross - fees, stripeCount: 0,
      squareGross: kpi.squareSiteGross,
      total: kpi.total - fees,
    };
  }
  const byTotalDesc = (a, b) => b.total - a.total;
  return {
    ok: true,
    period: range.period, from: range.from, to: range.to, granularity: range.granularity,
    kpi: {
      ...kpi,
      additionalCharges: additionalChargesKpi,
      average: kpi.count ? Math.round(kpi.total / kpi.count) : 0,
      receipts,
      net: netInfo,
      diff: netInfo.total - receipts.purchase.total - receipts.supplies.total - receipts.shipping.total,
      diffGross: kpi.total - receipts.purchase.total - receipts.supplies.total - receipts.shipping.total,
    },
    series,
    byPayment: [...paymentMap.values()].sort(byTotalDesc),
    byCategory: [...categoryMap.values()].sort(byTotalDesc),
    topProducts: [...productMap.values()].sort(byTotalDesc).slice(0, 10),
  };
}

/* ---- §195 棚卸し・在庫金額（オーナーのみ） ----
   現在在庫額＝在庫数×仕入単価（costPrice。買取連携在庫は買取額が入っている）。
   単価未設定（0）は販売価格で代用せず0円として明記し、その場で単価を入れられる。
   オリパ・福袋は中身の商品側で数えるため除外する（口数×単価で二重に数えない）。
   年ごとの期首・期末・仕入合計を記録し、売上原価＝期首＋仕入−期末の目安と
   申告書に貼れるコピー用テキストを出す。公開API・お客様画面には出さない */
function ensureInventoryRecords(){ if(!Array.isArray(db.inventoryRecords)) db.inventoryRecords=[]; return db.inventoryRecords; }
function inventoryItems(){
  return (db.products||[]).filter(p=>{ const t=packInfoOf(p).productType; return t!=='oripa'&&t!=='fukubukuro'&&!p.amountOnly; }) /* §202 金額バーコードは棚卸しに入れない */
    .map(p=>{ const stock=productStockTotal(p); const cost=yen(p.costPrice);
      return {id:p.id,name:p.name||'',stock,costPrice:cost,amount:stock*cost,
        storageLocation:p.storageLocation||'', storageCase:p.storageCase||'',
        storageShelfId:p.storageShelfId||'', storageCaseId:p.storageCaseId||'', /* §197・§198 保管場所（棚・ケース） */
        storeOnly:!!p.storeOnly,linkDraft:!!p.linkDraft,linkSource:p.linkSource||'',
        barcode:p.barcode||'',variantCount:variantsOf(p).length}; }) /* §208 追加商品のバーコード表示・状態数 */
    .filter(i=>i.stock>0).sort((a,b)=>b.amount-a.amount||b.stock-a.stock);
}
function inventoryRecordView(r){
  const opening=r.opening==null?null:yen(r.opening), closing=r.closing==null?null:yen(r.closing);
  const purchase=r.purchaseTotal==null?null:yen(r.purchaseTotal);
  const autoClosing=r.autoClosing==null?null:yen(r.autoClosing);
  return {year:r.year,opening,closing,purchaseTotal:purchase,
    costOfSales:(opening!=null&&closing!=null&&purchase!=null)?opening+purchase-closing:null,
    closingAt:r.closingAt||null,updatedAt:r.updatedAt||null,
    closingConfirmed:closing!=null,closingConfirmedAt:r.closingConfirmedAt||null,
    autoClosing,autoClosingAt:r.autoClosingAt||null,
    autoPending:closing==null&&autoClosing!=null,
    autoSnapshot:Array.isArray(r.autoSnapshot)?r.autoSnapshot:[],
    checkState:inventoryCheckStateView(r), /* §197 棚卸しチェック（ある／無い／別の場所にある） */
    checkBreakdown:r.checkBreakdown||null, /* §197改良 確定時の内訳 */
    snapshot:Array.isArray(r.snapshot)?r.snapshot:[]};
}
/* §195改良：棚卸し時期（12/1〜翌1/15）と年末の自動記録。
   12/31中は在庫金額を自動記録し続け（その日の売買を反映）、1/1〜1/15は
   自動記録がまだ無い年だけ補う。自動記録は「未確認」の仮表示で、確定は
   目視確認後に「確認して確定」を押したときだけ。確定済みの年は上書きしない */
function inventoryNow(){
  const t=process.env.INVENTORY_TEST_NOW; /* ローカルテスト用（本番では未設定） */
  const d=t?new Date(t):new Date();
  return Number.isFinite(d.getTime())?d:new Date();
}
function inventoryJstParts(now){
  const str=new Intl.DateTimeFormat('en-CA',{timeZone:'Asia/Tokyo',year:'numeric',month:'2-digit',day:'2-digit'}).format(now||inventoryNow());
  const [y,m,d]=str.split('-').map(Number);
  return {year:y,month:m,day:d,date:str};
}
function inventorySeason(now){
  const p=inventoryJstParts(now);
  if(p.month===12) return {inSeason:true,targetYear:p.year,today:p.date};
  if(p.month===1&&p.day<=15) return {inSeason:true,targetYear:p.year-1,today:p.date};
  return {inSeason:false,targetYear:p.year,today:p.date};
}
function maybeAutoInventoryClosing(now){
  const p=inventoryJstParts(now);
  let year=null,refresh=false;
  if(p.month===12&&p.day===31){ year=p.year; refresh=true; }
  else if(p.month===1&&p.day<=15){ year=p.year-1; }
  else return null;
  const recs=ensureInventoryRecords();
  let rec=recs.find(r=>r.year===year);
  if(rec&&rec.closing!=null) return null; /* 確定済みは自動で上書きしない */
  if(rec&&rec.autoClosing!=null&&!refresh) return null; /* 1月は初回だけ補う */
  const items=inventoryItems();
  if(!rec){ rec={year,opening:null,closing:null,purchaseTotal:null,snapshot:[]}; recs.push(rec); }
  rec.autoClosing=items.reduce((a,i)=>a+i.amount,0);
  rec.autoSnapshot=items;
  rec.autoClosingAt=(now||inventoryNow()).toISOString();
  rec.updatedAt=rec.autoClosingAt;
  saveDB();
  return rec;
}
function inventoryBannerInfo(){
  maybeAutoInventoryClosing();
  const season=inventorySeason();
  const items=inventoryItems();
  const rec=ensureInventoryRecords().find(r=>r.year===season.targetYear);
  return {...season,total:items.reduce((a,i)=>a+i.amount,0),
    totalStock:items.reduce((a,i)=>a+i.stock,0),
    unsetCount:items.filter(i=>i.costPrice<=0).length,
    record:rec?inventoryRecordView(rec):null};
}
function inventoryReceiptPurchaseByYear(){
  const by={};
  for(const r of ensurePurchaseReceipts()){
    if(receiptCategoryOf(r)!=='purchase') continue;
    const y=String(r.date||'').slice(0,4); if(!/^\d{4}$/.test(y)) continue;
    by[y]=(by[y]||0)+yen(r.amount);
  }
  return by;
}
function inventoryCopyText(year){
  const rec=ensureInventoryRecords().find(r=>r.year===year);
  const items=inventoryItems();
  const total=items.reduce((a,i)=>a+i.amount,0);
  const unset=items.filter(i=>i.costPrice<=0);
  const lines=[year+'年 棚卸し・在庫金額'];
  if(rec&&rec.opening!=null) lines.push('期首在庫額：'+yen(rec.opening).toLocaleString('ja-JP')+'円');
  if(rec&&rec.purchaseTotal!=null) lines.push('仕入合計：'+yen(rec.purchaseTotal).toLocaleString('ja-JP')+'円');
  if(rec&&rec.closing!=null) lines.push('期末在庫額：'+yen(rec.closing).toLocaleString('ja-JP')+'円');
  else if(rec&&rec.autoClosing!=null) lines.push('期末在庫額（自動記録・未確認）：'+yen(rec.autoClosing).toLocaleString('ja-JP')+'円');
  if(rec&&rec.opening!=null&&rec.closing!=null&&rec.purchaseTotal!=null)
    lines.push('売上原価（期首＋仕入−期末）：'+(yen(rec.opening)+yen(rec.purchaseTotal)-yen(rec.closing)).toLocaleString('ja-JP')+'円');
  lines.push('現在在庫額：'+total.toLocaleString('ja-JP')+'円（在庫'+items.reduce((a,i)=>a+i.stock,0)+'点）');
  if(unset.length) lines.push('※仕入単価未設定 '+unset.length+'商品（0円で計算）：'+unset.map(i=>i.name).join('、'));
  if(rec&&rec.checkBreakdown){ /* §197改良 確定時の内訳（ある／無い／別の場所にある） */
    const bd=rec.checkBreakdown;
    lines.push('棚卸しチェック内訳：ある '+bd.presentCount+'件（'+yen(bd.presentAmount).toLocaleString('ja-JP')+'円）'
      +'／無い '+bd.missingCount+'件（'+yen(bd.missingAmount).toLocaleString('ja-JP')+'円。記録のみ '
      +bd.missingKeepCount+'件・在庫を0に直した '+bd.missingZeroCount+'件）'
      +'／別の場所にある '+bd.elsewhereCount+'件（'+yen(bd.elsewhereAmount).toLocaleString('ja-JP')+'円）'
      +((bd.addedCount||0)>0?'／リストに無く追加 '+bd.addedCount+'件（'+yen(bd.addedAmount).toLocaleString('ja-JP')+'円）':'')
      +((bd.countAdjustedCount||0)>0?'／実数に修正 '+bd.countAdjustedCount+'件':'') );
  }
  lines.push('内訳（商品名／在庫数／仕入単価／金額）');
  const snap=(rec&&Array.isArray(rec.snapshot)&&rec.snapshot.length)?rec.snapshot
    :(rec&&rec.closing==null&&Array.isArray(rec.autoSnapshot)&&rec.autoSnapshot.length)?rec.autoSnapshot:items;
  for(const i of snap){
    let note='';
    if(i.checkStatus==='present') note='／ある';
    else if(i.checkStatus==='missing') note='／無い（'+(i.missingAction==='zero'
      ?'在庫を0に直した。直す前 '+(i.stockBefore!=null?i.stockBefore:i.stock)+'点・'+yen(i.amountBefore!=null?i.amountBefore:i.amount).toLocaleString('ja-JP')+'円'
      :'記録のみ・在庫はそのまま')+'）';
    else if(i.checkStatus==='elsewhere') note='／別の場所にある（'+storageLabelOf(i)+'）';
    if(i.addedDuringCheck) note+='／棚卸し中にリストに無く追加（'
      +(i.addedDuringCheck.mode==='existing'?'既存商品に'+i.addedDuringCheck.qty+'点追加':'新規・店頭専用で'+i.addedDuringCheck.qty+'点登録')+'）';
    if(i.countBefore!=null&&i.countedStock!=null&&i.countBefore!==i.countedStock)
      note+='／実数に修正（登録 '+i.countBefore+'点→実数 '+i.countedStock+'点）';
    lines.push(i.name+'／'+i.stock+'点／'+yen(i.costPrice).toLocaleString('ja-JP')+'円／'+yen(i.amount).toLocaleString('ja-JP')+'円'+note);
  }
  lines.push('内訳合計：'+snap.reduce((a,i)=>a+yen(i.amount),0).toLocaleString('ja-JP')+'円');
  return lines.join('\n');
}
route('GET', '/api/admin/inventory', async (req, res) => {
  if (!needOwner(req, res)) return;
  maybeAutoInventoryClosing();
  const items=inventoryItems();
  send(res,200,{ok:true,items,total:items.reduce((a,i)=>a+i.amount,0),
    totalStock:items.reduce((a,i)=>a+i.stock,0),
    unsetCount:items.filter(i=>i.costPrice<=0).length,
    banner:inventoryBannerInfo(),
    shelves:inventoryShelves(items), /* §197 棚ごとの小計 */
    shelfRegistry:shelfRegistryView(), /* §198 棚・ケース登録 */
    records:ensureInventoryRecords().map(inventoryRecordView).sort((a,b)=>b.year-a.year),
    receiptPurchaseByYear:inventoryReceiptPurchaseByYear()});
});
route('GET', '/api/admin/inventory/banner', async (req, res) => {
  if (!needOwner(req, res)) return;
  send(res,200,{ok:true,banner:inventoryBannerInfo()});
});
route('POST', '/api/admin/inventory/confirm-auto', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b=await readBody(req);
  const year=parseInt(b.year,10);
  if(!(year>=2000&&year<=2100)) return send(res,400,{ok:false,error:'年を指定してください'});
  const recs=ensureInventoryRecords();
  const rec=recs.find(r=>r.year===year);
  if(!rec||rec.autoClosing==null) return send(res,400,{ok:false,error:'自動記録がありません'});
  if(rec.closing!=null) return send(res,400,{ok:false,error:year+'年の期末在庫は確定済みです'});
  rec.closing=yen(rec.autoClosing);
  rec.snapshot=Array.isArray(rec.autoSnapshot)?rec.autoSnapshot:[];
  rec.closingAt=rec.autoClosingAt||new Date().toISOString();
  rec.closingConfirmedAt=new Date().toISOString();
  rec.updatedAt=rec.closingConfirmedAt;
  let next=recs.find(r=>r.year===year+1);
  if(!next){ next={year:year+1,opening:null,closing:null,purchaseTotal:null,snapshot:[]}; recs.push(next); }
  next.opening=rec.closing; next.updatedAt=rec.updatedAt;
  saveDB();
  send(res,200,{ok:true,record:inventoryRecordView(rec),next:inventoryRecordView(next),total:rec.closing});
});
route('GET', '/api/admin/inventory/copy', async (req, res) => {
  if (!needOwner(req, res)) return;
  const year=parseInt(new URL(req.url,'http://localhost').searchParams.get('year'),10);
  if(!(year>=2000&&year<=2100)) return send(res,400,{ok:false,error:'年を指定してください'});
  send(res,200,{ok:true,year,text:inventoryCopyText(year)});
});
route('POST', '/api/admin/inventory/cost', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b=await readBody(req);
  const p=(db.products||[]).find(x=>x.id===b.productId);
  if(!p) return send(res,404,{ok:false,error:'商品が見つかりません'});
  const cost=Number(b.costPrice);
  if(!Number.isInteger(cost)||cost<0||cost>100000000) return send(res,400,{ok:false,error:'仕入単価は0以上の整数（円）で入れてください'});
  p.costPrice=cost; saveDB();
  const items=inventoryItems();
  send(res,200,{ok:true,total:items.reduce((a,i)=>a+i.amount,0),unsetCount:items.filter(i=>i.costPrice<=0).length});
});
route('POST', '/api/admin/inventory/record', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b=await readBody(req);
  const year=parseInt(b.year,10);
  if(!(year>=2000&&year<=2100)) return send(res,400,{ok:false,error:'年を指定してください'});
  const recs=ensureInventoryRecords();
  let rec=recs.find(r=>r.year===year);
  if(!rec){ rec={year,opening:null,closing:null,purchaseTotal:null,snapshot:[]}; recs.push(rec); }
  for(const k of ['opening','closing','purchaseTotal']){
    if(b[k]===undefined) continue;
    if(b[k]===null||b[k]===''){ rec[k]=null; continue; }
    const v=Number(b[k]);
    if(!Number.isInteger(v)||v<0||v>1000000000) return send(res,400,{ok:false,error:'金額は0以上の整数（円）で入れてください'});
    rec[k]=v;
  }
  if(b.closing!==undefined) rec.closingConfirmedAt=(rec.closing!=null)?new Date().toISOString():null;
  rec.updatedAt=new Date().toISOString(); saveDB();
  send(res,200,{ok:true,record:inventoryRecordView(rec)});
});
route('POST', '/api/admin/inventory/record-closing', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b=await readBody(req);
  const year=parseInt(b.year,10);
  if(!(year>=2000&&year<=2100)) return send(res,400,{ok:false,error:'年を指定してください'});
  const items=inventoryItems();
  const total=items.reduce((a,i)=>a+i.amount,0);
  const recs=ensureInventoryRecords();
  let rec=recs.find(r=>r.year===year);
  if(!rec){ rec={year,opening:null,closing:null,purchaseTotal:null,snapshot:[]}; recs.push(rec); }
  rec.closing=total; rec.snapshot=items; rec.closingAt=new Date().toISOString(); rec.closingConfirmedAt=rec.closingAt; rec.updatedAt=rec.closingAt;
  let next=recs.find(r=>r.year===year+1);
  if(!next){ next={year:year+1,opening:null,closing:null,purchaseTotal:null,snapshot:[]}; recs.push(next); }
  next.opening=total; next.updatedAt=rec.closingAt;
  saveDB();
  send(res,200,{ok:true,record:inventoryRecordView(rec),next:inventoryRecordView(next),total,
    unsetCount:items.filter(i=>i.costPrice<=0).length});
});

/* ---- §196 取引先への販売記録（横流し記録・オーナーのみ） ----
   買取した物を別店舗へ売ったときの相手の店名・許可番号・品目・数量・金額を残す。
   これは販売側の記録で、§195棚卸しの仕入合計の参考表示には混ぜない。
   在庫数は変えない（記録のみ）。公開API・お客様画面には出さない */
function ensureTradeSales(){ if(!Array.isArray(db.tradeSales)) db.tradeSales=[]; return db.tradeSales; }
/* §196改良 取引先の店の登録（店名・許可番号・備考）。
   記録入力で選ぶと店名と許可番号が自動で入る。店を消しても過去記録は残る */
function ensureTradeShops(){ if(!Array.isArray(db.tradeShops)) db.tradeShops=[]; return db.tradeShops; }
function tradeShopView(sh){
  return {id:sh.id,name:sh.name||'',licenseNumber:sh.licenseNumber||'',memo:sh.memo||'',
    createdAt:sh.createdAt||null,updatedAt:sh.updatedAt||null};
}
function tradeShopsView(){
  return ensureTradeShops().map(tradeShopView)
    .sort((a,b)=>String(a.name).localeCompare(String(b.name),'ja'));
}
/* §246 検索・候補の照合用（画面側 searchNorm と同じ）：ひらがな・カタカナ・濁点・半濁点・
   全角半角・小さいかな・長音の違いと、句読点（。、・）や記号・空白の有無を無視する。
   「ひ」と打っても「ヒ」で始まる品目・商品が候補に出る */
function kanaNormalize(v){
  return String(v==null?'':v).normalize('NFKC').toLowerCase()
    .replace(/[ぁ-ん]/g,c=>String.fromCharCode(c.charCodeAt(0)+0x60))
    .normalize('NFD').replace(/[\u3099\u309a]/g,'').normalize('NFC')
    .replace(/ー/g,'ウ')
    .replace(/[ァィゥェォッャュョヮヵヶ]/g,c=>'アイウエオツヤユヨワカケ'['ァィゥェォッャュョヮヵヶ'.indexOf(c)])
    .replace(/[^\p{L}\p{N}]/gu,'');
}
function tradeItemSuggestions(q){
  const nq=kanaNormalize(q);
  if(!nq) return [];
  const found=new Map(); /* 正規化した名前 -> {name,productId,count,lastAt,starts} */
  const add=(name,productId,at)=>{
    name=String(name||'').trim().slice(0,200);
    if(!name) return;
    const key=kanaNormalize(name);
    if(!key.includes(nq)) return;
    const cur=found.get(key);
    if(cur){ cur.count++; if(productId&&!cur.productId)cur.productId=productId;
      if(String(at||'')>String(cur.lastAt||''))cur.lastAt=at||''; }
    else found.set(key,{name,productId:productId||'',count:1,lastAt:at||'',
      starts:key.startsWith(nq)?1:0});
  };
  for(const r of ensureTradeSales())
    for(const x of tradeSaleItems(r)) add(x.name,x.productId,r.date||r.createdAt);
  for(const p of (db.products||[])) add(p.name,p.id,'');
  return [...found.values()]
    .sort((a,b)=>b.starts-a.starts||b.count-a.count
      ||String(b.lastAt).localeCompare(String(a.lastAt))
      ||a.name.localeCompare(b.name,'ja'))
    .slice(0,20).map(x=>({name:x.name,productId:x.productId}));
}
/* 品目明細：商品選択（productIdで紐付け）＋自由記述の両方、複数商品可。
   旧形式（item/productId/quantity単一）も明細1件として読める */
function tradeSaleItems(r){
  const list=Array.isArray(r&&r.items)?r.items.filter(x=>x&&typeof x==='object'):[];
  const items=list.map(x=>({productId:String(x.productId||''),
    name:String(x.name||x.item||'').slice(0,200),
    quantity:Math.max(0,parseInt(x.quantity,10)||0)})).filter(x=>x.name&&x.quantity>0);
  if(items.length) return items;
  if(r&&r.item) return [{productId:String(r.productId||''),name:String(r.item).slice(0,200),
    quantity:Math.max(0,parseInt(r.quantity,10)||0)||1}];
  return [];
}
function tradeSaleItemLabel(r){
  return tradeSaleItems(r).map(x=>x.name+(x.quantity>1?'×'+x.quantity:'')).join('、');
}
/* 領収書・買取書などの写真。仕入レシートと同じ非公開フォルダに置き、
   管理認証付きAPI経由でのみ配信する（公開URLにはしない） */
function tradeSaleImageFiles(r){ return receiptImageFiles(r); }
function tradeSaleView(r){
  const items=tradeSaleItems(r);
  const files=tradeSaleImageFiles(r);
  return {id:r.id,date:r.date||'',shopId:r.shopId||'',shopName:r.shopName||'',licenseNumber:r.licenseNumber||'',
    item:tradeSaleItemLabel(r),items,
    productId:(items[0]&&items[0].productId)||r.productId||'',
    quantity:items.reduce((a,x)=>a+x.quantity,0)||Math.max(0,parseInt(r.quantity,10)||0),
    amount:yen(r.amount),memo:r.memo||'',
    imageCount:files.length,
    images:files.map((f,i)=>({index:i,url:'/api/admin/trade-sales/'+r.id+'/images/'+i})),
    createdAt:r.createdAt||null,updatedAt:r.updatedAt||null};
}
function tradeSaleTotals(list){
  const byMonth={},byYear={},byShop={};
  for(const r of list){
    const y=String(r.date||'').slice(0,4),m=String(r.date||'').slice(0,7);
    if(/^\d{4}$/.test(y)) byYear[y]=(byYear[y]||0)+yen(r.amount);
    if(/^\d{4}-\d{2}$/.test(m)) byMonth[m]=(byMonth[m]||0)+yen(r.amount);
    const shop=String(r.shopName||'').trim();
    if(shop){ if(!byShop[shop])byShop[shop]={amount:0,count:0};
      byShop[shop].amount+=yen(r.amount); byShop[shop].count++; }
  }
  return {byMonth,byYear,byShop,total:list.reduce((a,r)=>a+yen(r.amount),0)};
}
/* コピーは必ず早い順（日付昇順・同日は記録順）。月・年・相手店で絞れる。
   全項目（品目明細・備考・写真の有無と写真の場所）を含める */
function tradeSaleCopyText(year,month,shop){
  let list=ensureTradeSales().slice().sort((a,b)=>
    String(a.date).localeCompare(String(b.date))
    ||String(a.createdAt||'').localeCompare(String(b.createdAt||'')));
  let title='取引先販売記録（横流し）';
  if(month){ list=list.filter(r=>String(r.date).startsWith(month)); title=month+' '+title; }
  else if(year){ list=list.filter(r=>String(r.date).startsWith(String(year))); title=year+'年 '+title; }
  if(shop){ list=list.filter(r=>String(r.shopName||'').trim()===shop); title=shop+' '+title; }
  const lines=[title+'（早い順）','日付／相手の店名／許可番号／品目／数量／金額／備考／写真'];
  const months=[...new Set(list.map(r=>String(r.date||'').slice(0,7)))].sort();
  for(const m of months){
    const rows=list.filter(r=>String(r.date||'').startsWith(m));
    lines.push('','■ '+m);
    for(const r of rows){
      const v=tradeSaleView(r);
      lines.push([r.date,r.shopName,r.licenseNumber||'未記録',
        v.items.map(x=>x.name+'×'+x.quantity+'点').join('、'),
        '合計'+v.quantity+'点',yen(r.amount).toLocaleString('ja-JP')+'円',
        r.memo||'—',
        v.imageCount?'あり（'+v.imageCount+'枚：'+v.images.map(x=>x.url).join(' ')+'）':'なし'].join('／'));
    }
    lines.push(m+' 小計：'+rows.reduce((a,r)=>a+yen(r.amount),0).toLocaleString('ja-JP')+'円（'+rows.length+'件）');
  }
  if(!list.length) lines.push('','（該当する記録はありません）');
  lines.push('','合計：'+list.reduce((a,r)=>a+yen(r.amount),0).toLocaleString('ja-JP')+'円（'+list.length+'件）');
  return lines.join('\n');
}

/* §200 売上コピー（全部入り・オーナーのみ）：お客様購入分（注文＋支払い済み追加請求）と
   取引先販売分を、月ごとに早い順で1つのテキストにまとめる（申告用）。
   お客様の氏名・住所・電話・メールは入れない。キャンセル・未払い・返金済みは
   合計に入れず、末尾に除外として分けて明記する。日付は支払い日（JST、無ければ注文日） */
function jstDateOf(iso){
  if(!iso) return '';
  const s=formatJstDateTime(iso);
  return s?s.slice(0,10).replace(/\//g,'-'):'';
}
function salesCopyText(year,month,shop){
  const yenF=v=>yen(v).toLocaleString('ja-JP')+'円';
  const entries=[]; /* {date,sortKey,kind:'customer'|'trade',amount,line} */
  const excluded=[];
  for(const o of (db.orders||[])){
    const date=jstDateOf(o.paidAt||o.createdAt);
    if(!date) continue;
    const items=(o.items||[]).map(it=>(it.name||'')+'×'+(yen(it.qty)||1)+'点'
      +(yen(it.unitPrice)?'（単価'+yenF(it.unitPrice)+'）':'')).join('、');
    const qty=(o.items||[]).reduce((a,it)=>a+(yen(it.qty)||1),0);
    const line=[date,o.number||'','お客様購入（'+(o.channel==='store'?'店頭':'オンライン')+'）',
      items,'合計'+qty+'点','小計'+yenF(o.subtotal),
      '送料'+yenF(o.shippingFee),'梱包料'+yenF(o.packingFee),
      'クーポン割引-'+yenF(o.couponDiscount),'ポイント利用-'+yenF(o.pointsUsed),
      '消費税'+yenF(o.taxAmount),'合計'+yenF(o.total),
      '支払い：'+orderPaymentLabel(o)].join('／');
    const refunded=!!(o.stripeRefundId||o.squareRefundId||o.voidedAt);
    if(o.paid&&o.status!=='キャンセル'&&!refunded){
      entries.push({date,sortKey:String(o.paidAt||o.createdAt||''),kind:'customer',amount:yen(o.total),line});
    }else{
      const why=o.status==='キャンセル'?'キャンセル':(refunded?'返金済み':'未払い');
      excluded.push({date,line:[date,o.number||'','お客様購入（'+why+'・合計に入れていません）',
        items,'合計'+yenF(o.total)].join('／')});
    }
  }
  for(const c of ensureAdditionalCharges()){
    if(c.status!=='paid') continue;
    const date=jstDateOf(c.paidAt||c.createdAt);
    if(!date) continue;
    entries.push({date,sortKey:String(c.paidAt||c.createdAt||''),kind:'customer',amount:yen(c.amount),
      line:[date,c.orderNumber||'','お客様購入（追加請求）',c.reason||'追加請求',
        '合計'+yenF(c.amount),
        '支払い：'+(c.payMethod==='manual'?'手動確認（振込等）':'クレジットカード払い')].join('／')});
  }
  for(const r of ensureTradeSales()){
    const v=tradeSaleView(r);
    entries.push({date:r.date||'',sortKey:String(r.date||'')+'T'+String(r.createdAt||''),kind:'trade',shop:String(r.shopName||'').trim(),
      amount:yen(r.amount),
      line:[r.date,'取引先販売',r.shopName,'許可番号'+(r.licenseNumber||'未記録'),
        v.items.map(x=>x.name+'×'+x.quantity+'点').join('、'),
        '合計'+v.quantity+'点','金額'+yenF(r.amount),'備考：'+(r.memo||'—'),
        '写真：'+(v.imageCount?'あり（'+v.imageCount+'枚：'+v.images.map(x=>x.url).join(' ')+'）':'なし')].join('／')});
  }
  let list=entries.filter(e=>e.date);
  let title='売上記録（お客様購入＋取引先販売）';
  if(month){ list=list.filter(e=>e.date.startsWith(month)); title=month+' '+title; }
  else if(year){ list=list.filter(e=>e.date.startsWith(String(year))); title=year+'年 '+title; }
  if(shop){ list=list.filter(e=>e.kind==='customer'||e.shop===shop); title=shop+'分を含む '+title; }
  list.sort((a,b)=>a.date.localeCompare(b.date)||a.sortKey.localeCompare(b.sortKey));
  const lines=[title+'（早い順）',
    '※お客様の氏名・住所・電話・メールは入れていません。キャンセル・未払い・返金済みは合計に入れていません（末尾に分けて記載）。'];
  const months=[...new Set(list.map(e=>e.date.slice(0,7)))].sort();
  let grandCustomer=0,grandTrade=0;
  for(const m of months){
    const rows=list.filter(e=>e.date.startsWith(m));
    lines.push('','■ '+m);
    for(const e of rows) lines.push(e.line);
    const cust=rows.filter(e=>e.kind==='customer').reduce((a,e)=>a+e.amount,0);
    const trade=rows.filter(e=>e.kind==='trade').reduce((a,e)=>a+e.amount,0);
    grandCustomer+=cust; grandTrade+=trade;
    lines.push(m+' 小計：お客様分 '+yenF(cust)+'／取引先分 '+yenF(trade)+'／合計 '+yenF(cust+trade));
  }
  if(!list.length) lines.push('','（該当する売上はありません）');
  lines.push('','全体合計：お客様分 '+yenF(grandCustomer)+'／取引先分 '+yenF(grandTrade)
    +'／合計 '+yenF(grandCustomer+grandTrade)+'（'+list.length+'件）');
  let ex=excluded.slice().sort((a,b)=>a.date.localeCompare(b.date));
  if(month) ex=ex.filter(e=>e.date.startsWith(month));
  else if(year) ex=ex.filter(e=>e.date.startsWith(String(year)));
  if(ex.length){
    lines.push('','■ 合計に入れていない分（キャンセル・未払い・返金済み）');
    for(const e of ex) lines.push(e.line);
  }
  return lines.join('\n');
}

/* §197 保管場所（棚）ごとの小計。未設定は「保管場所なし」にまとめる */
function storageLabelOf(i){
  const shelf=(i.storageLocation||'').trim(), cs=(i.storageCase||'').trim();
  return shelf&&cs?shelf+'／'+cs:(shelf||cs||'保管場所なし');
}
function inventoryShelves(items){
  const by={};
  for(const i of items){
    const loc=storageLabelOf(i);
    if(!by[loc]){const reg=ensureShelves().find(e=>e.kind==='shelf'&&e.name===(i.storageLocation||'').trim());
      by[loc]={location:loc,shelf:(i.storageLocation||'').trim(),storageCase:(i.storageCase||'').trim(),
        category:reg?(reg.category||''):'',note:reg?(reg.note||''):'',count:0,stock:0,amount:0};}
    by[loc].count++; by[loc].stock+=i.stock; by[loc].amount+=i.amount;
  }
  return Object.values(by).sort((a,b)=>
    (a.location==='保管場所なし')-(b.location==='保管場所なし')
    ||a.location.localeCompare(b.location,'ja'));
}
/* §197改良（2026-12-30 海斗「無い・別の場所にある、を選べるようにして」）：
   棚卸しチェックは各商品で「ある（present）／無い（missing）／別の場所にある
   （elsewhere）」を選ぶ。全部にどれか選べば確定できる。旧形式の checkedIds は
   「ある」として引き継ぐ（checkedIds は ある＋別の場所 の一覧として維持する）。
   「無い」は確定時の扱いを選べる：keep＝記録だけ残して在庫はそのまま（初期値。
   期末金額にも入る）／zero＝在庫を0に直す（期末金額から除く）。
   「別の場所にある」はその場で棚・ケースを直せる。確定時の内訳は
   checkBreakdown と snapshot の checkStatus に残る */
function invCheckResultView(v){
  if(!v||typeof v!=='object') return null;
  if(v.status!=='present'&&v.status!=='missing'&&v.status!=='elsewhere') return null;
  const out={status:v.status,updatedAt:v.updatedAt||null};
  if(v.status==='missing') out.missingAction=v.missingAction==='zero'?'zero':'keep';
  return out;
}
/* §208 棚卸し中の追加（リストにない物）と実数修正の記録。
   どちらも ある／無い の選択とは別に残す（選択を外しても在庫は変わっているため） */
function invCheckAddedView(v){
  if(!v||typeof v!=='object') return null;
  const qty=parseInt(v.qty,10);
  if(!Number.isInteger(qty)||qty<1) return null;
  return {mode:v.mode==='existing'?'existing':'new',qty,
    stockBefore:Math.max(0,parseInt(v.stockBefore,10)||0),
    costPrice:yen(v.costPrice),addedAt:v.addedAt||null,updatedAt:v.updatedAt||null};
}
function inventoryCheckAdded(rec){
  const out={}; const cs=rec&&rec.checkState;
  if(cs&&cs.added&&typeof cs.added==='object'&&!Array.isArray(cs.added)){
    for(const [id,v] of Object.entries(cs.added)){
      const r=invCheckAddedView(v); if(r) out[id]=r;
    }
  }
  return out;
}
function invCheckCountView(v){
  if(!v||typeof v!=='object') return null;
  const before=parseInt(v.before,10), counted=parseInt(v.counted,10);
  if(!Number.isInteger(before)||before<0||!Number.isInteger(counted)||counted<0) return null;
  return {before,counted,updatedAt:v.updatedAt||null};
}
function inventoryCheckCounts(rec){
  const out={}; const cs=rec&&rec.checkState;
  if(cs&&cs.counts&&typeof cs.counts==='object'&&!Array.isArray(cs.counts)){
    for(const [id,v] of Object.entries(cs.counts)){
      const r=invCheckCountView(v); if(r) out[id]=r;
    }
  }
  return out;
}
/* 商品の在庫合計を実数に合わせる。増やす分は先頭の状態へ、減らす分は
   在庫の多い状態から引く（状態別の内訳までは棚卸しでは決めない） */
function setProductStockTotal(p,total){
  ensureProductVariants(p);
  let delta=total-productStockTotal(p);
  if(delta>0){ p.variants[0].stock+=delta; }
  else if(delta<0){
    let rest=-delta;
    for(const v of [...p.variants].sort((a,b)=>b.stock-a.stock)){
      const cut=Math.min(v.stock,rest); v.stock-=cut; rest-=cut;
      if(!rest) break;
    }
  }
  syncProductAggregates(p);
  return productStockTotal(p);
}
function inventoryCheckResults(rec){
  const results={};
  const cs=rec&&rec.checkState;
  if(cs&&cs.results&&typeof cs.results==='object'&&!Array.isArray(cs.results)){
    for(const [id,v] of Object.entries(cs.results)){
      const r=invCheckResultView(v); if(r) results[id]=r;
    }
  }
  if(cs&&Array.isArray(cs.checkedIds)){
    for(const id of cs.checkedIds) if(!results[id]) results[id]={status:'present',updatedAt:null};
  }
  return results;
}
function inventoryCheckStateView(rec){
  const cs=rec&&rec.checkState;
  if(!cs||(!Array.isArray(cs.checkedIds)&&!(cs.results&&typeof cs.results==='object'))) return null;
  const results=inventoryCheckResults(rec);
  return {checkedIds:Object.keys(results).filter(id=>results[id].status!=='missing'),
    results,added:inventoryCheckAdded(rec),counts:inventoryCheckCounts(rec),
    startedAt:cs.startedAt||null,updatedAt:cs.updatedAt||null};
}
function ensureInventoryCheckState(rec){
  if(!rec.checkState||typeof rec.checkState!=='object')
    rec.checkState={checkedIds:[],results:{},startedAt:new Date().toISOString(),updatedAt:null};
  rec.checkState.results=inventoryCheckResults(rec);
  rec.checkState.added=inventoryCheckAdded(rec); /* §208 */
  rec.checkState.counts=inventoryCheckCounts(rec); /* §208 */
  rec.checkState.checkedIds=Object.keys(rec.checkState.results)
    .filter(id=>rec.checkState.results[id].status!=='missing');
  if(!rec.checkState.startedAt) rec.checkState.startedAt=new Date().toISOString();
  return rec.checkState;
}
function inventoryCheckSummary(year){
  const items=inventoryItems();
  const rec=ensureInventoryRecords().find(r=>r.year===year);
  const results=inventoryCheckResults(rec);
  const by={present:[],missing:[],elsewhere:[],undecided:[]};
  for(const i of items){
    const r=results[i.id];
    if(r&&by[r.status]) by[r.status].push(i); else by.undecided.push(i);
  }
  const sum=a=>a.reduce((x,i)=>x+i.amount,0);
  const missingKeep=by.missing.filter(i=>results[i.id].missingAction!=='zero');
  const missingZero=by.missing.filter(i=>results[i.id].missingAction==='zero');
  const decidedCount=by.present.length+by.missing.length+by.elsewhere.length;
  const addedMap=inventoryCheckAdded(rec), countsMap=inventoryCheckCounts(rec);
  const addedItems=items.filter(i=>addedMap[i.id]).map(i=>({id:i.id,name:i.name,
    ...addedMap[i.id],stock:i.stock,costPrice:i.costPrice,amount:i.amount,
    checkStatus:results[i.id]?results[i.id].status:null}));
  const countAdjustedItems=items.filter(i=>countsMap[i.id]&&countsMap[i.id].before!==countsMap[i.id].counted)
    .map(i=>({id:i.id,name:i.name,stockBefore:countsMap[i.id].before,
      countedStock:countsMap[i.id].counted,stock:i.stock,costPrice:i.costPrice,
      amountBefore:countsMap[i.id].before*i.costPrice,amount:i.amount,
      checkStatus:results[i.id]?results[i.id].status:null}));
  const closingAmount=sum(by.present)+sum(by.elsewhere)+sum(missingKeep);
  return {year,totalCount:items.length,
    decidedCount,undecidedCount:by.undecided.length,
    presentCount:by.present.length,missingCount:by.missing.length,elsewhereCount:by.elsewhere.length,
    presentAmount:sum(by.present),missingAmount:sum(by.missing),elsewhereAmount:sum(by.elsewhere),
    missingKeepCount:missingKeep.length,missingKeepAmount:sum(missingKeep),
    missingZeroCount:missingZero.length,missingZeroAmount:sum(missingZero),
    undecidedAmount:sum(by.undecided),
    addedCount:addedItems.length,addedQty:addedItems.reduce((a,i)=>a+i.qty,0),
    addedAmount:addedItems.reduce((a,i)=>a+i.amount,0),addedItems,
    countAdjustedCount:countAdjustedItems.length,countAdjustedItems,
    added:addedMap,counts:countsMap,
    totalAmount:sum(items),closingAmount,
    /* 旧画面・旧テスト向けの互換項目（checked＝ある＋別の場所） */
    checkedCount:by.present.length+by.elsewhere.length,
    checkedAmount:sum(by.present)+sum(by.elsewhere),
    allDecided:items.length>0&&by.undecided.length===0,
    allChecked:items.length>0&&by.undecided.length===0,
    checkedIds:[...by.present,...by.elsewhere].map(i=>i.id),
    results};
}
route('POST', '/api/admin/inventory/location', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b=await readBody(req);
  const p=(db.products||[]).find(x=>x.id===b.productId);
  if(!p) return send(res,404,{ok:false,error:'商品が見つかりません'});
  applyStorageSelection(p,b); saveDB();
  const items=inventoryItems();
  send(res,200,{ok:true,productId:p.id,storageLocation:p.storageLocation,storageCase:p.storageCase,
    storageShelfId:p.storageShelfId,storageCaseId:p.storageCaseId,shelves:inventoryShelves(items)});
});
route('POST', '/api/admin/inventory/check', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b=await readBody(req);
  const year=parseInt(b.year,10);
  if(!(year>=2000&&year<=2100)) return send(res,400,{ok:false,error:'年を指定してください'});
  const recs=ensureInventoryRecords();
  let rec=recs.find(r=>r.year===year);
  if(!rec){ rec={year,opening:null,closing:null,purchaseTotal:null,snapshot:[]}; recs.push(rec); }
  const cs=ensureInventoryCheckState(rec);
  const now=new Date().toISOString();
  let productView=null;
  if(b.results&&typeof b.results==='object'&&!Array.isArray(b.results)){
    const valid=new Set(inventoryItems().map(i=>i.id));
    const next={};
    for(const [id,v] of Object.entries(b.results)){
      if(!valid.has(id)) continue;
      const r=invCheckResultView(v);
      if(!r) return send(res,400,{ok:false,error:'棚卸しの結果は「ある・無い・別の場所にある」のどれかで指定してください'});
      next[id]={...r,updatedAt:now};
    }
    cs.results=next;
  }else if(Array.isArray(b.checkedIds)){
    const valid=new Set(inventoryItems().map(i=>i.id));
    cs.results={};
    for(const id of b.checkedIds) if(valid.has(id)) cs.results[id]={status:'present',updatedAt:now};
  }else if(b.productId){
    const p=(db.products||[]).find(x=>x.id===b.productId);
    if(!p) return send(res,404,{ok:false,error:'商品が見つかりません'});
    let status=b.status;
    if(status===undefined&&b.checked!==undefined) status=b.checked?'present':'none';
    if(status===undefined&&b.missingAction!==undefined){
      const cur=cs.results[b.productId];
      if(!cur||cur.status!=='missing')
        return send(res,400,{ok:false,error:'先に「無い」を選んでください'});
      status='missing';
    }
    if(status!=='present'&&status!=='missing'&&status!=='elsewhere'&&status!=='none'&&status!=='')
      return send(res,400,{ok:false,error:'棚卸しの結果は「ある・無い・別の場所にある」のどれかで指定してください'});
    if(b.missingAction!==undefined&&b.missingAction!=='keep'&&b.missingAction!=='zero')
      return send(res,400,{ok:false,error:'「無い」の扱いは「記録だけ残す」か「在庫を0に直す」で指定してください'});
    /* §208 「ある」の実数：数えた個数を入れたら在庫数と金額にすぐ反映し、
       直す前の個数を記録に残す（何度直しても最初の個数を残す） */
    let countedStock=null;
    if(b.countedStock!==undefined){
      countedStock=Number(b.countedStock);
      if(!Number.isInteger(countedStock)||countedStock<1||countedStock>999999)
        return send(res,400,{ok:false,error:'実数は1〜999,999点の整数で入れてください（0点なら「無い」を選んでください）'});
      if(status===undefined) status='present';
      if(status!=='present')
        return send(res,400,{ok:false,error:'実数は「ある」を選んだ商品にだけ入れられます'});
      const t=packInfoOf(p).productType;
      if(p.amountOnly||t==='oripa'||t==='fukubukuro')
        return send(res,400,{ok:false,error:'この商品は棚卸しの実数修正の対象外です'});
    }
    if(status==='none'||status===''){
      delete cs.results[b.productId];
    }else{
      const prev=cs.results[b.productId];
      const entry={status,updatedAt:now};
      if(status==='missing')
        entry.missingAction=b.missingAction||(prev&&prev.status==='missing'?prev.missingAction:'keep');
      cs.results[b.productId]=entry;
      if(countedStock!=null){
        const beforeStock=productStockTotal(p);
        const prevCount=cs.counts[b.productId];
        cs.counts[b.productId]={before:prevCount?prevCount.before:beforeStock,
          counted:countedStock,updatedAt:now};
        setProductStockTotal(p,countedStock);
        if(countedStock<beforeStock) cancelUnfulfillableUnpaidOrders(null);
        productView={id:p.id,stock:productStockTotal(p),costPrice:yen(p.costPrice),
          amount:productStockTotal(p)*yen(p.costPrice),
          countBefore:cs.counts[b.productId].before,countedStock};
      }
      if(status==='elsewhere'
        &&(b.storageLocation!==undefined||b.storageCase!==undefined
          ||b.storageShelfId!==undefined||b.storageCaseId!==undefined)){
        applyStorageSelection(p,b);
        productView={id:p.id,storageLocation:p.storageLocation,storageCase:p.storageCase,
          storageShelfId:p.storageShelfId,storageCaseId:p.storageCaseId};
      }
    }
  }else if(b.start!==true){
    return send(res,400,{ok:false,error:'チェックする商品を指定してください'});
  }
  cs.checkedIds=Object.keys(cs.results).filter(id=>cs.results[id].status!=='missing');
  cs.updatedAt=now; rec.updatedAt=now; saveDB();
  send(res,200,{ok:true,check:inventoryCheckSummary(year),product:productView});
});
/* §208 棚卸し中にリストにない物を追加する。名前・個数・原価・保管場所を入れたら
   店頭専用（§179。公開リストに出さない）で登録し、バーコードを自動発行して
   棚卸しリストに「ある」として入れる。同じ名前が既にある場合は409で知らせ、
   既存に個数を足す（duplicateAction:'add'）か別に作る（'separate'）か選んでもらう。
   オーナーのみ */
route('POST', '/api/admin/inventory/check-add', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b=await readBody(req);
  const year=parseInt(b.year,10);
  if(!(year>=2000&&year<=2100)) return send(res,400,{ok:false,error:'年を指定してください'});
  const name=String(b.name||'').trim().slice(0,200);
  if(!name) return send(res,400,{ok:false,error:'名前を入れてください'});
  const qty=Number(b.stock!==undefined?b.stock:b.qty);
  if(!Number.isInteger(qty)||qty<1||qty>999999)
    return send(res,400,{ok:false,error:'個数は1〜999,999点の整数で入れてください'});
  let costPrice=0;
  if(b.costPrice!==undefined&&b.costPrice!==''&&b.costPrice!==null){
    costPrice=Number(b.costPrice);
    if(!Number.isInteger(costPrice)||costPrice<0||costPrice>100000000)
      return send(res,400,{ok:false,error:'原価は0以上の整数（円）で入れてください'});
  }
  if(b.duplicateAction!==undefined&&b.duplicateAction!=='add'&&b.duplicateAction!=='separate')
    return send(res,400,{ok:false,error:'同じ名前の扱いは「既存に足す」か「別に作る」で指定してください'});
  const duplicates=(db.products||[]).filter(x=>{
    const t=packInfoOf(x).productType;
    return String(x.name||'').trim()===name&&!x.amountOnly&&!x.prizeFor
      &&t!=='oripa'&&t!=='fukubukuro';});
  if(duplicates.length&&!b.duplicateAction){
    return send(res,409,{ok:false,duplicate:true,
      error:'同じ名前の商品「'+name+'」が既にあります。既存に個数を足すか、別の商品として作るか選んでください',
      duplicates:duplicates.map(x=>({id:x.id,name:x.name,stock:productStockTotal(x),
        costPrice:yen(x.costPrice),storeOnly:!!x.storeOnly,barcode:x.barcode||'',
        storageLocation:x.storageLocation||'',storageCase:x.storageCase||''}))});
  }
  const recs=ensureInventoryRecords();
  let rec=recs.find(r=>r.year===year);
  if(!rec){ rec={year,opening:null,closing:null,purchaseTotal:null,snapshot:[]}; recs.push(rec); }
  const cs=ensureInventoryCheckState(rec);
  const now=new Date().toISOString();
  let prod,mode,stockBefore,costApplied=false;
  if(duplicates.length&&b.duplicateAction==='add'){
    prod=duplicates.find(x=>x.id===b.duplicateId)||duplicates[0];
    mode='existing'; stockBefore=productStockTotal(prod);
    ensureProductVariants(prod);
    prod.variants[0].stock+=qty; syncProductAggregates(prod);
    /* 原価は既存分全体の評価が変わるため、未設定のときだけ入れた原価を使う */
    if(yen(prod.costPrice)<=0&&costPrice>0){ prod.costPrice=costPrice; costApplied=true; }
    if(b.storageLocation!==undefined||b.storageCase!==undefined
      ||b.storageShelfId!==undefined||b.storageCaseId!==undefined) applyStorageSelection(prod,b);
  }else{
    mode='new'; stockBefore=0; costApplied=costPrice>0;
    prod=productFromBody({name,variants:[{name:'',price:0,salePrice:null,stock:qty}],
      storeOnly:true,active:false},{
      id:uid(),name:'',category:'',rarity:'',productCode:'',series:'',price:0,salePrice:null,stock:0,
      condition:'',description:'',newBadge:false,noSmallDelivery:false,parcelSize:'small',taxMode:'',
      maxQtyPerOrder:0,maxQtyPerMember:0,minRank:'',smallDeliveryQtyThreshold:0,
      packingFeeMode:'',packingFee:0,allowedDeliveryMethodIds:null,pointsOnly:false,requiredPoints:0,
      productType:'',packTotal:0,packContents:[],lastOnePrize:null,active:false,storeOnly:true,
      image:'',createdAt:now});
    prod.costPrice=costPrice;
    if(b.storageLocation!==undefined||b.storageCase!==undefined
      ||b.storageShelfId!==undefined||b.storageCaseId!==undefined) applyStorageSelection(prod,b);
    ensureProductVariants(prod); /* バーコード自動発行 */
    db.products.push(prod);
  }
  const prevAdded=cs.added[prod.id];
  cs.added[prod.id]={mode:prevAdded?prevAdded.mode:mode,
    qty:(prevAdded?prevAdded.qty:0)+qty,
    stockBefore:prevAdded?prevAdded.stockBefore:stockBefore,
    costPrice:yen(prod.costPrice),
    addedAt:prevAdded?prevAdded.addedAt:now,updatedAt:now};
  cs.results[prod.id]={status:'present',updatedAt:now};
  cs.checkedIds=Object.keys(cs.results).filter(id=>cs.results[id].status!=='missing');
  cs.updatedAt=now; rec.updatedAt=now; saveDB();
  const item=inventoryItems().find(i=>i.id===prod.id)||null;
  send(res,200,{ok:true,mode,duplicateAction:b.duplicateAction||null,costApplied,
    product:adminProduct(prod,null,req.adminActor),item,
    added:cs.added[prod.id],check:inventoryCheckSummary(year)});
});
route('POST', '/api/admin/inventory/check-confirm', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b=await readBody(req);
  const year=parseInt(b.year,10);
  if(!(year>=2000&&year<=2100)) return send(res,400,{ok:false,error:'年を指定してください'});
  if(b.missingAction!==undefined&&b.missingAction!=='keep'&&b.missingAction!=='zero')
    return send(res,400,{ok:false,error:'「無い」の扱いは「記録だけ残す」か「在庫を0に直す」で指定してください'});
  const recs=ensureInventoryRecords();
  let rec=recs.find(r=>r.year===year);
  if(!rec){ rec={year,opening:null,closing:null,purchaseTotal:null,snapshot:[]}; recs.push(rec); }
  const cs=ensureInventoryCheckState(rec);
  /* 確定画面でまとめて扱いを指定した場合は「無い」全部に適用する */
  if(b.missingAction){
    for(const r of Object.values(cs.results))
      if(r.status==='missing') r.missingAction=b.missingAction;
  }
  const sum=inventoryCheckSummary(year);
  if(!sum.allDecided)
    return send(res,400,{ok:false,
      error:'まだ決まっていない商品があります（決まった分 '+sum.decidedCount+'／'+sum.totalCount
        +'件。全部に「ある・無い・別の場所にある」のどれか選んでください）',check:sum});
  const now=new Date().toISOString();
  const items=inventoryItems();
  const snapshot=[];
  const zeroedIds=[];
  for(const i of items){
    const r=sum.results[i.id];
    const entry={...i,checkStatus:r.status,stockBefore:i.stock,amountBefore:i.amount};
    if(sum.added&&sum.added[i.id]) entry.addedDuringCheck={...sum.added[i.id]}; /* §208 */
    if(sum.counts&&sum.counts[i.id]){
      entry.countBefore=sum.counts[i.id].before; /* §208 直す前の個数 */
      entry.countedStock=sum.counts[i.id].counted;
    }
    if(r.status==='missing'){
      entry.missingAction=r.missingAction==='zero'?'zero':'keep';
      if(entry.missingAction==='zero'){
        const p=(db.products||[]).find(x=>x.id===i.id);
        if(p){
          if(Array.isArray(p.variants)) for(const v of p.variants) v.stock=0;
          p.stock=0; syncProductAggregates(p); zeroedIds.push(p.id);
        }
        entry.stock=0; entry.amount=0;
      }
    }
    snapshot.push(entry);
  }
  const total=sum.closingAmount;
  rec.closing=total; rec.snapshot=snapshot; rec.closingAt=now;
  rec.closingConfirmedAt=now; rec.updatedAt=now;
  rec.checkBreakdown={
    presentCount:sum.presentCount,presentAmount:sum.presentAmount,
    missingCount:sum.missingCount,missingAmount:sum.missingAmount,
    missingKeepCount:sum.missingKeepCount,missingKeepAmount:sum.missingKeepAmount,
    missingZeroCount:sum.missingZeroCount,missingZeroAmount:sum.missingZeroAmount,
    elsewhereCount:sum.elsewhereCount,elsewhereAmount:sum.elsewhereAmount,
    totalCount:sum.totalCount,closingAmount:total,confirmedAt:now,
    missingItems:snapshot.filter(i=>i.checkStatus==='missing').map(i=>({
      id:i.id,name:i.name,stock:i.stockBefore,amount:i.amountBefore,missingAction:i.missingAction})),
    elsewhereItems:snapshot.filter(i=>i.checkStatus==='elsewhere').map(i=>({
      id:i.id,name:i.name,storageLocation:i.storageLocation,storageCase:i.storageCase})),
    /* §208 リストに無く追加した分と、実数に修正した分 */
    addedCount:sum.addedCount,addedQty:sum.addedQty,
    addedAmount:snapshot.filter(i=>i.addedDuringCheck).reduce((a,i)=>a+i.amount,0),
    addedItems:snapshot.filter(i=>i.addedDuringCheck).map(i=>({id:i.id,name:i.name,
      mode:i.addedDuringCheck.mode,qty:i.addedDuringCheck.qty,
      stockBefore:i.addedDuringCheck.stockBefore,stock:i.stock,
      costPrice:i.costPrice,amount:i.amount,checkStatus:i.checkStatus})),
    countAdjustedCount:sum.countAdjustedCount,
    countAdjustedItems:snapshot
      .filter(i=>i.countBefore!=null&&i.countedStock!=null&&i.countBefore!==i.countedStock)
      .map(i=>({id:i.id,name:i.name,stockBefore:i.countBefore,countedStock:i.countedStock,
        costPrice:i.costPrice,amountBefore:i.countBefore*i.costPrice,amount:i.amount,
        checkStatus:i.checkStatus})),
  };
  cs.checkedIds=Object.keys(cs.results).filter(id=>cs.results[id].status!=='missing');
  cs.updatedAt=now;
  let next=recs.find(r=>r.year===year+1);
  if(!next){ next={year:year+1,opening:null,closing:null,purchaseTotal:null,snapshot:[]}; recs.push(next); }
  next.opening=total; next.updatedAt=now;
  saveDB();
  send(res,200,{ok:true,record:inventoryRecordView(rec),next:inventoryRecordView(next),total,
    check:inventoryCheckSummary(year),breakdown:rec.checkBreakdown,zeroedIds});
});

/* ---- §198 棚・ケースのバーコード ----
   保管場所は2階層：棚（SHELF-000001…）＞ケース（CASE-000001…。親の棚は任意）。
   商品は棚名・ケース名（自由入力可）と登録IDを持つ。名前変更は商品側にも反映し、
   削除は商品が指している場合に警告（409）を返して、確認後だけ消す（商品側の
   名前は残る）。棚一覧の閲覧・追加・名前変更は在庫（商品）権限、削除はオーナーのみ。
   棚卸し確定は従来どおりオーナーのみ。公開API・お客様画面には出さない */
function ensureShelves(){ if(!Array.isArray(db.shelves)) db.shelves=[];
  for(const e of db.shelves){ if(e&&typeof e==='object'){
    if(typeof e.category!=='string') e.category=''; /* 専用区分（PSA／素体／パック等） */
    if(typeof e.note!=='string') e.note=''; } }
  return db.shelves; }
/* 連携（買取側）で決めた棚を商品へ反映する。shelfName が空なら保管場所を外す。
   同名の棚登録があれば結び付け（区分が送られてきたら更新）、無ければ
   専用区分つきで新規作成してバーコードも発行する。ケースは触らない。
   §277 買取側の棚バーコード（SHELF-…）が送られてきたら、両サイトで同じ番号にする
   （新規はその番号で作り、既存の同名棚は他で使われていなければその番号へ合わせる。
   別の棚で使われている番号は上書きしない） */
function applyLinkedShelf(prod,shelfNameRaw,shelfCategoryRaw,shelfBarcodeRaw){
  const name=String(shelfNameRaw==null?'':shelfNameRaw).trim().slice(0,60);
  const category=shelfCategoryRaw===undefined?undefined:String(shelfCategoryRaw||'').trim().slice(0,30);
  if(!name){ prod.storageLocation=''; prod.storageShelfId=''; return null; }
  const list=ensureShelves();
  let entry=list.find(e=>e.kind==='shelf'&&e.name===name)||null;
  const now=new Date().toISOString();
  const wanted=formatShelfBarcode(shelfBarcodeRaw);
  const wantedFree=wanted&&/^SHELF-\d{6,}$/.test(wanted)
    &&!list.some(e=>e!==entry&&normalizeScanCode(e.barcode)===normalizeScanCode(wanted));
  if(!entry){
    entry={id:uid(),kind:'shelf',name,barcode:wantedFree?wanted:nextShelfBarcode('shelf'),parentShelfId:'',
      category:category||'',note:'',createdAt:now,updatedAt:now};
    list.push(entry);
  }else{
    if(category!==undefined&&category!==''&&entry.category!==category) entry.category=category;
    if(wantedFree&&entry.barcode!==wanted) entry.barcode=wanted;
    entry.updatedAt=now;
  }
  if(wantedFree){
    const seq=parseInt(wanted.replace(/\D/g,''),10);
    if(Number.isInteger(seq)&&(!Number.isInteger(db.settings.shelfBarcodeSeq)||db.settings.shelfBarcodeSeq<seq))
      db.settings.shelfBarcodeSeq=seq;
  }
  prod.storageLocation=entry.name; prod.storageShelfId=entry.id;
  return entry;
}
function formatShelfBarcode(code){
  const c=normalizeScanCode(code);
  const m=c.match(/^(SHELF|CASE)(\d+)$/);
  return m?m[1]+'-'+m[2].padStart(6,'0'):String(code||'');
}
function nextShelfBarcode(kind){
  const key=kind==='case'?'caseBarcodeSeq':'shelfBarcodeSeq';
  if(!Number.isInteger(db.settings[key])||db.settings[key]<0) db.settings[key]=0;
  let num;
  do{
    db.settings[key]+=1;
    num=(kind==='case'?'CASE-':'SHELF-')+String(db.settings[key]).padStart(6,'0');
  }while(ensureShelves().some(x=>x.barcode===num));
  return num;
}
function shelfProductRefs(entry){
  return (db.products||[]).filter(p=>entry.kind==='case'
    ? (p.storageCaseId===entry.id||((p.storageCase||'').trim()===entry.name&&(!entry.parentShelfId||p.storageShelfId===entry.parentShelfId||(p.storageLocation||'').trim()===shelfNameOf(entry.parentShelfId))))
    : (p.storageShelfId===entry.id||(p.storageLocation||'').trim()===entry.name));
}
function shelfNameOf(id){
  const e=ensureShelves().find(x=>x.id===id);
  return e?e.name:'';
}
function shelfView(e){
  const refs=shelfProductRefs(e);
  return {id:e.id,kind:e.kind,name:e.name,barcode:e.barcode,parentShelfId:e.parentShelfId||'',
    category:e.category||'',note:e.note||'', /* 専用区分・メモ（管理のみ） */
    parentName:e.parentShelfId?shelfNameOf(e.parentShelfId):'',
    productCount:refs.length,stockTotal:refs.reduce((a,p)=>a+productStockTotal(p),0),
    caseCount:e.kind==='shelf'?ensureShelves().filter(x=>x.kind==='case'&&x.parentShelfId===e.id).length:0,
    createdAt:e.createdAt||null,updatedAt:e.updatedAt||null};
}
function shelfRegistryView(){
  const list=ensureShelves().slice().sort((a,b)=>
    (a.kind===b.kind?0:a.kind==='shelf'?-1:1)
    ||String(a.parentShelfId?shelfNameOf(a.parentShelfId):'').localeCompare(String(b.parentShelfId?shelfNameOf(b.parentShelfId):''),'ja')
    ||String(a.name).localeCompare(String(b.name),'ja'));
  /* まだ登録されていない保管場所（自由入力分）も発行できるよう一緒に出す */
  const registered=new Set(list.map(e=>e.kind+':'+e.name+'|'+(e.parentShelfId||'')));
  const unregistered=[];
  const seen=new Set();
  for(const p of (db.products||[])){
    const shelf=(p.storageLocation||'').trim(), cs=(p.storageCase||'').trim();
    if(shelf&&!list.some(e=>e.kind==='shelf'&&e.name===shelf)&&!seen.has('shelf:'+shelf)){
      seen.add('shelf:'+shelf);
      const refs=(db.products||[]).filter(x=>(x.storageLocation||'').trim()===shelf);
      unregistered.push({id:'',kind:'shelf',name:shelf,barcode:'',parentShelfId:'',parentName:'',category:'',note:'',
        productCount:refs.length,stockTotal:refs.reduce((a,x)=>a+productStockTotal(x),0),caseCount:0,unregistered:true});
    }
    if(cs&&!list.some(e=>e.kind==='case'&&e.name===cs&&(!shelf||shelfNameOf(e.parentShelfId)===shelf))&&!seen.has('case:'+shelf+'|'+cs)){
      seen.add('case:'+shelf+'|'+cs);
      const refs=(db.products||[]).filter(x=>(x.storageCase||'').trim()===cs&&(!shelf||(x.storageLocation||'').trim()===shelf));
      unregistered.push({id:'',kind:'case',name:cs,barcode:'',parentShelfId:'',parentName:shelf,category:'',note:'',
        productCount:refs.length,stockTotal:refs.reduce((a,x)=>a+productStockTotal(x),0),caseCount:0,unregistered:true});
    }
  }
  return [...list.map(shelfView),...unregistered];
}
function findShelfByBarcode(code){
  const c=normalizeScanCode(code);
  return ensureShelves().find(e=>normalizeScanCode(e.barcode)===c)||null;
}
/* 商品の保管場所を棚・ケースの選択（登録ID優先・自由入力も可）で保存する */
function applyStorageSelection(p,b){
  const list=ensureShelves();
  let shelfName=String(b.storageLocation==null?(p.storageLocation||''):b.storageLocation).trim().slice(0,60);
  let caseName=String(b.storageCase==null?(p.storageCase||''):b.storageCase).trim().slice(0,60);
  let shelf=list.find(e=>e.kind==='shelf'&&b.storageShelfId&&e.id===b.storageShelfId)
    ||list.find(e=>e.kind==='shelf'&&shelfName&&e.name===shelfName)||null;
  let cs=list.find(e=>e.kind==='case'&&b.storageCaseId&&e.id===b.storageCaseId)
    ||list.find(e=>e.kind==='case'&&caseName&&e.name===caseName
      &&(!shelf||!e.parentShelfId||e.parentShelfId===shelf.id))||null;
  if(cs&&cs.parentShelfId&&!shelfName){
    shelf=list.find(e=>e.id===cs.parentShelfId)||null;
  }
  if(shelf) shelfName=shelf.name;
  if(cs) caseName=cs.name;
  p.storageLocation=shelfName; p.storageCase=caseName;
  p.storageShelfId=shelf?shelf.id:''; p.storageCaseId=cs?cs.id:'';
  return p;
}
route('GET', '/api/admin/shelves', async (req, res) => {
  if (!needAdmin(req, res)) return;
  send(res,200,{ok:true,shelves:shelfRegistryView()});
});
route('POST', '/api/admin/shelves', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const b=await readBody(req);
  const kind=b.kind==='case'?'case':'shelf';
  const name=String(b.name||'').trim().slice(0,60);
  if(!name) return send(res,400,{ok:false,error:(kind==='case'?'ケース名':'棚名')+'を入れてください'});
  const list=ensureShelves();
  let parent=null;
  if(kind==='case'&&(b.parentShelfId||b.parentName)){
    parent=list.find(e=>e.kind==='shelf'&&(e.id===b.parentShelfId||e.name===String(b.parentName||'').trim()))||null;
    if(b.parentShelfId&&!parent) return send(res,404,{ok:false,error:'親の棚が見つかりません'});
  }
  let entry=b.id?list.find(e=>e.id===b.id):null;
  if(b.id&&!entry) return send(res,404,{ok:false,error:'棚・ケースが見つかりません'});
  const dup=list.find(e=>e!==entry&&e.kind===kind&&e.name===name
    &&(kind==='shelf'||(e.parentShelfId||'')===(parent?parent.id:(entry?entry.parentShelfId||'':''))));
  if(dup) return send(res,400,{ok:false,error:'同じ名前の'+(kind==='case'?'ケース':'棚')+'が既にあります（'+dup.barcode+'）'});
  const now=new Date().toISOString();
  /* 専用区分（30文字まで）・メモ（200文字まで）。未指定のときは既存値を壊さない */
  const category=b.category===undefined?undefined:String(b.category||'').trim().slice(0,30);
  const note=b.note===undefined?undefined:String(b.note||'').trim().slice(0,200);
  if(!entry){
    entry={id:uid(),kind,name,barcode:nextShelfBarcode(kind),
      parentShelfId:parent?parent.id:'',category:category||'',note:note||'',createdAt:now,updatedAt:now};
    list.push(entry);
    /* 自由入力で既に使われている商品に登録IDを結び付ける */
    for(const p of (db.products||[])){
      if(kind==='shelf'&&(p.storageLocation||'').trim()===name&&!p.storageShelfId) p.storageShelfId=entry.id;
      if(kind==='case'&&(p.storageCase||'').trim()===name&&!p.storageCaseId
        &&(!parent||p.storageShelfId===parent.id||(p.storageLocation||'').trim()===parent.name)){
        p.storageCaseId=entry.id;
        if(parent&&!(p.storageLocation||'').trim()){p.storageLocation=parent.name;p.storageShelfId=parent.id;}
      }
    }
  }else{
    const oldName=entry.name;
    entry.name=name; entry.updatedAt=now;
    if(category!==undefined) entry.category=category;
    if(note!==undefined) entry.note=note;
    if(kind==='case'&&(b.parentShelfId!==undefined||b.parentName!==undefined))
      entry.parentShelfId=parent?parent.id:'';
    /* 名前変更・親変更は商品側にも反映する */
    for(const p of (db.products||[])){
      if(kind==='shelf'&&(p.storageShelfId===entry.id||(p.storageLocation||'').trim()===oldName)){
        p.storageLocation=name; p.storageShelfId=entry.id;
      }
      if(kind==='case'&&(p.storageCaseId===entry.id)){
        p.storageCase=name;
        if(entry.parentShelfId){p.storageShelfId=entry.parentShelfId;p.storageLocation=shelfNameOf(entry.parentShelfId);}
      }
    }
  }
  saveDB();
  send(res,200,{ok:true,shelf:shelfView(entry),shelves:shelfRegistryView()});
});
route('POST', '/api/admin/shelves/delete', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b=await readBody(req);
  const list=ensureShelves();
  const idx=list.findIndex(e=>e.id===b.id);
  if(idx<0) return send(res,404,{ok:false,error:'棚・ケースが見つかりません'});
  const entry=list[idx];
  const refs=shelfProductRefs(entry);
  const childCases=entry.kind==='shelf'?list.filter(e=>e.kind==='case'&&e.parentShelfId===entry.id):[];
  if((refs.length||childCases.length)&&b.force!==true){
    return send(res,409,{ok:false,needsConfirm:true,productCount:refs.length,caseCount:childCases.length,
      error:'「'+entry.name+'」には商品'+refs.length+'件'+(childCases.length?'とケース'+childCases.length+'件':'')
        +'が入っています。削除するとバーコードは使えなくなります（商品の保管場所の名前は残ります）。削除しますか？'});
  }
  list.splice(idx,1);
  for(const p of (db.products||[])){
    if(entry.kind==='shelf'&&p.storageShelfId===entry.id) p.storageShelfId='';
    if(entry.kind==='case'&&p.storageCaseId===entry.id) p.storageCaseId='';
  }
  for(const c of childCases) c.parentShelfId='';
  saveDB();
  send(res,200,{ok:true,shelves:shelfRegistryView()});
});

/* §196改良 品目候補（過去記録＋商品名。1文字でも出る。ひらがな・カタカナ吸収） */
route('GET', '/api/admin/trade-sales/item-suggestions', async (req, res) => {
  if (!needOwner(req, res)) return;
  const q=new URL(req.url,'http://localhost').searchParams.get('q')||'';
  send(res,200,{ok:true,suggestions:tradeItemSuggestions(q)});
});
/* §196改良 取引先の店の登録・編集（オーナーのみ） */
route('POST', '/api/admin/trade-sales/shops', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b=await readBody(req);
  const name=String(b.name||b.shopName||'').trim().slice(0,100);
  if(!name) return send(res,400,{ok:false,error:'店名を入れてください'});
  const licenseNumber=String(b.licenseNumber||'').trim().slice(0,50);
  const memo=String(b.memo||'').trim().slice(0,500);
  const list=ensureTradeShops();
  let shop=b.id?list.find(x=>x.id===b.id):null;
  if(b.id&&!shop) return send(res,404,{ok:false,error:'登録した店が見つかりません'});
  if(list.some(x=>x!==shop&&String(x.name||'').trim()===name))
    return send(res,400,{ok:false,error:'同じ店名が既に登録されています'});
  const now=new Date().toISOString();
  if(!shop){ shop={id:uid(),createdAt:now}; list.push(shop); }
  Object.assign(shop,{name,licenseNumber,memo,updatedAt:now});
  saveDB();
  send(res,200,{ok:true,shop:tradeShopView(shop),shops:tradeShopsView()});
});
route('POST', '/api/admin/trade-sales/shops/delete', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b=await readBody(req);
  const list=ensureTradeShops();
  const idx=list.findIndex(x=>x.id===b.id);
  if(idx<0) return send(res,404,{ok:false,error:'登録した店が見つかりません'});
  list.splice(idx,1); /* 過去の記録はそのまま残す */
  saveDB();
  send(res,200,{ok:true,shops:tradeShopsView()});
});
route('GET', '/api/admin/trade-sales', async (req, res) => {
  if (!needOwner(req, res)) return;
  const list=ensureTradeSales().map(tradeSaleView)
    .sort((a,b)=>String(b.date).localeCompare(String(a.date))||String(b.createdAt||'').localeCompare(String(a.createdAt||'')));
  send(res,200,{ok:true,records:list,shops:tradeShopsView(),totals:tradeSaleTotals(list),
    products:(db.products||[]).map(p=>({id:p.id,name:p.name||'',stock:productStockTotal(p)}))
      .sort((a,b)=>String(a.name).localeCompare(String(b.name),'ja'))});
});
route('GET', '/api/admin/trade-sales/copy', async (req, res) => {
  if (!needOwner(req, res)) return;
  const q=new URL(req.url,'http://localhost').searchParams;
  const year=q.get('year')?parseInt(q.get('year'),10):null;
  const month=q.get('month')||'';
  if(year!=null&&!(year>=2000&&year<=2100)) return send(res,400,{ok:false,error:'年を指定してください'});
  if(month&&!/^\d{4}-\d{2}$/.test(month)) return send(res,400,{ok:false,error:'月はYYYY-MMで指定してください'});
  const shop=String(q.get('shop')||'').trim().slice(0,100);
  send(res,200,{ok:true,text:tradeSaleCopyText(year,month,shop)});
});
route('POST', '/api/admin/trade-sales', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b=await readBody(req);
  const date=String(b.date||'').trim();
  if(!/^\d{4}-\d{2}-\d{2}$/.test(date)||Number.isNaN(Date.parse(date+'T00:00:00Z')))
    return send(res,400,{ok:false,error:'日付を入れてください'});
  /* 登録済みの店を選んだ場合は店名・許可番号を登録から自動で入れる */
  const shopId=String(b.shopId||'').trim();
  const regShop=shopId?ensureTradeShops().find(x=>x.id===shopId):null;
  if(shopId&&!regShop) return send(res,404,{ok:false,error:'登録した店が見つかりません'});
  const shopName=(String(b.shopName||'').trim()||(regShop?regShop.name:'')).slice(0,100);
  if(!shopName) return send(res,400,{ok:false,error:'相手の店名を入れてください'});
  const licenseNumber=(String(b.licenseNumber||'').trim()||(regShop?regShop.licenseNumber:'')).slice(0,50);
  /* 品目明細：商品を選ぶ・自由に書くの両方、複数可。旧形式の単一品目も受ける */
  let rawItems=Array.isArray(b.items)?b.items.filter(x=>x&&typeof x==='object'):[];
  if(!rawItems.length&&(b.item||b.productId))
    rawItems=[{productId:b.productId,item:b.item,quantity:b.quantity}];
  if(!rawItems.length) return send(res,400,{ok:false,error:'品目を入れてください'});
  if(rawItems.length>50) return send(res,400,{ok:false,error:'品目は50件までです'});
  const items=[];
  for(const x of rawItems){
    const productId=String(x.productId||'').trim();
    let name=String(x.name||x.item||'').trim().slice(0,200);
    if(productId){
      const p=(db.products||[]).find(v=>v.id===productId);
      if(!p) return send(res,404,{ok:false,error:'商品が見つかりません'});
      if(!name) name=String(p.name||'').slice(0,200);
    }
    if(!name) return send(res,400,{ok:false,error:'品目を入れてください（商品を選ぶか、品目を書いてください）'});
    const q=Number(x.quantity);
    if(!Number.isInteger(q)||q<1||q>999999)
      return send(res,400,{ok:false,error:'数量は1以上の整数で入れてください'});
    items.push({productId,name,quantity:q});
  }
  const amount=Number(b.amount);
  if(!Number.isInteger(amount)||amount<0||amount>1000000000)
    return send(res,400,{ok:false,error:'金額は0以上の整数（円）で入れてください'});
  const memo=String(b.memo||'').trim().slice(0,500);
  const list=ensureTradeSales();
  let rec=b.id?list.find(r=>r.id===b.id):null;
  if(b.id&&!rec) return send(res,404,{ok:false,error:'記録が見つかりません'});
  /* 領収書・買取書などの写真（複数枚可）。既存写真は削除指定分だけ消し、
     それ以外は編集で消えない（写真・備考が消える事故を防ぐ） */
  const currentFiles=rec?tradeSaleImageFiles(rec):[];
  const removeIdx=new Set(Array.isArray(b.removeImageIndexes)
    ?b.removeImageIndexes.filter(i=>Number.isInteger(i)&&i>=0&&i<currentFiles.length):[]);
  const keptFiles=currentFiles.filter((f,i)=>!removeIdx.has(i));
  const removedFiles=currentFiles.filter((f,i)=>removeIdx.has(i));
  const newImages=receiptImageDataList(b);
  if(keptFiles.length+newImages.length>RECEIPT_IMAGE_MAX)
    return send(res,400,{ok:false,error:'写真は'+RECEIPT_IMAGE_MAX+'枚までです（現在'+keptFiles.length+'枚）'});
  const now=new Date().toISOString();
  const isNew=!rec;
  if(!rec){ rec={id:uid(),createdAt:now}; }
  let savedFiles=[];
  if(newImages.length){
    try{ savedFiles=saveReceiptImages('trade-'+rec.id,newImages); }
    catch(e){ return send(res,e.status||400,{ok:false,error:e.message}); }
  }
  Object.assign(rec,{date,shopId:regShop?regShop.id:'',shopName,licenseNumber,items,
    item:items.map(x=>x.name+(x.quantity>1?'×'+x.quantity:'')).join('、'),
    productId:items[0].productId||'',
    quantity:items.reduce((a,x)=>a+x.quantity,0),
    amount,memo,imageFiles:[...keptFiles,...savedFiles],updatedAt:now});
  delete rec.imageFile;
  if(isNew) list.push(rec);
  deleteReceiptImageFiles(removedFiles);
  saveDB();
  send(res,200,{ok:true,record:tradeSaleView(rec),totals:tradeSaleTotals(list.map(tradeSaleView))});
});
route('POST', '/api/admin/trade-sales/delete', async (req, res) => {
  if (!needOwner(req, res)) return;
  const b=await readBody(req);
  const list=ensureTradeSales();
  const idx=list.findIndex(r=>r.id===b.id);
  if(idx<0) return send(res,404,{ok:false,error:'記録が見つかりません'});
  deleteReceiptImageFiles(tradeSaleImageFiles(list[idx])); /* 写真も一緒に消す */
  list.splice(idx,1); saveDB();
  send(res,200,{ok:true,totals:tradeSaleTotals(list.map(tradeSaleView))});
});
/* 領収書・買取書などの写真の配信（オーナーのみ。公開URLにはしない）。
   開いて保存・共有できる */
route('GET', '/api/admin/trade-sales/:id/images/:index', async (req, res, p) => {
  if (!needOwner(req, res)) return;
  const r=ensureTradeSales().find(x=>x.id===p.id);
  const files=r?tradeSaleImageFiles(r):[];
  const fname=files[Number(p.index)];
  if(!fname) return send(res,404,{ok:false,error:'写真が見つかりません'});
  const f=path.join(RECEIPT_DIR,fname);
  if(!fs.existsSync(f)) return send(res,404,{ok:false,error:'写真が見つかりません'});
  const ext=path.extname(fname).toLowerCase();
  const type=ext==='.png'?'image/png':ext==='.webp'?'image/webp':'image/jpeg';
  res.writeHead(200,{'Content-Type':type,'Cache-Control':'private, no-store','X-Content-Type-Options':'nosniff','Content-Security-Policy':"default-src 'none'; sandbox"});
  fs.createReadStream(f).pipe(res);
});

/* §206 確定申告用まとめ（オーナーのみ）：その年の売上・仕入・棚卸し・経費を
   青色申告決算書の項目名・並びで1つにまとめる。数字の根拠を注記し、
   未記録の分は「未記録」と正直に出す（勝手に0や推定で埋めない。
   期末の自動記録（未確認）だけは仮の数字として明記して計算する） */
async function taxSummary(year){
  const yenF=v=>yen(v).toLocaleString('ja-JP')+'円';
  const from=year+'-01-01', to=year+'-12-31';
  /* お客様購入分と決済手数料は売上集計と同じ数え方（支払い日JST・税込・
     追加請求含む・キャンセル/未払い/返金除外）で年分を集計する */
  const analytics=await salesAnalytics(new URLSearchParams({period:'custom',from,to}),'month');
  const customerByMonth={};
  for(const b of (analytics.series||[])) customerByMonth[b.key]=yen(b.total);
  const customerTotal=yen(analytics.kpi&&analytics.kpi.total);
  const customerCount=yen(analytics.kpi&&analytics.kpi.count);
  const net=(analytics.kpi&&analytics.kpi.net)||{};
  const fees=yen(net.fees);
  const feeSource=net.source==='stripe'?'Stripe実額'
    :net.source==='mixed'?'Stripe実額＋Square概算（手数料率'+net.feeRatePercent+'%）'
    :'概算（手数料率'+(net.feeRatePercent==null?stripeFeeRatePercent():net.feeRatePercent)+'%）';
  /* 取引先販売分（記録の日付で数える） */
  const tradeByMonth={}; let tradeTotal=0,tradeCount=0;
  for(const r of ensureTradeSales()){
    const d=String(r.date||'');
    if(!d.startsWith(String(year)+'-')) continue;
    const m=d.slice(0,7);
    tradeByMonth[m]=(tradeByMonth[m]||0)+yen(r.amount);
    tradeTotal+=yen(r.amount); tradeCount++;
  }
  const months=[];
  for(let i=1;i<=12;i++){
    const m=year+'-'+String(i).padStart(2,'0');
    const customer=customerByMonth[m]||0, trade=tradeByMonth[m]||0;
    months.push({month:m,customer,trade,total:customer+trade});
  }
  const salesTotal=customerTotal+tradeTotal;
  /* 合計に入れていない分（その年のキャンセル・未払い・返金済み） */
  let excludedCount=0,excludedTotal=0;
  for(const o of (db.orders||[])){
    const date=jstDateOf(o.paidAt||o.createdAt);
    if(!date||!date.startsWith(String(year)+'-')) continue;
    const refunded=!!(o.stripeRefundId||o.squareRefundId||o.voidedAt);
    if(o.paid&&o.status!=='キャンセル'&&!refunded) continue;
    excludedCount++; excludedTotal+=yen(o.total);
  }
  /* レシート保管（購入日でその年分。購入日なしは含めず別に数える） */
  const receipts={purchase:{count:0,total:0},supplies:{count:0,total:0},shipping:{count:0,total:0}};
  const undated={count:0,total:0};
  const expenseByAccount={}; /* §206 科目別（備品・送料レシートを振り分け） */
  for(const r of ensurePurchaseReceipts()){
    const cat=receiptCategoryOf(r);
    const d=String(r.date||'');
    if(!/^\d{4}-\d{2}-\d{2}$/.test(d)){ undated.count++; undated.total+=yen(r.amount); continue; }
    if(!d.startsWith(String(year)+'-')) continue;
    receipts[cat].count++; receipts[cat].total+=yen(r.amount);
    if(cat!=='purchase'){
      const account=expenseAccountOf(r);
      if(!expenseByAccount[account]) expenseByAccount[account]={count:0,total:0};
      expenseByAccount[account].count++; expenseByAccount[account].total+=yen(r.amount);
    }
  }
  /* 棚卸し記録（期首・仕入合計・期末） */
  const rec=ensureInventoryRecords().find(r=>r.year===year)||null;
  const opening=rec&&rec.opening!=null?yen(rec.opening):null;
  const recordedPurchase=rec&&rec.purchaseTotal!=null?yen(rec.purchaseTotal):null;
  const closingConfirmed=rec&&rec.closing!=null?yen(rec.closing):null;
  const autoClosing=rec&&rec.autoClosing!=null?yen(rec.autoClosing):null;
  const closing=closingConfirmed!=null?closingConfirmed:autoClosing;
  const closingProvisional=closingConfirmed==null&&autoClosing!=null;
  /* 仕入金額：棚卸し欄に仕入合計が記録されていればそれを使う
     （買取分も含めて入れた想定）。無ければレシート保管の仕入合計を使い、
     買取分が含まれないことを明記する */
  const purchaseUsed=recordedPurchase!=null?recordedPurchase:receipts.purchase.total;
  const purchaseSource=recordedPurchase!=null
    ?'棚卸し欄に記録した仕入合計（買取分を含めて入れた想定）'
    :'レシート保管の仕入合計（買取分は含まれていません。買取分がある場合は棚卸し欄の仕入合計に足して記録してください）';
  const costOfSales=(opening!=null&&closing!=null)?opening+purchaseUsed-closing:null;
  const grossProfit=costOfSales!=null?salesTotal-costOfSales:null;
  /* 経費は青色申告決算書の科目順。レシート分（振り分け済み）＋決済手数料 */
  /* §238 人件費連携：給料管理の総支給額を給料賃金、社会保険の事業主負担を福利厚生費へ。
     源泉徴収額は預り金のため経費には入れず内訳に表示する */
  const payrollYear={gross:0,employerInsurance:0,withheld:0,residentTax:0,net:0,people:new Set()};
  for(let m=1;m<=12;m++){
    const month=year+'-'+String(m).padStart(2,'0');
    for(const sum of payrollMonthData(month,true).summaries){
      if(sum.staffId==='owner'||!(sum.grossTotal>0)) continue;
      payrollYear.gross+=sum.grossTotal||0;
      payrollYear.employerInsurance+=(sum.legal||{}).insuranceEmployer||0;
      payrollYear.withheld+=(sum.legal||{}).incomeTax||0;
      payrollYear.residentTax+=(sum.legal||{}).residentTax||0;
      payrollYear.net+=sum.netTotal||0;
      payrollYear.people.add(sum.staffId);
    }
  }
  payrollYear.peopleCount=payrollYear.people.size; delete payrollYear.people;
  const expenses=EXPENSE_ACCOUNTS.map(account=>{
    const fromReceipts=expenseByAccount[account]||{count:0,total:0};
    const payrollAmount=account==='給料賃金'?payrollYear.gross
      :account==='福利厚生費'?payrollYear.employerInsurance:0;
    const amount=fromReceipts.total+(account==='支払手数料'?fees:0)+payrollAmount;
    const notes=[];
    if(fromReceipts.count) notes.push('レシート保管'+fromReceipts.count+'件');
    if(account==='支払手数料'&&fees) notes.push('決済手数料・'+feeSource);
    if(account==='給料賃金'&&payrollYear.gross) notes.push('給料管理の総支給額（'+payrollYear.peopleCount+'人）');
    if(account==='福利厚生費'&&payrollYear.employerInsurance) notes.push('社会保険・雇用保険の事業主負担');
    return {label:account,amount,count:fromReceipts.count,note:notes.join('＋')};
  }).filter(x=>x.amount>0);
  const expenseTotal=expenses.reduce((a,x)=>a+x.amount,0);
  const incomeEstimate=grossProfit!=null?grossProfit-expenseTotal:null;
  /* 貸借対照表の元になる数字（分かる範囲。分からないものは未記録） */
  const yearEnd=year+'-12-31';
  const cashEntries=(db.cashEntries||[]).filter(e=>jstDateOf(e.createdAt)&&jstDateOf(e.createdAt)<=yearEnd);
  const cashBalance=cashEntries.length
    ?cashEntries.reduce((a,e)=>a+(e.direction==='out'?-1:1)*yen(e.amount),0):null;
  let receivablesCount=0,receivablesTotal=0; /* 未払い注文・追加請求（年末時点の参考） */
  for(const o of (db.orders||[])){
    const date=jstDateOf(o.createdAt);
    if(!date||date>yearEnd||o.paid||o.status==='キャンセル') continue;
    receivablesCount++; receivablesTotal+=yen(o.total);
  }
  for(const c of ensureAdditionalCharges()){
    const date=jstDateOf(c.createdAt);
    if(!date||date>yearEnd||c.status==='paid') continue;
    receivablesCount++; receivablesTotal+=yen(c.amount);
  }
  const pointEntries=(db.pointLedger||[]).filter(e=>jstDateOf(e.createdAt)&&jstDateOf(e.createdAt)<=yearEnd);
  const pointsBalance=pointEntries.length?pointEntries.reduce((a,e)=>a+yen(e.points),0):null;
  const balanceSheet=[
    {label:'現金',amount:cashBalance,note:cashBalance==null?'レジ現金記録がありません':'レジ現金記録の'+yearEnd+'時点の残高'},
    {label:'預金',amount:null,note:'通帳・銀行アプリで確認してください'},
    {label:'売掛金',amount:receivablesTotal,note:'未払い注文・追加請求 '+receivablesCount+'件（年末時点の参考。入金見込みが無い分は除いてください）'},
    {label:'棚卸資産',amount:closing,note:closing==null?'期末棚卸高と同じ':'期末棚卸高と同じ'+(closingProvisional?'（自動記録・未確認）':'')},
    {label:'未払金',amount:null,note:'仕入・経費の未払い分があれば入れてください'},
    {label:'預り金',amount:pointsBalance,note:pointsBalance==null?'ポイント残高の記録がありません':'お客様のポイント残高 '+pointsBalance.toLocaleString('ja-JP')+'pt（1pt=1円で計算）'},
    {label:'元入金・事業主借・事業主貸',amount:null,note:'通帳と現金の出し入れから入れてください'},
  ];
  const shopName=(db.settings&&db.settings.shopName)||'';
  const numOrUnrecorded=v=>v==null?'未記録':yenF(v);
  const lines=[];
  lines.push(year+'年分 青色申告決算書用まとめ'+(shopName?'（'+shopName+'）':''));
  lines.push('※このサイトの記録から集計した目安です。青色申告決算書（損益計算書・月別売上・貸借対照表）の項目名・並びに合わせているので、e-Taxや会計ソフトに上から写せます。');
  lines.push('※金額は税込です。青色申告特別控除・専従者給与などは含んでいません。');
  lines.push('');
  lines.push('【損益計算書】');
  lines.push('売上（収入）金額：'+yenF(salesTotal));
  lines.push('　お客様購入分：'+yenF(customerTotal)+'（注文'+customerCount+'件＋支払い済み追加請求）');
  lines.push('　取引先販売分：'+yenF(tradeTotal)+'（'+tradeCount+'件）');
  lines.push('売上原価');
  lines.push('期首棚卸高：'+numOrUnrecorded(opening)+(opening==null?'（棚卸し欄で記録してください）':''));
  lines.push('仕入金額：'+yenF(purchaseUsed));
  lines.push('　内訳：レシート保管の仕入 '+yenF(receipts.purchase.total)+'（'+receipts.purchase.count+'件）'
    +'／棚卸し欄の仕入合計 '+(recordedPurchase==null?'未記録':yenF(recordedPurchase)));
  lines.push('期末棚卸高：'+numOrUnrecorded(closing)
    +(closingProvisional?'（自動記録・未確認。棚卸し欄で目視確認して確定してください）':'')
    +(closing==null?'（棚卸し欄で記録してください）':''));
  lines.push('差引原価（期首棚卸高＋仕入金額−期末棚卸高）：'
    +(costOfSales==null?'未記録（期首・期末の記録がそろうと計算できます）':yenF(costOfSales)));
  lines.push('差引金額（売上−差引原価）：'
    +(grossProfit==null?'未記録':yenF(grossProfit)));
  lines.push('経費（科目別・決算書の並び順）');
  if(expenses.length) for(const x of expenses)
    lines.push('　'+x.label+'：'+yenF(x.amount)+(x.note?'（'+x.note+'）':'')
      +(x.label==='支払手数料'?' ※決算書の空欄科目に「支払手数料」と書いて入れてください':''));
  else lines.push('　（経費の記録はありません）');
  lines.push('経費計：'+yenF(expenseTotal));
  lines.push('人件費の内訳（給料管理から）：給料・賃金（総支給額）'+yenF(payrollYear.gross)
    +'／社会保険・雇用保険の事業主負担'+yenF(payrollYear.employerInsurance)
    +'／源泉徴収額（預り金・経費には含めていません）'+yenF(payrollYear.withheld)
    +'／住民税特別徴収額（預り金）'+yenF(payrollYear.residentTax)
    +'／差引支給額合計'+yenF(payrollYear.net));
  if(payrollYear.gross) lines.push('　※レシート保管に給料のレシートも入れている場合は二重計上になるため、どちらか一方にしてください。');
  lines.push('所得金額の目安（差引金額−経費計）：'
    +(incomeEstimate==null?'未記録（期首・期末の記録がそろうと計算できます）':yenF(incomeEstimate)));
  lines.push('');
  lines.push('【月別売上（決算書の月別売上欄用）】');
  lines.push('月／お客様購入分／取引先販売分／合計');
  for(const m of months)
    lines.push('　'+Number(m.month.slice(5,7))+'月：'+yenF(m.customer)+'／'+yenF(m.trade)+'／'+yenF(m.total));
  lines.push('　計：'+yenF(customerTotal)+'／'+yenF(tradeTotal)+'／'+yenF(salesTotal));
  lines.push('');
  lines.push('【貸借対照表の元になる数字（'+yearEnd+'時点・分かる範囲）】');
  for(const x of balanceSheet)
    lines.push('　'+x.label+'：'+(x.amount==null?'未記録':yenF(x.amount))+'（'+x.note+'）');
  lines.push('　※期首（'+year+'年1月1日）の棚卸資産は期首棚卸高 '+numOrUnrecorded(opening)+' です。その他の期首残高は前年の決算書から写してください。');
  lines.push('');
  lines.push('【根拠・注意】');
  lines.push('・お客様購入分：支払い済み注文（店頭＋オンライン、支払い日の日本時間で集計、送料・梱包料・消費税込み、ポイント利用分は差し引いた実際に受け取る額）＋支払い済み追加請求。');
  lines.push('・取引先販売分：取引先販売記録の日付で集計。');
  lines.push('・仕入金額の根拠：'+purchaseSource+'。');
  lines.push('・期首棚卸高・期末棚卸高：棚卸し・在庫金額欄の'+year+'年の記録。');
  lines.push('・経費：レシート保管（備品・送料）の購入日が'+year+'年の分を科目に振り分けたもの＋決済手数料（'+feeSource+'）。科目はレシート登録時に選べます。選んでいない分は、送料は荷造運賃、備品は品目・用途の言葉（交通費・駐車場など）から自動で振り分け、それ以外は消耗品費にしています。');
  lines.push('・貸借対照表：現金はレジ現金記録、棚卸資産は期末棚卸高、売掛金は未払い注文・追加請求、預り金はポイント残高から出しています。預金・未払金・元入金などはこのサイトでは分からないため未記録です。');
  if(excludedCount) lines.push('・キャンセル・未払い・返金済みの注文 '+excludedCount+'件（'+yenF(excludedTotal)+'）は売上に入れていません。');
  if(undated.count) lines.push('・購入日が入っていないレシート '+undated.count+'件（'+yenF(undated.total)+'）は、年が分からないためこのまとめに入れていません。購入日を入れると入ります。');
  lines.push('・このサイト以外の売上・仕入・経費（現金払いの交通費など）は含まれていません。ある場合は別に足してください。');
  lines.push('・お客様の氏名・住所・電話・メールは入れていません。');
  return {year,shopName,salesTotal,customerTotal,customerCount,tradeTotal,tradeCount,months,
    opening,purchaseUsed,recordedPurchase,receiptPurchase:receipts.purchase,
    closing,closingProvisional,costOfSales,grossProfit,
    expenses,expenseTotal,incomeEstimate,fees,feeSource,balanceSheet,payrollYear,
    receipts,undated,excludedCount,excludedTotal,text:lines.join('\n')};
}
route('GET', '/api/admin/tax-summary', async (req, res) => {
  if (!needOwner(req, res)) return;
  const year=parseInt(new URL(req.url,'http://localhost').searchParams.get('year'),10);
  if(!(year>=2000&&year<=2100)) return send(res,400,{ok:false,error:'年を指定してください'});
  const summary=await taxSummary(year);
  send(res,200,{ok:true,year,summary,text:summary.text});
});

/* §200 売上コピー（全部入り・オーナーのみ） */
route('GET', '/api/admin/sales-copy', async (req, res) => {
  if (!needOwner(req, res)) return;
  const q=new URL(req.url,'http://localhost').searchParams;
  const year=q.get('year')?parseInt(q.get('year'),10):null;
  const month=q.get('month')||'';
  if(year!=null&&!(year>=2000&&year<=2100)) return send(res,400,{ok:false,error:'年を指定してください'});
  if(month&&!/^\d{4}-\d{2}$/.test(month)) return send(res,400,{ok:false,error:'月はYYYY-MMで指定してください'});
  const shop=String(q.get('shop')||'').trim().slice(0,100);
  send(res,200,{ok:true,text:salesCopyText(year,month,shop)});
});
route('GET', '/api/admin/analytics/sales', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const result = await salesAnalytics(new URL(req.url, 'http://localhost').searchParams);
  if (result.error) return send(res, 400, { ok: false, error: result.error });
  send(res, 200, result);
});
/* 期間内の日別集計CSV（帳簿用）。3年を超える期間は月別で出す */
route('GET', '/api/admin/analytics/sales.csv', async (req, res) => {
  if (!needAdmin(req, res)) return;
  const params = new URL(req.url, 'http://localhost').searchParams;
  const result = await salesAnalytics(params);
  if (result.error) return send(res, 400, { ok: false, error: result.error });
  // 日別で出し直す（月別表示の期間でも、3年以内なら日別CSVにする）
  const days = Math.round((Date.parse(result.to + 'T00:00:00Z') - Date.parse(result.from + 'T00:00:00Z')) / 86400000) + 1;
  const dailyParams = new URLSearchParams({ period: 'custom', from: result.from, to: result.to });
  const daily = days <= 1096 ? await salesAnalytics(dailyParams, 'day') : result;
  const rows = daily.series.map((b) => [b.key, b.total, b.count, b.store, b.online, b.fee || 0, b.refund || 0, b.net != null ? b.net : b.total]);
  const escCsv = (v) => '"' + String(v == null ? '' : v).replace(/"/g, '""') + '"';
  const csv = '﻿' + [['日付', '総売上（税込）', '注文件数', '店頭売上', 'オンライン売上', '決済手数料', '返金', '純売上'], ...rows]
    .map((r) => r.map(escCsv).join(',')).join('\r\n') + '\r\n';
  res.writeHead(200, {
    'Content-Type': 'text/csv; charset=utf-8',
    'Content-Disposition': 'attachment; filename="sales-' + result.from + '_' + result.to + '.csv"',
    'Cache-Control': 'private, no-store',
  });
  res.end(csv);
});


/* ---- 静的配信・アップロード ---- */
const MIME = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript', '.css': 'text/css', '.png': 'image/png', '.jpg': 'image/jpeg', '.jpeg': 'image/jpeg', '.webp': 'image/webp' };
/* index.html はメモリに保持し、mtime＋サイズが変わったときだけ読み直して
   gzip版も作り直す（毎リクエストのファイル読み込みと圧縮を避ける）。
   ETag は内容ハッシュで、gzip版は別ETagにする（圧縮有無を取り違えない）。
   Cache-Control: no-cache＝保存は可だが毎回再検証し、変わっていなければ
   304で本文なし（デプロイ直後に古い画面が残らない） */
let indexCache = null;
/* /shop-admin 用HTML：管理フラグとmanifest/アイコン/themeを静的HTMLの時点で管理用に差し替える（§79）。
   iOSのホーム画面追加はJSで差し替える前の通常manifest（start_url=/）を読むことがあり、
   その場合アイコンを押してもお客様画面が開いてしまうため、サーバー配信時点で確定させる */
function adminIndexBody(body) {
  return Buffer.from(body.toString('utf8')
    .replace('window.__SHOP_ADMIN__=false', 'window.__SHOP_ADMIN__=true')
    .replace('href="/icon-512.png?v=270"', 'href="/shop-admin/icon-512.png?v=270"')
    .replace('href="/apple-touch-icon.png?v=270"', 'href="/shop-admin/apple-touch-icon.png?v=270"')
    .replace('href="/manifest.json?v=270"', 'href="/shop-admin/manifest.webmanifest?v=270"')
    .replace('content="トレカ販売" id="appleTitleMeta"', 'content="トレカ販売管理" id="appleTitleMeta"')
    .replace('<title>トレカ販売</title>', '<title>トレカ販売管理</title>')
    .replace('<meta name="theme-color" content="#c8102e">', '<meta name="theme-color" content="#222222">'), 'utf8');
}
function getIndexCache() {
  const file = path.join(PUBLIC_DIR, 'index.html');
  const st = fs.statSync(file);
  if (indexCache && indexCache.mtimeMs === st.mtimeMs && indexCache.size === st.size) return indexCache;
  const body = fs.readFileSync(file);
  const hash = crypto.createHash('sha256').update(body).digest('hex').slice(0, 32);
  const adminBody = adminIndexBody(body);
  indexCache = {
    mtimeMs: st.mtimeMs, size: st.size, body, adminBody,
    gzipBody: body.length >= GZIP_MIN_BYTES ? zlib.gzipSync(body, { level: 9 }) : null,
    adminGzipBody: adminBody.length >= GZIP_MIN_BYTES ? zlib.gzipSync(adminBody, { level: 9 }) : null,
    etag: '"' + hash + '"', gzipEtag: '"' + hash + '-gz"',
    adminEtag: '"' + hash + '-admin"', adminGzipEtag: '"' + hash + '-admin-gz"',
  };
  return indexCache;
}
function serveIndex(req, res, admin) {
  const c = getIndexCache();
  const plainBody = admin ? c.adminBody : c.body;
  const gzipBody = admin ? c.adminGzipBody : c.gzipBody;
  const useGzip = !!gzipBody && acceptsGzip(req.headers['accept-encoding']);
  const etag = admin ? (useGzip ? c.adminGzipEtag : c.adminEtag) : (useGzip ? c.gzipEtag : c.etag);
  const headers = {
    'Content-Type': 'text/html; charset=utf-8',
    'Cache-Control': 'no-cache',
    'ETag': etag,
    'Vary': 'Accept-Encoding',
  };
  if (ifNoneMatchHits(req.headers['if-none-match'], etag)) {
    res.writeHead(304, headers);
    res.end();
    return;
  }
  const body = useGzip ? gzipBody : plainBody;
  if (useGzip) headers['Content-Encoding'] = 'gzip';
  headers['Content-Length'] = body.length;
  res.writeHead(200, headers);
  res.end(req.method === 'HEAD' ? undefined : body);
}
/* アップロード画像：ファイル名は日時＋ランダムで一意で、差し替え時は
   新しい名前になるため、1年 immutable で公開キャッシュしてよい。
   バイナリなので gzip はしない。ETag はサイズ＋mtime */
function serveUpload(req, res, file) {
  let st;
  try { st = fs.statSync(file); } catch { return send(res, 404, { ok: false, error: 'not found' }); }
  if (!st.isFile()) return send(res, 404, { ok: false, error: 'not found' });
  const etag = '"' + st.size.toString(16) + '-' + Math.floor(st.mtimeMs).toString(16) + '"';
  const headers = {
    'Content-Type': MIME[path.extname(file).toLowerCase()] || 'application/octet-stream',
    'Cache-Control': 'public, max-age=31536000, immutable',
    'ETag': etag,
    'X-Content-Type-Options': 'nosniff',
    'Content-Security-Policy': "default-src 'none'; sandbox",
  };
  if (ifNoneMatchHits(req.headers['if-none-match'], etag)) {
    res.writeHead(304, headers);
    res.end();
    return;
  }
  headers['Content-Length'] = st.size;
  res.writeHead(200, headers);
  if (req.method === 'HEAD') { res.end(); return; }
  fs.createReadStream(file).pipe(res);
}

/* HOME-ICON-START ホーム画面アイコン（favicon / apple-touch-icon / manifest）。
   iPhoneの「ホーム画面に追加」は追加した時点の apple-touch-icon を読むため、
   head の静的リンク先（/apple-touch-icon.png 等）で店舗ロゴを配信する。
   正方形版（shopIconSquare、管理画面アップロード時に白背景512×512で生成）を優先し、
   無ければ元のロゴ、それも無ければ組み込みの赤いカード絵柄を返す。
   URLは固定で中身が変わるため no-cache＋ETag（immutableにしない）。 */
const HOME_ICON_FALLBACK_PNG = Buffer.from('iVBORw0KGgoAAAANSUhEUgAAAgAAAAIACAIAAAB7GkOtAAAHQklEQVR42u3bMW6rQBSG0RCxANgIlOy/g5KVsAXXjlBs2UL23P+c+r3EjIb7DSTp1mH6ASDPryUAEAAABAAAAQBAAAAQAAAEAAABAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEAAABAEAAABAAAAQAAAEAEAAABAAAAQBAAAAQAAAEAAABAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEAAABAEAAABAAAAQAAAEAEAAABAAAAQBAAAAQAAAEAAABAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEAAABAEAAABAAAAQAAAEAQAAABAAAAQBAAAAQAAAEAAABAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEAAABAEAAABAAAAQAAAEAQAAABACARL0l4NRy7Bahkm2cLQJ/dOswWQUMfTFAADD6kQEEAKMfGUAAMPqRAerxW0CmP9gPAoC7HbuCJF4BucnhjtdBngAw/bFPEADc1dgtCAAAAoADHfYMAoA7GTsHAcA9jP2DAAAgADi+YRchAAAIAA5u2EsIAAACgCMbdhQCAIAAACAAAAgA57yuxb5CAAAQAAAEAAABABAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEAAABAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEAAABABAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEAAABAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEAAABAEAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEAAABAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEAAABAEAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEAAABAEAAABAAAD6ntwSE2Mb5+X+8HLsVQwAgYuL//3/1AAGA4nP/4ddUAgQAIua+EiAAYPSff1MZQAAgaPTLAAIA0aNfBhAAiB79MkDT/CEYpn/WJwRPABj9HgXwBACmv8+MAIBJ6pOTwysgDNDLL8HrIDwBQOjx2aMAAgC5E1MDEADInZUagABA7pTUAAQAcuejBiAAAAgAhB2NPQQgAJA7EzUAAYDcaagBCAAAAoDjv2sHAcAEtAIgAAAIAA6/1gEEAAABwLHXaoAAACAAOPBaExAAAAQAR10rAwIAIAAACABczFsO64MAACAAAAgAtXm/YZUQAAAEAAABAEAAABAAqvCzTWuFAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAACAJdajt0iWCsEAAABAEAAABAAAASAQvxs0yohAAAIAAACQALvN6wPAgCAAAAgACTwlsPKIAAACACOutbEmiAAAAgADrxWAwQAAAHAsdc6gAAAIAA4/FoBEABMQNcOAgCAAOAg7KpBADANXS8IAGaiK0UAABAAcDR2jQgAmI+uDgEAU9J1IQBgVroiBABMTNOfVvWWgC+fm9s4G/3gCQCPAj45CAAa4DPDe7wCoqV52sTrIKMfTwCQOFtNfzwBQNyjgNGPAEBcBox+BADiMmD0IwAQlwGjHwGA78rA1SUw9xEAyCqBuY8AQJMleKEHJj4CAGV7APhDMAABAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEAAABAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAABAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEAAABAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAABsAQAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAE/axtkiYF8hAAAIAAACAIAA1OR1LXYUAgCAADiygb2EAAAgAA5uYBcJAAACgOMb2D8CgHsYOwcBwJ2MPYMAACAAONBhtyAAuKuxT2hHtw6TVUizHLtFwOjHE4D7HOwKAcDdjv1AEq+A0nkdZPRbBAFABjD6EQBkAKMfAUAMMPQRAABK8VtAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAJgCQAEAAABAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEAAABAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAAAEAAABAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEAAABAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAADS3QA420Ft3I79AAAAAABJRU5ErkJggg==', 'base64');
const HOME_ICON_PATHS = new Set(['/apple-touch-icon.png', '/apple-touch-icon-precomposed.png', '/favicon.ico', '/icon-192.png', '/icon-512.png']);
/* 管理画面用（#shop-admin からホーム画面に追加したとき用）：ロゴ＋「管理」帯の正方形版 */
const HOME_ICON_ADMIN_FALLBACK_PNG = Buffer.from('iVBORw0KGgoAAAANSUhEUgAAAgAAAAIACAIAAAB7GkOtAAAc70lEQVR42u3daXxU9aHw8XNmkpmELCQgm1hFiha3WsXiQl2wKFqrVm9rr6LUyqKtvbbiyrWt/Vw3rlp62/pordvH1q1WW663CFaRirhWXFoIm6CyI2v2SSZz5nlBVUjCHiDL9/sKTiaT5P+fOb+zzJkJXy/5YgBAxxMzBAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAIAAACAAAAgAAAIAQPuSYwhoAdmsMdgDwtAYIADsiXV+umHDej/MS8RyEwZk94tSddl0QxAEQSwW5sQNCALALt/qzNano1Sq02H9Y/nJqKq299jvdT33NAOz+y255f+t/b/nY/l5DWvWp97/MFZQEMYd1GV7ns2vl3zRKLDNm/3ZdPn6wkMPLvjyYfvfcUNO1xJD0hpUvT1r+S8eWD/llfrlH+eUFBsQBICWfaQEUU0qlpfc96ario45ovDLHjatzrq/vFj9Xtmin/4ilp8MEwknZhAAWmbDP1Ndu//4G4oHHVVw5KHGozWrfP2d1Y/+7/J7fh8vLAycJGaLnANgK6Lq2iAM+oy7rtd/XGw0Wr+iY44oPOqwTG3q44eeChM5sbykMUEA2IH9wzCqquk85CudTzp676tGGo82M285Of3uHxdLJmrK5ldMfyteVOBwEM0/VBwCYnNr/0xFVY/R53/+7psMRhvVsK583rAfrX/+5XhRoQbQlBeN0byoqqbn94b1/eVPDUUb3sEv7XzAw3eWfHVQVJsyGggA2yQbRdkoKjruyDA312i0abndunY6rH9UX28PgKbiI/N6GAU23fiPorq6/W6+uudlwwxGO1By6vH1S5dXvfFuLOmCbQSArdn3v8b0vnq0cWg3upw5JL1iTfW7s8KYnX4+4yQwm8pmw1hs4Np3jUQ7U/fRshl9j48XFxoKPmVzgE1kalIHPPI/jhe3P7k999rv9uszFVWGAgGgua3/KEruu3fBoV/wPsPt8KmeTBQcfnBu19JsFBkNBIBNhWFDxbr9br0msW8vg9EulQwZ1O2iczIVlYYCAWATUaqudMjggiMOMRTtWNdzT+t08IH/+hQBBMAQsEG2rr7omCPzD+hjKNqxokED8vbfJ5vJGAoEgI0CEGWjqmrj0O5lqmud5EcA2HjtHyV6dO30xf6Got0rPv7LsbykBiAAfBKA+nThUYd1/+43DUW7t+9/jcnpUiIACAAbNaDBceGOM9nW/ggAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAALBlOYaAjmPF3b+vfPMfsWTu5m4Q1aS6DTu75LQTjRUCAG1YVFcfBMEH/3Fj1YyZYTI3CILU/A8b1pYH8c3v+GYy5S+/mdi7exAEUXWq+4Xn9LziO2EYhImE8UQAoLVLf7wmvWpN3aJl8y74YSyZyNSkgkxmw5fCnJx4ceGWv71hbXnDqrUb/r341ruW3nlvmEgcNPHBMBZL7r9PvKCTEUYAoPVt8tfWrfnT5I8f/MP6F1+L5efFEokoVRfGY1va5G+i0e2juvqgrv4fR38jSqV6jPz3klOO3+u8Mww1AgCtyJJx99T8Y86qx/8cLyjKKe0cZLMb1uc7e79hGARBLC8Zy89b9ciEjx/8Y/nfXi869ojuF51rzBEA2MNWPTJhxb2PVb8zK6qvzyktDbLBJ2v/FpXNxvKSQV5y5W8eXfunySvve2L/O28oHHi48UcAYA+ofm/27K+PiFJ1mcqqWF4yntspyO7yHxrvXJSpTVW9+d7ss0fm7tXl0L89kdO11FzQFrkOgDYp9cHidROnlg0dnimvyKbTsfy8Dcdqdo8wFovl50W1dbXvfzRr6HfWTZzasL7CpCAAsOvX/gsXzTvvB7O+/p0oVRfE47tz1b9pB8JYXrJ23sJZXx/+/qjro5qUqUEAYBdKL18191uXV783O7e0yx5b9W9cgXg8t7Tr2gl/nfvvPzA7CADsElFdfdmZI/5x3L/VzH4/Vpi/S8707phsNl5YsP6FV2b0PeGDK2/KRpHJQgCgxTSUV8w77/L1k6el16yNJRNBtvU9l5KJ9Kq1y3/98Edjb89mNIA2wKuAaAMyldULRo5dO3FqvKigNf+eYU48Xly47Of3B2HYZ9x1Jg57ALBTsg2ZeRdduebPz231XRxax6+bjRcXLrvjtx9cdYu5QwBgp8w559J1E6fGiwta0UH/rTagqGD5Lx/68NrbTB8CADuofvnHNTPnxvKTQbZN/d5hGObkVL89K1NRZRIRANhuqQWLZp9xSf2K1WE83vaeWvnJ8pfeeP+SazPllaYSAYDtUDtnwbzzr6iZOS+W31bfiz9eVLBmwnPzL7k2U+46YQQAtn3zf+Hiir+/HSvs1MYO/mwsm40XF62d8NdMZbUJRQBgm1S/W/b+Jdfkdi5pMyd+t9CAwk6zhn4nvWqNaUUAYOtmnzUqqq5tDe/00BJPsljt/A/nXzTGtCIAsBWrHpkQ1aa262O8WvvTLJlILVxc/sIrJhcBgC1Zed/jmYqqdrL5HwRBEIQ58dr5C9dNnGpyEQDYrKW3/7bqrX/G8pPt7O/K6Vy88qEn1z03zRQjANCM9Op11e+WRemG9rT5/8leQJipqqn6+3tRrY8NQACgiYrpf1/1+J/ihfnt8q+LFxcu+sn49EovB0IAYFP1yz5e/uuH4wVFQbad/oXZbLywYNFP7sw2NJhuBAA+E1VWl7/4apjIbcd/YxiPrX3mhSD0vEMAYKOt49TCRbH8vDZ/5ddWG5BMpN7/0IQjAPDJ5n99eu4FV8Ta9eZ/EARBGEbVtXMvuMKMIwDwyQMxmYjlJTrIHxvPzzPjCAD8y/ujx0bVqXb46s+m+wC5OTVl85fefq9JRwAgCIKg+u2Z2UymQ/ypYZipqK6ds8CkIwAQBEEQtvuj/5s87cIwN8ekIwAQBEEQxjvSQzGbDXNzTToCAMHyux6unbMwzOkoG8Wx/Lx1f5mybvLfTD0CQEdXPWNmw7ryIBZ2kL83jMdTHy1JLVxk6hEAOrowkRvEOtZDMYzFO84eDwIAgAAAIAAACAAAAgCAAAAgAAAIAAACQDsQ1aY6yluBbhCG2SidrU+begSAjm6v885Ifm7vIBN1kL83W19fdNQRRcceaeoRADq60q9/Nfm5Xh1nJyCqqy885kuFAw4z9QgABB3uEJDjPwgA/GujuKY2yGY7TO2iKFVn0hEACIIg6HbhOWGyY3wofCZK9OpW+rWTTDoCAEEQBL2vHh1LJjrCTkA2k8nrs89e3z7TpCMAEARBENXVd6BPSYzHzTgCAJ88EJOJgyc+GNXVt/ft/2y8qODgiQ+acQQAPhPG41EqFYTt/IMhM9U1PhEeAYBN5Pbq3mPk+VFtqj3vADRk9rn++2GOQ0AIAGwkp0vnLmcNybbro0DZhky3C88JnQNAAKCR0qEn9LxsWKa8sh3+bWHQsL68710/S+zT00QjANBkJZnILRz4pdzuXbNRe3tfoGw6k99v//yD+oVxTzoEAJrT/eJ/63TwAdl2d6Fspqqq6zlDiwcdZYoRANis/cZdl1PauT1dFJatTxceeWj3S75lchEA2JLCgYfndt+rPZ0Njurq8/r1ye//eZOLAMBWHDLl0fxDDmwnbxGaiUq/dtIX/nCXaUUAYOtyu3Xpc/v1DZXlbf66sDDMVFUf8ODt5hQBgG2Vf1C/bt88K1NZ1ba3/iuqel93WaxTvgmlFcoxBLROiV7d+z3w31EqVT7l1Tb6TtFRbWrvK0fse9NVLv3FHgBsn3hxYf8Jv83t0S3b0PZOBkTVtSVDvtLnjrHW/ggA7IgwHu9yzqlRTW0bOxkQZYN4rOS0E8wgrZlDQLR2+4//cZjIXXbnffHiwrZycUCUSvW9++YeI84zfQgA7JT9brkmyGaX/fz+eGGn1r4rEGWjVF3f39zS47su+0IAYKeF8dh+t12brU8vv+vhMB6P5ee1zt8zU10TxuP73/Uza38EAFquAbHY/r/4SZgTr36nrPylN+JFBa3tcFBUmyoZekKX00/qOep884UAQAvrc8d/RjWpecPHrJ3w11Z0SiAMMxWVvceM3O/2seaINsSrgGhrD9lOef3uH9flzCGZ8sqgFbxrdDYTZdZX9L7m0v3+29ofAYBdvd9aUnzgI+MHfPBy4nO9opraPXWVQLY+nams7nzS0QM+nL7vzVcFoZlBAGA3PHALOiX33fvQvz1RfPzARK9uDevLd9/hoDDINmQa1lfkf6Fv12+cetAz9yf33dunPNImt6UMAW1X7l5dDnnhkYqX3ljzp8kfP/x0prJ6N5wYaFhXnt+vT+nXztv7ykuSffYxCwgA7DHFJx5dfOLRJaeeUPX2zMU//UWsqFMYjwfZbEteMZDNBmGYTTdkM5l+vx3X6dADi4490sgjANAqlJ4xuPSMwV3PPW3puLvXPPNCLJmIqmuDIAhzc3a4BNkoChoyQRjECgqimpre//m9vc45Pf8gn+uCAEDr0+mQA/o9/PPPpxvqPlgyb9gPw2Ru7ZwFmYqqIBYLgiCWl9zKwfowzNbVR+l0EARBJkr06p74XK9YIvegiQ+GOTmxvKQRRgCg9QpjsTCZyO/f9/AZ/xcEwbI776sumxfLzQ2CYN1z0+o+WhzGNvuwj6L6oqOOLDzykCAIotq6LmcN6frN0w0pAgBt0t5Xj/r03+tfmF47d2GYu9mHfbYu3XnwsZ0OPdC4IQDQrpQM+UrJkK8YB9jAdQAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAAAmAIAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEAAABAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEgK0LQ2MAAkDHexwkExUv/33pbfcYinZv/kVj0qvWBDHPfQSATzb/o9pUw9r1RqLdq1+xKpuJjAMCwKaPhvw8g9AB9vZyDQICQOO1/5o/P1f5xruGoh1b/Ye/VL87O8zNMRQIAJ8JE7nVM8tq5ywIslmj0S5lo6hy+lt1S1eE8bjRIAiC8PWSLxoFPltHNGSOmPnX5H57G4r2Z+1fXpx77qWxgk6GAnsANCeK1v7vX50kbH8y5ZXlL0z34h/sAbCFXYBskImOrpxpJNqZ1ILFM/p9Jae01CE+7AGwuU2CMAjD90dfbyTaVdYbGhZcen1OUbG1PxuLj8zrYRTYtAFB1Zvv1S9Z3nnwcbGElwy2eQ1ry2d//ZLKV2aEyYTRwB4AW9kJiBcWrLjvsdVPP2sw2oFFP76jfNqbsU75hgIBYNv2DfM7rf3TXxvWlhuKNq1m1rzKN/8Rd4kfAsB27AbkJdc9O3Xued+P6uqNRhuVWvDR3PN+UPPPOWHCwR+ae5p7FRBbENXVJ3p263zycZ//zS1hjquH2s7E1abKzrgk9cHi9MrVsbxE4NQvze7oOwnMljYQcuKZqpqqt95r+HhN5yFf0YA2Ib1q7ZxzL62c/lY2nY7lOo2PALDDDYjFYnnJyldnZNZVpFetKfjSwcakNVtxzyPLf/HA+hdeiRd2Cl32xZaf3Q4BsW2PlDCqqg7i8b2+dUaXs4Z0/ebphqS1WXbnfZVvvrv6j8/G8vNieUkv+UcAaFHZbKayOtGre26PvQ589JfJ/fcJstlYXtLA7JnZiKJsuiEIgvXPT1/0n3fULVmWqayJF3qrHwSAXbneCRoysYL8MBbLVNf0Hvu9vc6xQ7AHLLn1rjXPvBDPz8umG6JUXZib43M9EQB2095AEARBGGbTDdlMxnjsgWdvbk4YjwfZrPU+O8bnQrDDq5/ws9WQDxhpBRMB28uLBAAEAAABAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEAAABAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAAAEAAABAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEAAABAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAAAEwBAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAu1PYt29fowBgDwAAAQBAAAAQAAAEAAABAEAAYBNhGLbk4zXmEQstJl5aWmoU2EV69Ojx0ksvDRgwoKioaN26dZWVlTtzbyUlJS+//PKJJ564zz77BEGwevXqTCZjkGGH5RgCdp2RI0eWlJQMGTJkyJAhQRC8//77L7300rRp09544410Or299zZs2LDS0tJjjjnmmGOOCYKgvr7+nXfeeeONN5555pkPPvjAaMN276C7EphdZMMGe6dOnRotr6mpOf7449evX79d91ZQUDB16tSuXbs2/dIZZ5wxZ84cAw72AGgtRowY0XTtHwTBY489tr1r/yAIfvCDHzS79p86dWorWfvn5+cPGzZsV/+UsrKyV1991aMLAaD16tu378iRI5sur6+vf+CBB7b33vr06fPd73632S/dc889O//b3nfffSeffPLOfPu4ceMKCgrGjh27qwf2d7/7nQAgALReYRjecsstiUSi6ZcSicRrr722jfdz9NFHr169OplM/vKXv8zNzW32Nk8++eQO/IZPP/30tddea6bo4Lyojpb37W9/e+DAgS11bzfffPOhhx5qVEEAaO369Olz/fXXt9S9DR8+/NxzzzWqIAC0dgUFBffee29RUVGL3NvAgQNvuOEGowoCQGsXhuH48eP79evXUnc4bty4nBynqWBX8eyixVx33XUbLvhqwf2Jtj4mK1asGDRoUKOFY8aMufzyyzdeUlFRccQRRzS62VNPPdV0IQgArc7YsWObfd1nEAQzZ84cPXr0T3/609NOO63Rl+rq6s4+++x169ZtvHDw4ME33XTT5l72M3Xq1LFjx2az2SAIksnkH//4xx49ejS92Y9+9KMtvNwolUpt/N9rrrkmmUw2us2tt9560kknNVo4bdq0pmc4ampqPAAQADqiMAxvvPHGiy66qNmv1tbWXnnllStXrvzVr341dOjQRu8Nl0wmzznnnNtvv/3TJUVFRcOHD9/c2v+jjz4aM2ZMRUXFp0tuuummu+66q+ktr7jiiueee66+vn5b/oRmL0yrra1turCurm7lypUmnfbBOQB2VpcuXQ488MDNffXmm29euHBhEARz58594YUXmt5g+PDhXbp0+fS/lZWVZ5999tVXX7106dJGt6yoqLj00ks3XvsHQTBp0qRp06Y1vdu+ffuOHj3a7IAAsAutWbPmggsuuOGGG5oeCXn++eefeOKJT//b7KZ6fn7+BRdcsPGS++67b9iwYeXl5RsvTKVSo0aNmj9/ftN7uPHGG5vd0h89erQ3u4UtcAiIlvHEE0+88sorv/71rw877LANS2bPnj1mzJiNbzNz5swZM2YMGDBg44VRFPXv33/jJYcccki3bt0a3f/vf//7t956q9kfvWjRoscee+ziiy9utLygoOAb3/jGQw89tAeHpWfPngsWLNjqzYqLi7flZiAAtFKLFy/+1re+9eMf//jCCy9cuXLliBEjmu4TPP744xsCkEqlpk+f/vzzz0+ZMqXRSeBmbflo/t13333++edvOJFbV1f3+uuvT5kyZcqUKStWrDAvIADsDul0+sYbb5w9e/Z7773X7MnS5557buDAgVOmTJk+fXqjl+LsjDVr1jz00ENdu3adMmXKK6+84mU5IADsGRsf92+kpqZmF71l5h133GHkQQDYM6655prLLrtsF9355Zdf3ujiqR02ePDgRYsWmS/wKiAAewBAS/v444/PPPPMRgsvu+yyRp9vU1VV9dWvfrXRzR588MFDDjnEGCIA0CZFUbR69epGC5ueo272Ztt4GTMIAOy43r17N3s5cVOnnHJKoxfs33bbbffff78xRACgsbVr1254K4jdr3v37vvuu68pAAFgz5g2bdpVV121R370+eeff/PNN5sC2ByvAgKwBwC70vXXXz9q1Kjd8IPq6uoOPvjgVvJXey8g7AEAIAAAtA4OAUGwbNmyT9/F+lPjx48/5ZRTGi188cUXf/jDH268xKv1EQAIJk6cOG/evEYLFy9evKd+n9dee63RBxJs0PSSq2w22/TirIaGhqbfm8lkvNUoAgCNlZWVlZWVbde3LF26dMKECTv8E0855ZQtfBrlhx9++OGHH5oXEABaoyVLlowfP36Hv713795bCMBuVlNT85vf/GarN+vVq9fZZ5/ddPn8+fOnTJmy1W9/5513PGwQAGhdampqtuUzCQYMGNBsAGbNmuUjDdjNvAoIwB4A7HZHH320C6DAHgAAAgDArucQELSM4cOHf//739/qzXJzc5tdfvrppw8aNGhbftCIESNmzZplwBEAaC3y8/O7deu2w9+eTCa38ds3lxAQANqSRYsWPfrooy17n5lMZnc8c3Jyjj322KFDhw4ePPikk05Kp9NmEwGA7bB8+fK29XmKyWTy1FNPHTp06Mknn1xcXLxh4QEHHLC9l0CDAEAbc8IJJ5xwwgmNFvbv318AaIu8Cgh21kEHHWQQsAcA22c3XAi2YMGCU089dbu+5YADDhg0aFDTN4jenNbzAWQgALDdevXqddxxxx133HGDBg3a3hfz9O/fPwiCe++99957793qjQcMGPDkk082XT5hwoSrrrrKRCAAsPsMGjToZz/7Wd++fXf4HkpKSnr27LlixQqDiQBAW1JbW7sza/85c+Y8++yzPiUGAYC2Z+bMmel0enuvrpo7d+6zzz777LPPLly40BgiALDdVq9ePX369Ja6txNPPLG0tHR7v6u+vr6srOzwww/flhvPmzdv4sSJkyZN8iamCADslAULFrTgmc+nnnpqBwIQBME777yz5QDMmzdvw/a+9T4CAO3K22+/ffHFFzddXlZWNnny5EmTJm3uOM+MGTPy8/O362fFYs1ffHPWWWedfvrp234/P/nJT55++mlzhwDATnn33Xc3/u8///nPSZMmTZo0adGiRVv+xkQikUwmW+R3iMVi23VX8XjcxCEAtGGt5BPBli5dunLlyiVLlkyePHny5MnLli0zNQgAdBRDhgzxUk46Gu8FBEEQBNb+CAAAAgBAu+YcAHvS+vXr33777Za6t6OOOurTD2nZPbb9HUNBAGATc+fOHTVqVEvd21NPPXXEEUcYVRAAWpfXX3+96af1Ll68uAV/xKOPPvr88883WlheXm7woVnhzrwPIgBtl5PAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAAtLz/D8xVoBxtQ/geAAAAAElFTkSuQmCC', 'base64');
const HOME_ICON_ADMIN_PATHS = new Set(['/apple-touch-icon-admin.png', '/apple-touch-icon-admin-precomposed.png', '/favicon-admin.ico', '/icon-admin-192.png', '/icon-admin-512.png', '/shop-admin/apple-touch-icon.png', '/shop-admin/apple-touch-icon-precomposed.png', '/shop-admin/favicon.ico', '/shop-admin/icon-192.png', '/shop-admin/icon-512.png']);
function serveHomeIcon(req, res, admin) {
  /* §267 正方形版だけを返す。横長ロゴ(shopIcon)を返すとmanifestのsizesと実寸が違い、iOSがホーム画面追加に使えないことがある。正方形が無い店舗は組み込み正方形を返す */
  for (const key of (admin ? ['shopIconSquareAdmin', 'shopIconSquare', 'shopIcon'] : ['shopIconSquare', 'shopIcon'])) { /* §270 前と同じ店舗ロゴを返す（正方形版は管理画面で自動生成） */
    const url = db.settings && db.settings[key];
    if (typeof url !== 'string' || !/^\/uploads\/[A-Za-z0-9._-]+$/.test(url)) continue;
    const file = path.join(UPLOAD_DIR, path.basename(url));
    let st = null;
    try { st = fs.statSync(file); } catch {}
    if (!st || !st.isFile()) continue;
    const etag = '"' + st.size.toString(16) + '-' + Math.floor(st.mtimeMs).toString(16) + '"';
    const headers = { 'Content-Type': MIME[path.extname(file).toLowerCase()] || 'image/png', 'Cache-Control': 'no-cache', ETag: etag, 'X-Content-Type-Options': 'nosniff', 'Content-Security-Policy': "default-src 'none'; sandbox" };
    if (req.headers['if-none-match'] === etag) { res.writeHead(304, headers); res.end(); return; }
    headers['Content-Length'] = st.size;
    res.writeHead(200, headers);
    if (req.method === 'HEAD') { res.end(); return; }
    fs.createReadStream(file).pipe(res);
    return;
  }
  const fallback = admin ? HOME_ICON_ADMIN_FALLBACK_PNG : HOME_ICON_FALLBACK_PNG;
  const headers = { 'Content-Type': 'image/png', 'Cache-Control': 'no-cache', 'Content-Length': fallback.length };
  res.writeHead(200, headers);
  res.end(req.method === 'HEAD' ? undefined : fallback);
}
function serveManifest(req, res, admin) {
  const baseName = (db.settings && db.settings.shopName && String(db.settings.shopName).trim()) || 'トレカ販売';
  const name = admin ? baseName + '管理' : baseName;
  const body = Buffer.from(JSON.stringify({
    /* §251 id/scopeも分ける。scopeが両方 '/' だとiOSが同じアプリとして扱い、
       お客様用のstart_urlで開いてしまうことがある */
    id: admin ? 'shop-admin' : 'shop', name, short_name: name,
    start_url: admin ? '/shop-admin/?home=admin' : '/', scope: admin ? '/shop-admin/' : '/', display: 'standalone',
    background_color: '#ffffff', theme_color: admin ? '#222222' : '#c8102e',
    icons: admin ? [
      { src: '/shop-admin/icon-512.png?v=270', sizes: '512x512', type: 'image/png', purpose: 'any' },
    ] : [
      { src: '/icon-512.png?v=270', sizes: '512x512', type: 'image/png', purpose: 'any' },
    ],
  }), 'utf8');
  res.writeHead(200, { 'Content-Type': 'application/manifest+json; charset=utf-8', 'Cache-Control': 'no-store', 'Content-Length': body.length });
  res.end(req.method === 'HEAD' ? undefined : body);
}
/* HOME-ICON-END */
const server = http.createServer(async (req, res) => {
  try {
    /* セキュリティヘッダー（買取側と同水準）。全応答に付ける */
    res.setHeader('X-Content-Type-Options', 'nosniff');
    res.setHeader('Referrer-Policy', 'same-origin');
    res.setHeader('X-Frame-Options', 'SAMEORIGIN');
    // send() が gzip 可否を判定できるよう保持する（send の呼び出し元は全てここ経由）
    res._acceptEncoding = req.headers['accept-encoding'] || '';
    emailCaptureOrigin(req);
    const url = new URL(req.url, 'http://localhost');
    const pathname = decodeURIComponent(url.pathname);
    // 支払い期限を過ぎた未払い注文は、APIアクセスのたびに強制キャンセルする
    // （定期チェックと合わせて、外部cronなしで期限を守る）
    if (pathname.startsWith('/api/')) { try { expireUnpaidOrders(); } catch (e) { console.error('未払い注文の期限切れ処理に失敗しました:', e); } }
    if ((req.method === 'GET' || req.method === 'HEAD') && HOME_ICON_PATHS.has(pathname)) return serveHomeIcon(req, res, false);
    if ((req.method === 'GET' || req.method === 'HEAD') && HOME_ICON_ADMIN_PATHS.has(pathname)) return serveHomeIcon(req, res, true);
    if ((req.method === 'GET' || req.method === 'HEAD') && (pathname === '/manifest.json' || pathname === '/manifest.webmanifest')) return serveManifest(req, res, false);
    if ((req.method === 'GET' || req.method === 'HEAD') && (pathname === '/manifest-admin.json' || pathname === '/manifest-admin.webmanifest' || pathname === '/shop-admin/manifest.json' || pathname === '/shop-admin/manifest.webmanifest')) return serveManifest(req, res, true);
    /* 管理画面パス：iOSホーム画面アイコンは #shop-admin を落とすため /shop-admin でも開ける */
    if ((req.method === 'GET' || req.method === 'HEAD') && (pathname === '/shop-admin' || pathname === '/shop-admin/')) return serveIndex(req, res, true);
    for (const r of routes) {
      if (r.method !== req.method) continue;
      const m = r.re.exec(pathname);
      if (m) { const params = {}; r.keys.forEach((k, i) => { params[k] = m[i + 1]; });
        /* メンテナンス停止中（§162）：書き込みはオーナーの管理操作だけ通す。
           スタッフの管理APIは閲覧も含め止める。初回設定（パスワード未設定）は通す */
        if (maintenanceState().enabled && pathname.startsWith('/api/')) {
          const mActor = adminActorOf(req);
          const ownerOk = mActor && mActor.role === 'owner';
          const loginOk = pathname === '/api/admin/login' || pathname === '/api/admin/state'
            || (pathname === '/api/admin/setup' && !db.settings.adminPassHash);
          if (!ownerOk && !loginOk && (req.method !== 'GET' || (mActor && mActor.role === 'staff' && pathname.startsWith('/api/admin/')))) {
            if (mActor) logAdminOperation(mActor, req.method, pathname, 503, 'メンテナンス停止中のため拒否');
            return send(res, 503, { ok: false, maintenance: true, error: maintenanceState().message });
          }
        }
        if (pathname.startsWith('/api/admin/') && pathname !== '/api/admin/login' && pathname !== '/api/admin/setup' && pathname !== '/api/admin/state') {
          const actor = adminActorOf(req);
          if (actor && actor.role === 'staff' && staffForbidden(req.method, pathname, actor)) {
            logAdminOperation(actor, req.method, pathname, 403, 'スタッフ権限外のため拒否');
            return send(res, 403, { ok: false, error: 'この操作はあなたの権限ではできません（オーナーに確認してください）' });
          }
          if (actor && req.method !== 'GET') res.on('finish', () => logAdminOperation(actor, req.method, pathname, res.statusCode, req.adminLogNote || ''));
        }
        await r.handler(req, res, params); return; }
    }
    /* §170 バグ点検：存在しないAPIにSPAのHTMLを200で返すと、画面側が
       成功したように見えて無反応になる。APIはJSONの404で返す */
    if (pathname.startsWith('/api/')) return send(res, 404, { ok: false, error: 'この操作は見つかりませんでした（画面を再読み込みしてください）' });
    if (pathname.startsWith('/uploads/')) {
      return serveUpload(req, res, path.join(UPLOAD_DIR, path.basename(pathname)));
    }
    let rel = pathname === '/' ? 'index.html' : pathname.slice(1);
    const f = path.join(PUBLIC_DIR, rel);
    if ((f === PUBLIC_DIR || f.startsWith(PUBLIC_DIR + path.sep)) && fs.existsSync(f) && fs.statSync(f).isFile()) {
      if (rel === 'index.html') return serveIndex(req, res);
      // index.html 以外の静的ファイル（現状なし）：再検証必須で配信する
      const st = fs.statSync(f);
      const etag = '"' + st.size.toString(16) + '-' + Math.floor(st.mtimeMs).toString(16) + '"';
      const headers = {
        'Content-Type': MIME[path.extname(f).toLowerCase()] || 'application/octet-stream',
        'Cache-Control': 'no-cache',
        'ETag': etag,
      };
      if (ifNoneMatchHits(req.headers['if-none-match'], etag)) { res.writeHead(304, headers); res.end(); return; }
      headers['Content-Length'] = st.size;
      res.writeHead(200, headers);
      if (req.method === 'HEAD') { res.end(); return; }
      fs.createReadStream(f).pipe(res); return;
    }
    // SPA フォールバック
    return serveIndex(req, res);
  } catch (e) {
    try { send(res, (e && e.status) || 500, { ok: false, error: String(e && e.message || e) }); } catch {}
  }
});
/* 未払い注文の自動キャンセル：起動時に期限切れ・売り切れ分を処理し、
   以後は1分ごとの定期チェックで支払い期限切れを処理する */
try { processLotteries(); } catch (e) { console.error('抽選の初期処理に失敗しました:', e); }
try { maybeAutoInventoryClosing(); } catch (e) { console.error('棚卸しの自動記録に失敗しました:', e); } /* §195 年末の自動記録（未確認） */
try { expireUnpaidOrders(); cancelUnfulfillableUnpaidOrders(null); } catch (e) { console.error('未払い注文の自動キャンセル初期処理に失敗しました:', e); }
const unpaidOrderTimer = setInterval(() => {
  try { expireUnpaidOrders(); } catch (e) { console.error('未払い注文の期限切れ処理に失敗しました:', e); }
  try { processLotteries(); } catch (e) { console.error('抽選の定期処理に失敗しました:', e); }
  try { maybeAutoInventoryClosing(); } catch (e) { console.error('棚卸しの自動記録に失敗しました:', e); }
}, 60 * 1000);
if (unpaidOrderTimer.unref) unpaidOrderTimer.unref();
server.listen(PORT, () => console.log(`ec site listening on ${PORT}, data: ${DATA_DIR}, payment: ${onlinePaymentEnabled() ? paymentProvider() : 'order-only mode'}`));
process.on('SIGTERM', () => { try { saveNow(); } catch {} process.exit(0); });
