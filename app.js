/* 校正ビューア — A5版の教科書（PDF）に「誤り・日本語・説明不足」の印を付けるオフライン用ビューア
   （校閲ビューアと同じ作り。保存領域・端末の保存名は別にしてあるので、同じ端末で両方使える） */
(function () {
'use strict';

var APP_NAME = '校正ビューア';
var APP_VERSION = '1.0.0';
var DB_NAME = 'kosei-viewer';
var CACHE_PREFIX = 'kosei-';
var LS = 'ksv.';               // localStorage の名前の頭
var INDEX_VER = 3;             // 索引（ノンブル・柱・見出し・本文）の作り方の版。変えたら作り直しになる
var CATS = {
  err:  { label: '誤り',     badge: '誤', color: '#d92d20',
          phrases: ['数式', '符号', '数値・計算', '式番号・参照', '図・表', '用語', '誤字', '問題と解答が合わない'] },
  jp:   { label: '日本語',   badge: '日', color: '#1667d9',
          phrases: ['言い回しが不自然', '誤字・脱字', '用語が不統一', '長い・くどい', '係り受けが分かりにくい', '文体が混ざっている', '読点の位置'] },
  more: { label: '説明不足', badge: '足', color: '#12833b',
          phrases: ['導出が飛んでいる', '計算の途中がほしい', '記号の定義がない', '用語の説明がない', '直感的な説明がほしい', '図・例がほしい', '前提が分からない'] }
};
var CAT_KEYS = ['err', 'jp', 'more'];
var SHAPE_LABEL = { rect: '四角', ink: '手書き', pin: '点', page: 'ページ全体' };
var PAD = 8;            // ページのまわりの余白（px）
var MAXPX = 9e6;        // 1 枚のキャンバスの上限（iOS の制限より十分小さく）
var CACHE_MAX = 5;      // 描いたページを覚えておく枚数

function $(id) { return document.getElementById(id); }
function clamp(v, a, b) { return Math.min(b, Math.max(a, v)); }
function esc(s) {
  return String(s == null ? '' : s).replace(/[&<>"']/g, function (c) {
    return { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c];
  });
}
function uid() { return Date.now().toString(36) + Math.random().toString(36).slice(2, 8); }
function clone(o) { return JSON.parse(JSON.stringify(o)); }
function r4(v) { return Math.round(v * 10000) / 10000; }
function pad2(n) { return (n < 10 ? '0' : '') + n; }

/* ---------- 設定 ---------- */
var settings = { fingerDraw: true, memoOnAdd: false, safeFont: false, shape: 'rect', panel: false,
                 lastDoc: null, changed: 0, exported: 0, readyToast: '' };
try {
  var saved = JSON.parse(localStorage.getItem(LS + 'settings') || '{}');
  for (var k in saved) { if (Object.prototype.hasOwnProperty.call(settings, k)) settings[k] = saved[k]; }
} catch (e) { /* 既定値のまま */ }
function saveSettings() { try { localStorage.setItem(LS + 'settings', JSON.stringify(settings)); } catch (e) { /* 容量不足など */ } }

/* ---------- IndexedDB ---------- */
var DB = (function () {
  var p = null;
  function open() {
    if (!p) {
      p = new Promise(function (res, rej) {
        var r;
        try { r = indexedDB.open(DB_NAME, 1); } catch (e) { rej(e); return; }
        r.onupgradeneeded = function () {
          var d = r.result;
          if (!d.objectStoreNames.contains('docs')) d.createObjectStore('docs', { keyPath: 'id' });
          if (!d.objectStoreNames.contains('files')) d.createObjectStore('files');
          if (!d.objectStoreNames.contains('marks')) d.createObjectStore('marks', { keyPath: 'id' });
          if (!d.objectStoreNames.contains('index')) d.createObjectStore('index', { keyPath: 'id' });   // 文書ごとの索引
        };
        r.onsuccess = function () { res(r.result); };
        r.onerror = function () { rej(r.error || new Error('保存領域を開けません')); };
        r.onblocked = function () { rej(new Error('保存領域が別の画面で使用中です')); };
      });
    }
    return p;
  }
  function run(store, mode, fn) {
    return open().then(function (d) {
      return new Promise(function (res, rej) {
        var t = d.transaction(store, mode), s = t.objectStore(store), rq;
        try { rq = fn(s); } catch (e) { rej(e); return; }
        t.oncomplete = function () { res(rq ? rq.result : undefined); };
        t.onerror = function () { rej(t.error || new Error('保存に失敗しました')); };
        t.onabort = function () { rej(t.error || new Error('保存に失敗しました（容量不足の可能性）')); };
      });
    });
  }
  return {
    get: function (s, key) { return run(s, 'readonly', function (o) { return o.get(key); }); },
    all: function (s) { return run(s, 'readonly', function (o) { return o.getAll(); }); },
    keys: function (s) { return run(s, 'readonly', function (o) { return o.getAllKeys(); }); },
    put: function (s, v, key) { return run(s, 'readwrite', function (o) { return key === undefined ? o.put(v) : o.put(v, key); }); },
    del: function (s, key) { return run(s, 'readwrite', function (o) { return o.delete(key); }); }
  };
})();

/* ---------- 状態 ---------- */
var S = {
  docs: [], marks: [], doc: null, pdf: null, pages: new Map(), textCache: new Map(),
  pageNo: 1, pageCount: 0, vp: null, fit: 1, zoom: 1, panX: 0, panY: 0, cssW: 0, cssH: 0,
  mode: 'view', sel: null, undo: [], seq: 0, cache: new Map(), mounted: null, tasks: {},
  seen: new Set(), listScope: 'page', listCat: 'all', sheetBefore: null, serverFiles: null,
  docSeq: 0, ix: null, hl: null, curMeta: null, searchQ: '', searchHits: null
};
var app = $('app'), stage = $('stage'), pageEl = $('page'), cvwrap = $('cvwrap'), overlay = $('overlay'),
    ink = $('ink'), pagetags = $('pagetags'), sheet = $('sheet');
var SVGNS = 'http://www.w3.org/2000/svg';

/* ---------- 小さな部品：通知・確認・処理中 ---------- */
var toastTimer = 0;
function toast(text, actions, ms) {
  $('toastText').textContent = text;
  var box = $('toastBtns');
  box.innerHTML = '';
  (actions || []).forEach(function (a) {
    var b = document.createElement('button');
    b.type = 'button';
    b.textContent = a.label;
    b.addEventListener('click', function () { hideToast(); a.fn(); });
    box.appendChild(b);
  });
  $('toast').style.bottom = (($('toolbar').offsetHeight || 0) + 14) + 'px';
  $('toast').hidden = false;
  clearTimeout(toastTimer);
  toastTimer = setTimeout(hideToast, ms || (actions && actions.length ? 5000 : 2600));
}
function hideToast() { $('toast').hidden = true; clearTimeout(toastTimer); }

function ask(text, okLabel) {
  return new Promise(function (res) {
    $('askText').textContent = text;
    $('askOk').textContent = okLabel || '実行';
    $('ovAsk').hidden = false;
    function done(v) {
      $('ovAsk').hidden = true;
      $('askOk').removeEventListener('click', yes);
      $('askCancel').removeEventListener('click', no);
      res(v);
    }
    function yes() { done(true); }
    function no() { done(false); }
    $('askOk').addEventListener('click', yes);
    $('askCancel').addEventListener('click', no);
  });
}
function busy(text) {
  if (text === false) { $('busy').hidden = true; return; }
  $('busyText').textContent = text;
  $('busy').hidden = false;
}
var loadingTimer = 0;
function showLoadingSoon(text) {
  clearTimeout(loadingTimer);
  loadingTimer = setTimeout(function () { $('loadingText').textContent = text || '読み込み中…'; $('loading').hidden = false; }, 280);
}
function hideLoading() { clearTimeout(loadingTimer); $('loading').hidden = true; }
function openOv(id) { $(id).hidden = false; }
function closeOv(id) { $(id).hidden = true; }
function anyOverlayOpen() {
  var ids = ['ovLib', 'ovJump', 'ovSearch', 'ovExport', 'ovMenu', 'ovAsk', 'busy'];
  for (var i = 0; i < ids.length; i++) { if (!$(ids[i]).hidden) return true; }
  return false;
}

/* ---------- pdf.js ---------- */
function pdfReady() { return typeof window.pdfjsLib !== 'undefined'; }
/* 部品の場所は「このページから見た完全な URL」で渡す。cmaps と standard_fonts は描画係（worker）が自分で取りに行くので、
   'lib/cmaps/' のような相対の書き方だと worker の場所（lib/）から数えられて lib/lib/cmaps/ を探してしまう */
var LIB = new URL('lib/', document.baseURI).href;
if (pdfReady()) { pdfjsLib.GlobalWorkerOptions.workerSrc = LIB + 'pdf.worker.min.js'; }
function loadPdf(buf) {
  return pdfjsLib.getDocument({
    data: new Uint8Array(buf),
    cMapUrl: LIB + 'cmaps/', cMapPacked: true,
    standardFontDataUrl: LIB + 'standard_fonts/',
    isEvalSupported: false,
    disableFontFace: !!settings.safeFont
  }).promise;
}
function readFile(file) {
  if (file.arrayBuffer) return file.arrayBuffer();
  return new Promise(function (res, rej) {
    var fr = new FileReader();
    fr.onload = function () { res(fr.result); };
    fr.onerror = function () { rej(fr.error); };
    fr.readAsArrayBuffer(file);
  });
}
function getPage(n) {
  if (!S.pages.has(n)) S.pages.set(n, S.pdf.getPage(n));
  return S.pages.get(n);
}

/* ---------- 文書の取り込み・開く・消す ---------- */
async function importBuffer(name, buf) {
  var pdf = await loadPdf(buf.slice(0));
  var fp = (pdf.fingerprints && pdf.fingerprints[0]) || pdf.fingerprint || 'nofp';
  var pages = pdf.numPages;
  try { await pdf.destroy(); } catch (e) { /* 無視 */ }
  var id = fp + '-' + buf.byteLength.toString(36) + '-' + pages;
  var meta = S.docs.filter(function (d) { return d.id === id; })[0];
  var isNew = !meta;
  if (isNew) meta = { id: id, name: name, pages: pages, size: buf.byteLength, added: Date.now(), last: 1, seen: [] };
  meta.name = name; meta.pages = pages; meta.size = buf.byteLength;
  await DB.put('files', buf, id);
  await DB.put('docs', meta);
  if (isNew) S.docs.push(meta);
  return meta;
}
async function importFiles(fileList) {
  var files = Array.prototype.slice.call(fileList || []);
  if (!files.length) return;
  if (!pdfReady()) { toast('PDF を読む部品を読み込めませんでした。通信できる場所で開き直してください'); return; }
  var ok = 0, ng = [], first = null;
  for (var i = 0; i < files.length; i++) {
    var f = files[i];
    busy('取り込み中 ' + (i + 1) + ' / ' + files.length + '\n' + f.name);
    try {
      var buf = await readFile(f);
      var meta = await importBuffer(f.name, buf);
      if (!first) first = meta;
      ok++;
    } catch (e) {
      console.error(e);
      ng.push(f.name + (e && e.name === 'PasswordException' ? '（パスワード付き）' : ''));
    }
  }
  busy(false);
  renderLibrary();
  updateOfflineChip();
  if (ng.length) toast('取り込めなかった PDF：' + ng.join('、'), null, 6000);
  else toast(ok + ' 本の PDF を取り込みました');
  if (first && !S.doc) { closeOv('ovLib'); await openDoc(first.id); }
}
async function openDoc(id) {
  var meta = S.docs.filter(function (d) { return d.id === id; })[0];
  if (!meta) return;
  flushSheet(true);
  saveDocNow();
  var buf;
  try { buf = await DB.get('files', id); } catch (e) { buf = null; }
  if (!buf) { toast('この文書の PDF が端末にありません。「PDF を追加」で入れ直してください', null, 5000); return; }
  showLoadingSoon('PDF を開いています…');
  cancelTask('main'); cancelTask('pre');
  S.docSeq++;                       // 作りかけの索引を止める
  S.ix = null; S.hl = null; S.searchHits = null; S.curMeta = null;
  if (S.pdf) { try { await S.pdf.destroy(); } catch (e) { /* 無視 */ } }
  clearCache();
  S.pdf = null; S.pages = new Map(); S.textCache = new Map();
  try {
    S.pdf = await loadPdf(buf);
  } catch (e) {
    hideLoading();
    console.error(e);
    toast('この PDF を開けませんでした', null, 5000);
    return;
  }
  S.doc = meta;
  S.pageCount = S.pdf.numPages;
  S.seen = new Set(meta.seen || []);
  S.undo = [];
  settings.lastDoc = id; saveSettings();
  app.classList.remove('noDoc');
  $('docName').textContent = meta.name.replace(/\.pdf$/i, '');
  $('docSub').textContent = '';
  await showPage(clamp(meta.last || 1, 1, S.pageCount));
  ensureIndex(S.docSeq);
}
function closeDoc() {
  cancelTask('main'); cancelTask('pre');
  S.docSeq++;
  S.ix = null; S.hl = null; S.searchHits = null; S.curMeta = null;
  if (S.pdf) { try { S.pdf.destroy(); } catch (e) { /* 無視 */ } }
  clearCache();
  S.pdf = null; S.doc = null; S.vp = null; S.pageCount = 0; S.pages = new Map();
  app.classList.add('noDoc');
  $('docName').textContent = APP_NAME;
  $('docSub').textContent = '';
  stage.style.height = '';
  closeSheet();
}
async function deleteDoc(id) {
  var meta = S.docs.filter(function (d) { return d.id === id; })[0];
  if (!meta) return;
  var n = S.marks.filter(function (m) { return m.doc === id; }).length;
  var yes = await ask('「' + meta.name + '」をこの端末から消しますか？\n付けた印（' + n + ' 件）は残り、書き出しにも入ります。同じ PDF を入れ直すと元どおり表示されます。', '消す');
  if (!yes) return;
  if (S.doc && S.doc.id === id) closeDoc();
  try { await DB.del('files', id); await DB.del('docs', id); await DB.del('index', id); } catch (e) { console.error(e); }
  S.docs = S.docs.filter(function (d) { return d.id !== id; });
  renderLibrary(); updateOfflineChip();
}

/* ---------- 文書の状態を保存（最後に見たページ・見たページ） ---------- */
var docTimer = 0;
function saveDocSoon() { clearTimeout(docTimer); docTimer = setTimeout(saveDocNow, 900); }
function saveDocNow() {
  clearTimeout(docTimer);
  if (!S.doc) return;
  S.doc.seen = Array.from(S.seen).sort(function (a, b) { return a - b; });
  S.doc.last = S.pageNo;
  DB.put('docs', S.doc).catch(function (e) { console.error(e); });
}
var seenTimer = 0;
function scheduleSeen(n, seq) {
  clearTimeout(seenTimer);
  seenTimer = setTimeout(function () {
    if (seq !== S.seq || !S.doc) return;
    if (!S.seen.has(n)) { S.seen.add(n); saveDocSoon(); }
  }, 1200);
}

/* ---------- 配置と描画 ---------- */
function isPortrait() { return window.matchMedia('(orientation: portrait)').matches; }
function dpr() { return Math.min(window.devicePixelRatio || 1, 3); }
function scaleFor(w, h, zoom) {
  var fit = Math.min((stage.clientWidth - 2 * PAD) / w, (stage.clientHeight - 2 * PAD) / h);
  if (!(fit > 0)) fit = 0.1;
  var sc = fit * zoom * dpr();
  var px = w * sc * h * sc;
  if (px > MAXPX) sc *= Math.sqrt(MAXPX / px);
  return Math.max(sc, 0.05);
}
function layout() {
  if (!S.vp) return;
  // 縦長の A5 ページは画面いっぱいに出す（一覧は「一覧」ボタンで右から重ねて出す。横向きでは右に並べる）
  var sw = stage.clientWidth, sh = stage.clientHeight;
  var fit = Math.min((sw - 2 * PAD) / S.vp.w, (sh - 2 * PAD) / S.vp.h);
  if (!(fit > 0)) fit = 0.1;
  S.fit = fit;
  var w = S.vp.w * fit * S.zoom, h = S.vp.h * fit * S.zoom;
  var x = w <= sw - 2 * PAD + 0.5 ? (sw - w) / 2 : clamp(S.panX, sw - w - PAD, PAD);
  var y = h <= sh - 2 * PAD + 0.5 ? (sh - h) / 2 : clamp(S.panY, sh - h - PAD, PAD);
  S.panX = x; S.panY = y; S.cssW = w; S.cssH = h;
  pageEl.style.width = w + 'px';
  pageEl.style.height = h + 'px';
  pageEl.style.transform = 'translate(' + x + 'px,' + y + 'px)';
  $('btnFit').hidden = !(S.zoom > 1.01);
}
function freeCanvas(c) { if (c) { c.width = 0; c.height = 0; } }
function clearCache() {
  S.cache.forEach(function (c) { freeCanvas(c); });
  S.cache = new Map();
  S.mounted = null;
  while (cvwrap.firstChild) cvwrap.removeChild(cvwrap.firstChild);
}
function cachePut(key, c) {
  S.cache.set(key, c);
  while (S.cache.size > CACHE_MAX) {
    var victim = null;
    S.cache.forEach(function (v, kk) { if (victim === null && v !== S.mounted && kk !== key) victim = kk; });
    if (victim === null) break;
    freeCanvas(S.cache.get(victim));
    S.cache.delete(victim);
  }
}
function cachedForPage(n) {
  var hit = null;
  S.cache.forEach(function (v, kk) { if (kk.split('@')[0] === String(n)) hit = v; });
  return hit;
}
function mount(c) {
  if (S.mounted === c && c.parentNode === cvwrap) return;
  while (cvwrap.firstChild) cvwrap.removeChild(cvwrap.firstChild);
  cvwrap.appendChild(c);
  S.mounted = c;
}
/* 拡大して描いた大きな絵は、いま表示している 1 枚だけ残す（iPad のメモリを使い切らないため） */
function dropZoomed() {
  var drop = [];
  S.cache.forEach(function (v, kk) { if (v.kvZoomed && v !== S.mounted) drop.push(kk); });
  drop.forEach(function (kk) { freeCanvas(S.cache.get(kk)); S.cache.delete(kk); });
}
function cancelTask(kind) {
  var t = S.tasks[kind];
  if (t) { try { t.cancel(); } catch (e) { /* 無視 */ } }
  S.tasks[kind] = null;
}
async function renderCanvas(n, sc, kind) {
  var page = await getPage(n);
  var vp = page.getViewport({ scale: sc });
  var c = document.createElement('canvas');
  c.width = Math.max(1, Math.round(vp.width));
  c.height = Math.max(1, Math.round(vp.height));
  c.kvZoomed = kind === 'main' && S.zoom > 1.01;
  var ctx = c.getContext('2d', { alpha: false });
  var task = page.render({ canvasContext: ctx, viewport: vp });
  S.tasks[kind] = task;
  try {
    await task.promise;
  } catch (e) {
    freeCanvas(c);
    if (e && e.name === 'RenderingCancelledException') return null;
    throw e;
  } finally {
    if (S.tasks[kind] === task) S.tasks[kind] = null;
  }
  cachePut(n + '@' + sc.toFixed(3), c);
  return c;
}
async function paint(seq) {
  var n = S.pageNo;
  var sc = scaleFor(S.vp.w, S.vp.h, S.zoom);
  var key = n + '@' + sc.toFixed(3);
  var c = S.cache.get(key);
  if (c) { S.cache.delete(key); S.cache.set(key, c); mount(c); dropZoomed(); hideLoading(); return; }
  var alt = cachedForPage(n);
  if (alt) mount(alt);
  else { while (cvwrap.firstChild) cvwrap.removeChild(cvwrap.firstChild); S.mounted = null; showLoadingSoon(); }
  cancelTask('main');
  try {
    c = await renderCanvas(n, sc, 'main');
  } catch (e) {
    console.error(e);
    hideLoading();
    if (seq === S.seq) toast('このページを描けませんでした。メニューの「文字が化けるときの描画」を試してください', null, 5000);
    return;
  }
  if (!c) return;
  if (S.pageNo === n && S.pdf) { mount(c); dropZoomed(); hideLoading(); }
}
async function prerender(seq) {
  var around = [S.pageNo + 1, S.pageNo - 1];
  for (var i = 0; i < around.length; i++) {
    var n = around[i];
    if (seq !== S.seq || !S.pdf) return;
    if (n < 1 || n > S.pageCount) continue;
    try {
      var page = await getPage(n);
      var v = page.getViewport({ scale: 1 });
      var sc = scaleFor(v.width, v.height, 1);
      if (S.cache.has(n + '@' + sc.toFixed(3))) continue;
      if (seq !== S.seq) return;
      await renderCanvas(n, sc, 'pre');
    } catch (e) { /* 先読みの失敗は無視 */ }
  }
}
var repaintTimer = 0;
function repaintSoon() {
  clearTimeout(repaintTimer);
  repaintTimer = setTimeout(function () { if (S.pdf && S.vp) paint(S.seq); }, 200);
}
async function showPage(n) {
  if (!S.pdf) return;
  n = clamp(Math.round(n) || 1, 1, S.pageCount);
  flushSheet(true);
  if (S.hl && S.hl.p !== n) S.hl = null;          // 検索で見つけた箇所の印は、そのページを離れたら消す
  S.pageNo = n; S.sel = null; S.zoom = 1; S.panX = 0; S.panY = 0;
  var seq = ++S.seq;
  cancelTask('pre');
  var page;
  try { page = await getPage(n); } catch (e) { console.error(e); hideLoading(); toast('このページを開けませんでした'); return; }
  if (seq !== S.seq) return;
  var v = page.getViewport({ scale: 1 });
  S.vp = { w: v.width, h: v.height };
  layout();
  updateChrome();
  renderMarks();
  renderHighlight();
  renderList();
  updateSub(n, seq);
  await paint(seq);
  if (seq !== S.seq) return;
  saveDocSoon();
  scheduleSeen(n, seq);
  releaseFarPages(n);
  setTimeout(function () { if (seq === S.seq) prerender(seq); }, 120);
}
/* 離れたページが抱えている図やフォントを手放す（長く読み進めてもメモリが増え続けないように） */
function releaseFarPages(n) {
  var far = [];
  S.pages.forEach(function (p, key) { if (Math.abs(key - n) > 2) far.push(key); });
  far.forEach(function (key) {
    var p = S.pages.get(key);
    S.pages.delete(key);
    S.textCache.delete(key);
    p.then(function (page) { try { page.cleanup(); } catch (e) { /* 描画中なら次の機会に */ } }).catch(function () { /* 無視 */ });
  });
}
function nextPage() { if (S.pdf && S.pageNo < S.pageCount) showPage(S.pageNo + 1); }
function prevPage() { if (S.pdf && S.pageNo > 1) showPage(S.pageNo - 1); }
function zoomAt(z, cx, cy) {
  if (!S.vp) return;
  var sr = stage.getBoundingClientRect();
  var fx = (cx - sr.left - S.panX) / S.cssW, fy = (cy - sr.top - S.panY) / S.cssH;
  S.zoom = clamp(z, 1, 6);
  var w = S.vp.w * S.fit * S.zoom, h = S.vp.h * S.fit * S.zoom;
  S.panX = (cx - sr.left) - fx * w;
  S.panY = (cy - sr.top) - fy * h;
  layout();
}

/* ---------- 上下の帯の表示 ---------- */
function docMarks() { return S.doc ? S.marks.filter(function (m) { return m.doc === S.doc.id; }) : []; }
function pageMarks(n) { return docMarks().filter(function (m) { return m.page === n; }); }
function updateChrome() {
  if (S.doc) $('btnPage').textContent = S.pageNo + ' / ' + S.pageCount;
  $('btnPrev').disabled = !S.pdf || S.pageNo <= 1;
  $('btnNext').disabled = !S.pdf || S.pageNo >= S.pageCount;
  $('cntAll').textContent = docMarks().length;
  $('expDot').hidden = !(S.marks.length && settings.changed > settings.exported);
  ['view', 'err', 'jp', 'more'].forEach(function (m) { app.classList.toggle('mode-' + m, S.mode === m); });
  var tools = document.querySelectorAll('#tools .tool');
  for (var i = 0; i < tools.length; i++) tools[i].classList.toggle('on', tools[i].getAttribute('data-mode') === S.mode);
  $('lblShape').textContent = SHAPE_LABEL[settings.shape];
  $('icShape').innerHTML = settings.shape === 'ink'
    ? '<path d="M3 16c3-9 5 5 8-3s4 4 9-4"/>'
    : '<rect x="4" y="6" width="16" height="12" rx="1.5"/>';
  $('btnWhole').disabled = S.mode === 'view';
  app.classList.toggle('panelOpen', !!settings.panel);
}
function setMode(m) {
  S.mode = m;
  updateChrome();
}

/* ---------- 印を描く ---------- */
function posWord(m) {
  if (m.shape === 'page') return 'ページ全体';
  var cx = m.x + (m.w || 0) / 2, cy = m.y + (m.h || 0) / 2;
  var col = cx < 1 / 3 ? '左' : (cx < 2 / 3 ? '' : '右');
  var row = cy < 1 / 3 ? '上' : (cy < 2 / 3 ? '' : '下');
  return (col + row) || '中央';
}
function inkPath(pts) {
  var d = '';
  for (var i = 0; i + 1 < pts.length; i += 2) d += (i ? 'L' : 'M') + pts[i] + ' ' + pts[i + 1];
  return d;
}
function el(tag, cls, text) {
  var e = document.createElement(tag);
  if (cls) e.className = cls;
  if (text != null) e.textContent = text;
  return e;
}
function renderMarks() {
  var old = overlay.querySelectorAll('.mk');
  for (var i = 0; i < old.length; i++) old[i].parentNode.removeChild(old[i]);
  while (ink.firstChild) ink.removeChild(ink.firstChild);
  if (!S.doc) return;
  var ms = pageMarks(S.pageNo).slice().sort(function (a, b) { return (b.w || 0) * (b.h || 0) - (a.w || 0) * (a.h || 0); });
  ms.forEach(function (m) {
    var cat = CATS[m.cat] || CATS.err;
    var sel = m.id === S.sel ? ' sel' : '';
    var node;
    if (m.shape === 'rect') {
      node = el('div', 'mk mk-rect cat-' + m.cat + sel);
      node.style.left = (m.x * 100) + '%'; node.style.top = (m.y * 100) + '%';
      node.style.width = (m.w * 100) + '%'; node.style.height = (m.h * 100) + '%';
      node.appendChild(el('span', 'bd', cat.badge));
    } else if (m.shape === 'pin') {
      node = el('div', 'mk mk-pin cat-' + m.cat + sel);
      node.style.left = (m.x * 100) + '%'; node.style.top = (m.y * 100) + '%';
      node.appendChild(el('span', 'bd', cat.badge));
    } else if (m.shape === 'ink') {
      var d = inkPath(m.pts || []);
      var vis = document.createElementNS(SVGNS, 'path');
      vis.setAttribute('d', d); vis.setAttribute('class', 'vis' + sel); vis.setAttribute('stroke', cat.color);
      ink.appendChild(vis);
      var hit = document.createElementNS(SVGNS, 'path');
      hit.setAttribute('d', d); hit.setAttribute('class', 'hit'); hit.setAttribute('data-mark', m.id);
      ink.appendChild(hit);
      node = el('div', 'mk mk-badge cat-' + m.cat + sel, cat.badge);
      node.style.left = (m.x * 100) + '%'; node.style.top = (m.y * 100) + '%';
    } else {
      node = el('div', 'mk mk-page cat-' + m.cat + sel, cat.badge + ' 全体');
    }
    node.setAttribute('data-mark', m.id);
    if (m.note) node.appendChild(el('i', 'nt'));
    if (m.shape === 'page') pagetags.appendChild(node); else overlay.appendChild(node);
  });
}
var previewEl = null, previewPath = null;
function clearPreview() {
  if (previewEl && previewEl.parentNode) previewEl.parentNode.removeChild(previewEl);
  if (previewPath && previewPath.parentNode) previewPath.parentNode.removeChild(previewPath);
  previewEl = null; previewPath = null;
}
function drawPreview(g) {
  if (settings.shape === 'ink') {
    if (!previewPath) {
      previewPath = document.createElementNS(SVGNS, 'path');
      previewPath.setAttribute('class', 'vis');
      previewPath.setAttribute('stroke', CATS[S.mode].color);
      ink.appendChild(previewPath);
    }
    var flat = [];
    g.pts.forEach(function (p) { flat.push(r4(p.x), r4(p.y)); });
    previewPath.setAttribute('d', inkPath(flat));
  } else {
    if (!previewEl) { previewEl = el('div', 'mk mk-rect preview cat-' + S.mode); overlay.appendChild(previewEl); }
    var a = g.pts[0], b = g.cur;
    previewEl.style.left = (Math.min(a.x, b.x) * 100) + '%';
    previewEl.style.top = (Math.min(a.y, b.y) * 100) + '%';
    previewEl.style.width = (Math.abs(a.x - b.x) * 100) + '%';
    previewEl.style.height = (Math.abs(a.y - b.y) * 100) + '%';
  }
}

/* ---------- 印のデータ操作 ---------- */
var backupTimer = 0;
function touched() {
  settings.changed = Date.now(); saveSettings();
  clearTimeout(backupTimer);
  backupTimer = setTimeout(function () {
    try { localStorage.setItem(LS + 'marksBackup', JSON.stringify(S.marks)); } catch (e) { /* 容量不足は無視（本体は IndexedDB） */ }
  }, 600);
}
function refresh() { renderMarks(); renderList(); updateChrome(); }
function persist(m) { DB.put('marks', m).catch(function (e) { console.error(e); toast('印を保存できませんでした。空き容量を確認してください', null, 6000); }); }
function pushUndo(u) { S.undo.push(u); if (S.undo.length > 60) S.undo.shift(); }
function findMark(id) { return S.marks.filter(function (m) { return m.id === id; })[0] || null; }
function addMark(m, noUndo) {
  S.marks.push(m);
  persist(m);
  if (!noUndo) pushUndo({ t: 'add', m: clone(m) });
  touched();
}
function removeMark(id, noUndo) {
  var m = findMark(id);
  if (!m) return null;
  S.marks = S.marks.filter(function (x) { return x.id !== id; });
  DB.del('marks', id).catch(function (e) { console.error(e); });
  if (!noUndo) pushUndo({ t: 'del', m: clone(m) });
  if (S.sel === id) S.sel = null;
  touched();
  return m;
}
function replaceMark(m) {
  S.marks = S.marks.map(function (x) { return x.id === m.id ? m : x; });
  persist(m);
  touched();
}
function undo() {
  flushSheet(true);
  var u = S.undo.pop();
  if (!u) { toast('取り消す操作はありません'); return; }
  var m = u.t === 'upd' ? u.before : u.m;
  if (u.t === 'add') removeMark(m.id, true);
  else if (u.t === 'del') addMark(m, true);
  else replaceMark(clone(m));
  var word = u.t === 'add' ? '印を取り消しました' : (u.t === 'del' ? '消した印を戻しました' : '変更を元に戻しました');
  if (S.doc && m.doc === S.doc.id && m.page !== S.pageNo) { showPage(m.page); toast('p.' + m.page + ' の' + word); }
  else { S.sel = null; refresh(); toast(word); }
}
function createMark(shape, geo) {
  if (!S.doc || S.mode === 'view') return null;
  var now = Date.now();
  var m = { id: uid(), doc: S.doc.id, docName: S.doc.name, page: S.pageNo, cat: S.mode, shape: shape,
            x: r4(geo.x), y: r4(geo.y), w: r4(geo.w || 0), h: r4(geo.h || 0), note: '', text: '', title: '',
            created: now, updated: now };
  if (geo.pts) m.pts = geo.pts;
  addMark(m);
  S.sel = m.id;
  refresh();
  attachContext(m);
  if (settings.memoOnAdd) openMark(m.id, true);
  else toast('「' + CATS[m.cat].label + '」の印を付けました', [
    { label: 'メモを書く', fn: function () { openMark(m.id, true); } },
    { label: '取消', fn: undo }
  ], 4200);
  return m;
}

/* ---------- ページの文字：印の下の文字・ノンブル（本のページ番号）・柱・見出し ---------- */
/* 文字の位置はページを 1 とした割合（左上が 0,0）。1 つの文字片（item）は同じ書体の続きの文字 */
async function extractItems(page) {
  var tc = await page.getTextContent();
  var v = page.getViewport({ scale: 1 });
  var out = [];
  tc.items.forEach(function (it) {
    if (!it.str || !it.str.trim()) return;
    // 数式用の文字（𝑥 など）は普通の文字に直し、私用領域などに割り当てられた無関係の文字は捨てる
    var str = (it.str.normalize ? it.str.normalize('NFKC') : it.str).replace(/[඀-෿-]/g, '');
    if (!str.trim()) return;
    var tr = it.transform;
    var fh = Math.hypot(tr[2], tr[3]) || it.height || 0;
    var p0 = v.convertToViewportPoint(tr[4], tr[5]);
    var p1 = v.convertToViewportPoint(tr[4] + (it.width || 0), tr[5] + fh);
    out.push({ s: str,
               x0: Math.min(p0[0], p1[0]) / v.width, x1: Math.max(p0[0], p1[0]) / v.width,
               y0: Math.min(p0[1], p1[1]) / v.height, y1: Math.max(p0[1], p1[1]) / v.height });
  });
  return out;
}
async function pageItems(n) {
  if (S.textCache.has(n)) return S.textCache.get(n);
  var page = await getPage(n);
  var out = await extractItems(page);
  S.textCache.set(n, out);
  return out;
}
/* 文字片を行にまとめ、上の行から・左から並べる（添字・上付きは同じ行に入る） */
function readingLines(items) {
  var its = items.slice().sort(function (a, b) { return (a.y0 + a.y1) - (b.y0 + b.y1); });
  var lines = [];
  its.forEach(function (it) {
    var yc = (it.y0 + it.y1) / 2, h = it.y1 - it.y0;
    var line = lines.length ? lines[lines.length - 1] : null;
    if (line && Math.abs(yc - line.yc) < Math.max(h, line.h) * 0.6) line.items.push(it);
    else lines.push({ yc: yc, h: h, items: [it] });
  });
  lines.forEach(function (ln) { ln.items.sort(function (a, b) { return a.x0 - b.x0; }); });
  return lines;
}
function lineText(ln) {
  var s = '', prev = null;
  ln.items.forEach(function (it) {
    if (prev && it.x0 - prev.x1 > ln.h * 0.35) s += ' ';
    s += it.s;
    prev = it;
  });
  return s.replace(/\s+/g, ' ').trim();
}
/* 行をつなぐ。sep を省くと本文向け（日本語は改行をそのまま詰め、英数字どうしの間だけ空白を入れる） */
function joinItems(items, sep) {
  var ls = readingLines(items).map(lineText).filter(function (s) { return s; });
  if (sep != null) return ls.join(sep);
  var out = '';
  ls.forEach(function (s) {
    if (out && /[A-Za-z0-9.,;:)]$/.test(out) && /^[A-Za-z0-9(]/.test(s)) out += ' ';
    out += s;
  });
  return out;
}
/* 柱（ページ上端の見出し）とノンブル（ページ番号）。ノンブルは上の外側か下の中央にある数字 */
function pageMeta(items) {
  var top = items.filter(function (i) { return i.y1 < 0.085; }).sort(function (a, b) { return a.x0 - b.x0; });
  var bottom = items.filter(function (i) { return i.y0 > 0.92; }).sort(function (a, b) { return a.x0 - b.x0; });
  function isNum(s) { return /^\s*(\d{1,4}|[ivxlcdm]{1,7})\s*$/i.test(s); }
  function outer(i) { return i.x0 < 0.2 || i.x1 > 0.8; }
  function center(i) { return Math.abs((i.x0 + i.x1) / 2 - 0.5) < 0.05; }
  // 上は外側の端の数字だけ（柱の「1.4 1 次関数」の 1 を拾わない）、下は中央か端の数字
  var cands = top.filter(function (i) { return isNum(i.s) && outer(i); })
    .concat(bottom.filter(function (i) { return isNum(i.s) && (outer(i) || center(i)); }));
  cands.sort(function (a, b) { return Math.max(b.x1 - 0.5, 0.5 - b.x0) - Math.max(a.x1 - 0.5, 0.5 - a.x0); });
  var num = cands.length ? cands[0] : null;
  var head = tidyHead(joinItems(top.filter(function (i) { return i !== num; }), ' ')).slice(0, 80);
  return { pp: num ? num.s.trim() : '', head: head };
}
function tidyHead(t) {
  return t.replace(/第\s*(\d+)\s*章/, '第$1章').replace(/付録\s*([A-ZＡ-Ｚ])/, '付録$1').replace(/\s+/g, ' ').trim();
}
/* 見出し：章（14〜21pt 相当・ページの上のほう）と節（11〜12.8pt 相当で「★1.2」「A.3」「この章のまとめ」「練習問題」） */
function headingsOf(items) {
  var out = [];
  var big = items.filter(function (it) { var h = it.y1 - it.y0; return h >= 0.024 && h <= 0.036 && it.y0 < 0.35; });
  readingLines(big).forEach(function (ln) {
    var t = tidyHead(lineText(ln));
    if (t) out.push({ lv: 1, y: r4(ln.items[0].y0), t: t.slice(0, 60) });
  });
  var mid = items.filter(function (it) { var h = it.y1 - it.y0; return h >= 0.0185 && h < 0.0215 && it.y0 > 0.07 && it.y1 < 0.93; });
  readingLines(mid).forEach(function (ln) {
    var t = lineText(ln);
    if (/^[★◆☆◇]?\s*([0-9]{1,2}|[A-Z])\.[0-9]{1,2}(?![0-9])/.test(t) || /^(この章のまとめ|練習問題)$/.test(t)) {
      out.push({ lv: 2, y: r4(ln.items[0].y0), t: t.slice(0, 60) });
    }
  });
  return out.sort(function (a, b) { return a.y - b.y; });
}
/* 空白を除いて 1 列にした本文（検索用）と、各文字がどの文字片の何文字目かの対応 */
function compactItems(items) {
  var s = '', map = [];
  readingLines(items).forEach(function (ln) {
    ln.items.forEach(function (it) {
      for (var i = 0; i < it.s.length; i++) {
        var ch = it.s.charAt(i);
        if (/\s/.test(ch)) continue;
        s += ch; map.push([it, i]);
      }
    });
  });
  return { s: s, map: map };
}
/* 四角（または手書きの外枠）の中の文字を、文字片の幅を文字数で割って 1 文字単位で切り出す */
function clipText(items, b) {
  var parts = [], lines = [];
  items.forEach(function (it) {
    var ih = it.y1 - it.y0;
    var ov = Math.min(it.y1, b.y1) - Math.max(it.y0, b.y0);
    if (ov < ih * 0.45) return;
    lines.push(it);
    var ox0 = Math.max(it.x0, b.x0), ox1 = Math.min(it.x1, b.x1);
    if (ox1 <= ox0) return;
    var len = it.s.length, w = it.x1 - it.x0;
    if (w > 0 && len > 1) {
      var i0 = clamp(Math.floor((ox0 - it.x0) / w * len + 0.3), 0, len);
      var i1 = clamp(Math.ceil((ox1 - it.x0) / w * len - 0.3), 0, len);
      if (i1 <= i0) return;
      parts.push({ s: it.s.slice(i0, i1), x0: it.x0 + w * i0 / len, x1: it.x0 + w * i1 / len, y0: it.y0, y1: it.y1 });
    } else {
      parts.push(it);
    }
  });
  return { text: joinItems(parts), line: joinItems(lines) };
}
/* 点の印：指した高さの 1 行 */
function lineAt(items, x, y) {
  var best = null, bestScore = Infinity;
  readingLines(items).forEach(function (ln) {
    var y0 = 1, y1 = 0;
    ln.items.forEach(function (it) { y0 = Math.min(y0, it.y0); y1 = Math.max(y1, it.y1); });
    var d = y < y0 ? y0 - y : (y > y1 ? y - y1 : 0);
    if (d > 0.02) return;                                         // 行間から離れすぎ
    var score = d + Math.abs(ln.yc - y) * 0.01;
    if (score < bestScore) { best = ln; bestScore = score; }
  });
  return best ? lineText(best) : '';
}
/* その位置より前にある最後の見出し（索引ができていれば） */
function headingAt(p, y, lv) {
  var ix = S.ix;
  if (!ix || !ix.toc || ix.done < p) return null;
  var hit = null;
  for (var i = 0; i < ix.toc.length; i++) {
    var e = ix.toc[i];
    if (e.p > p || (e.p === p && e.y > y + 0.005)) break;
    if (!lv || e.lv === lv) hit = e;
  }
  return hit;
}
function pageLabel(n, pp) {
  if (!pp) return 'PDF ' + n;
  return String(pp) === String(n) ? 'p.' + n : 'p.' + pp + '（PDF ' + n + '）';
}
async function pageInfo(n) {
  if (S.ix && S.ix.done >= n) return { pp: S.ix.pp[n - 1] || '', head: S.ix.head[n - 1] || '' };
  var items = await pageItems(n);
  var m = pageMeta(items);
  if (!m.head) { var h = headingsOf(items).filter(function (e) { return e.lv === 1; })[0]; if (h) m.head = h.t; }
  return m;
}
async function updateSub(n, seq) {
  try {
    var info = await pageInfo(n);
    if (seq !== S.seq) return;
    S.curMeta = info;
    $('docSub').textContent = [info.pp ? 'p.' + info.pp : '', info.head].filter(function (s) { return s; }).join(' ・ ');
  } catch (e) { /* 文字の無いページなど */ }
}
async function attachContext(m) {
  try {
    var items = await pageItems(m.page);
    var meta = pageMeta(items), text = '', line = '';
    if (!meta.head) { var h1 = headingsOf(items).filter(function (e) { return e.lv === 1; })[0]; if (h1) meta.head = h1.t; }
    if (m.shape === 'rect' || m.shape === 'ink') {
      var b = { x0: m.x, y0: m.y, x1: m.x + m.w, y1: m.y + m.h };
      if (m.shape === 'ink' && m.h < 0.015) { b.y0 = m.y - 0.02; b.y1 = m.y + m.h + 0.003; }   // 下線・取り消し線は、線の上の文字
      var r = clipText(items, b);
      text = r.text; line = r.line;
    } else if (m.shape === 'pin') {
      text = lineAt(items, m.x, m.y);
    }
    var cur = findMark(m.id);
    if (!cur) return;
    var sec = headingAt(m.page, m.shape === 'page' ? 1 : m.y, 0), chap = headingAt(m.page, m.shape === 'page' ? 1 : m.y, 1);
    cur.pp = meta.pp; cur.head = meta.head;
    cur.sec = sec ? sec.t : ''; cur.chap = chap ? chap.t : '';
    cur.title = cur.sec || meta.head;
    cur.text = text.slice(0, 240);
    cur.line = line && line !== text ? line.slice(0, 400) : '';
    persist(cur);
    renderList();
    if (S.sel === cur.id && !sheet.hidden) fillSheetCtx(cur);
  } catch (e) { console.warn('文字の取り出しに失敗', e); }
}

/* ---------- 索引（ノンブル・柱・見出し・検索用の本文）：開いたあと裏で全ページを読む。端末に保存して次回からはすぐ使う ---------- */
function sleep(ms) { return new Promise(function (res) { setTimeout(res, ms); }); }
async function ensureIndex(seq) {
  if (!S.doc || seq !== S.docSeq) return;
  var id = S.doc.id, d = null;
  try { d = await DB.get('index', id); } catch (e) { d = null; }
  if (seq !== S.docSeq) return;
  if (d && d.v === INDEX_VER && d.complete && d.pages === S.pageCount) {
    S.ix = d;
    indexChanged();
    return;
  }
  var ix = { id: id, v: INDEX_VER, pages: S.pageCount, done: 0, complete: false, pp: [], head: [], text: [], toc: [] };
  S.ix = ix;
  indexChanged();
  for (var p = 1; p <= ix.pages; p++) {
    while (S.tasks.main && seq === S.docSeq) await sleep(60);        // 表示中のページを描き終えるのを待つ
    if (seq !== S.docSeq) return;
    try {
      var page = await S.pdf.getPage(p);
      var items = await extractItems(page);
      if (seq !== S.docSeq) return;
      var meta = pageMeta(items), hs = headingsOf(items);
      if (!meta.head) { var h1 = hs.filter(function (e) { return e.lv === 1; })[0]; if (h1) meta.head = h1.t; }
      ix.pp[p - 1] = meta.pp; ix.head[p - 1] = meta.head;
      ix.text[p - 1] = compactItems(items).s;
      hs.forEach(function (e) { ix.toc.push({ p: p, lv: e.lv, y: e.y, t: e.t }); });
      if (Math.abs(p - S.pageNo) > 2) { try { page.cleanup(); } catch (e) { /* 無視 */ } }
    } catch (e) {
      if (seq !== S.docSeq) return;
      ix.pp[p - 1] = ''; ix.head[p - 1] = ''; ix.text[p - 1] = '';
    }
    ix.done = p;
    if (p % 20 === 0) { indexChanged(); await sleep(0); }
  }
  ix.complete = true;
  try { await DB.put('index', ix); } catch (e) { console.warn('索引を保存できません', e); }
  if (seq !== S.docSeq) return;
  indexChanged();
  // 索引ができる前に付けた印にも、見出しを付け直す
  docMarks().forEach(function (m) { if (!m.sec) attachContext(m); });
}
function indexChanged() {
  if (!$('ovJump').hidden) renderToc();
  if (!$('ovSearch').hidden) renderSearchState();
  if (S.ix && S.ix.done >= S.pageNo && !S.curMeta) updateSub(S.pageNo, S.seq);
}

/* ---------- 目次（ページ移動の画面） ---------- */
function renderToc(center) {
  var box = $('tocList'), st = $('tocState'), ix = S.ix;
  if (!ix) { st.textContent = '目次を準備しています…'; box.innerHTML = ''; return; }
  st.textContent = ix.complete ? '' : '目次を作っています… ' + ix.done + ' / ' + ix.pages + ' ページ';
  if (!ix.toc.length) {
    box.innerHTML = ix.complete ? '<p class="muted small">見出しが見つかりませんでした。ページ番号で移動してください。</p>' : '';
    return;
  }
  var cur = -1;
  ix.toc.forEach(function (e, i) { if (e.p <= S.pageNo) cur = i; });
  var html = '';
  ix.toc.forEach(function (e, i) {
    var pp = ix.pp[e.p - 1];
    html += '<button type="button" class="toc lv' + e.lv + (i === cur ? ' cur' : '') + '" data-p="' + e.p + '">' +
            '<span class="tt">' + esc(e.t) + '</span><span class="tp">' + (pp ? 'p.' + esc(pp) : 'PDF ' + e.p) + '</span></button>';
  });
  var keep = box.scrollTop;
  box.innerHTML = html;
  var c = box.querySelector('.cur');
  if (center && c) box.scrollTop = Math.max(0, c.offsetTop - box.clientHeight / 2);
  else box.scrollTop = keep;
}
/* 本のページ番号 → PDF のページ（索引があれば実際のノンブルで、無ければ今のページとの差で） */
function ppToPdf(v) {
  var t = String(v).trim();
  if (!t) return null;
  if (S.ix) { for (var i = 0; i < S.ix.done; i++) { if (S.ix.pp[i] === t) return i + 1; } }
  var cur = S.curMeta && /^\d+$/.test(S.curMeta.pp) ? parseInt(S.curMeta.pp, 10) : null;
  if (cur != null && /^\d+$/.test(t)) return clamp(parseInt(t, 10) + (S.pageNo - cur), 1, S.pageCount);
  return null;
}
function pdfToPp(n) {
  if (S.ix && S.ix.done >= n) return S.ix.pp[n - 1] || '';
  var cur = S.curMeta && /^\d+$/.test(S.curMeta.pp) ? parseInt(S.curMeta.pp, 10) : null;
  if (cur != null) { var v = n - (S.pageNo - cur); return v > 0 ? String(v) : ''; }
  return '';
}

/* ---------- 本文の検索（空白を無視・英字は大文字小文字を区別しない） ---------- */
function normQ(q) { return (q.normalize ? q.normalize('NFKC') : q).replace(/\s+/g, '').toLowerCase(); }
function runSearch(q) {
  var qq = normQ(q), ix = S.ix, hits = [];
  if (!qq || !ix) return { q: q, hits: hits, more: false, partial: !(ix && ix.complete) };
  for (var p = 1; p <= ix.done; p++) {
    var t = ix.text[p - 1];
    if (!t) continue;
    var tl = t.toLowerCase(), from = 0, k;
    while ((k = tl.indexOf(qq, from)) !== -1) {
      if (hits.length >= 300) return { q: q, hits: hits, more: true, partial: !ix.complete };
      hits.push({ p: p, k: k, len: qq.length });
      from = k + qq.length;
    }
  }
  return { q: q, hits: hits, more: false, partial: !ix.complete };
}
function renderSearchState() {
  var ix = S.ix, st = $('searchState');
  if (!ix) st.textContent = '索引を準備しています…';
  else if (!ix.complete) st.textContent = '索引を作っています… ' + ix.done + ' / ' + ix.pages + ' ページ（できた分だけ検索します）';
  else st.textContent = '';
}
function renderSearch() {
  renderSearchState();
  var r = S.searchHits, box = $('searchList'), info = $('searchInfo');
  if (!r) { box.innerHTML = ''; info.textContent = ''; return; }
  if (!r.hits.length) { info.textContent = '見つかりませんでした' + (r.partial ? '（索引の作成中）' : ''); box.innerHTML = ''; return; }
  info.textContent = r.hits.length + (r.more ? ' 件以上（先頭の 300 件）' : ' 件') + (r.partial ? '（索引の作成中・途中まで）' : '');
  var html = '', ix = S.ix;
  r.hits.forEach(function (h, i) {
    var t = ix.text[h.p - 1] || '';
    var a = Math.max(0, h.k - 16), b = Math.min(t.length, h.k + h.len + 28);
    var head = ix.head[h.p - 1] || '';
    var on = S.hl && S.hl.p === h.p && S.hl.k === h.k;
    html += '<button type="button" class="hit' + (on ? ' cur' : '') + '" data-i="' + i + '"><span class="hp">' + esc(pageLabel(h.p, ix.pp[h.p - 1])) +
            (head ? '　' + esc(head) : '') + '</span><span class="hs">' + (a > 0 ? '…' : '') + esc(t.slice(a, h.k)) + '<mark>' +
            esc(t.slice(h.k, h.k + h.len)) + '</mark>' + esc(t.slice(h.k + h.len, b)) + (b < t.length ? '…' : '') + '</span></button>';
  });
  box.innerHTML = html;
}
/* 検索で選んだ箇所を、そのページの上に黄色で示す */
async function renderHighlight() {
  var old = overlay.querySelectorAll('.hl');
  for (var i = 0; i < old.length; i++) old[i].parentNode.removeChild(old[i]);
  var h = S.hl;
  if (!h || !S.pdf || h.p !== S.pageNo) return;
  var items;
  try { items = await pageItems(h.p); } catch (e) { return; }
  if (S.hl !== h || S.pageNo !== h.p) return;
  var c = compactItems(items), boxes = [];
  for (var k = h.k; k < h.k + h.len && k < c.map.length; k++) {
    var it = c.map[k][0], ci = c.map[k][1];
    var bx = boxes.filter(function (x) { return x.it === it; })[0];
    if (!bx) boxes.push({ it: it, i0: ci, i1: ci });
    else { bx.i0 = Math.min(bx.i0, ci); bx.i1 = Math.max(bx.i1, ci); }
  }
  boxes.forEach(function (bx) {
    var L = bx.it.s.length || 1, w = bx.it.x1 - bx.it.x0;
    var x0 = bx.it.x0 + w * bx.i0 / L, x1 = bx.it.x0 + w * (bx.i1 + 1) / L;
    var d = el('div', 'hl');
    d.style.left = (x0 * 100) + '%'; d.style.top = ((bx.it.y0 - 0.003) * 100) + '%';
    d.style.width = ((x1 - x0) * 100) + '%'; d.style.height = ((bx.it.y1 - bx.it.y0 + 0.006) * 100) + '%';
    overlay.insertBefore(d, overlay.firstChild);
  });
}

/* ---------- 一覧 ---------- */
function renderFilters() {
  var ms = docMarks();
  var html = '<button type="button" class="fchip' + (S.listCat === 'all' ? ' on' : '') + '" data-cat="all">すべて ' + ms.length + '</button>';
  CAT_KEYS.forEach(function (key) {
    var n = ms.filter(function (m) { return m.cat === key; }).length;
    html += '<button type="button" class="fchip cat-' + key + (S.listCat === key ? ' on' : '') + '" data-cat="' + key + '"><i></i>' + CATS[key].label + ' ' + n + '</button>';
  });
  $('filters').innerHTML = html;
}
function renderList() {
  if (!S.doc) return;
  renderFilters();
  var ms = docMarks().filter(function (m) {
    return (S.listScope === 'all' || m.page === S.pageNo) && (S.listCat === 'all' || m.cat === S.listCat);
  });
  ms.sort(function (a, b) { return a.page - b.page || a.y - b.y || a.x - b.x; });
  var box = $('list');
  if (!ms.length) {
    box.innerHTML = '<div class="listEmpty">' + (S.listScope === 'page'
      ? 'このページには、まだ印がありません。下で種類を選んで、ページの上をなぞるか軽く触れてください。'
      : 'まだ印がありません。') + '</div>';
    return;
  }
  var html = '', lastPage = -1;
  ms.forEach(function (m) {
    if (S.listScope === 'all' && m.page !== lastPage) {
      html += '<div class="pgh">' + esc(pageLabel(m.page, m.pp)) + (m.title ? '　' + esc(m.title) : '') + '</div>';
      lastPage = m.page;
    }
    var cat = CATS[m.cat] || CATS.err;
    var main = m.note ? esc(m.note) : (m.text ? '「' + esc(m.text) + '」' : '（メモなし）');
    var sub = (S.listScope === 'all' ? '' : esc(pageLabel(m.page, m.pp)) + ' ・ ') + posWord(m) + (m.shape === 'page' ? '' : ' ・ ' + SHAPE_LABEL[m.shape]) +
              (m.note && m.text ? ' ・ 「' + esc(m.text) + '」' : '');
    html += '<button type="button" class="li cat-' + m.cat + (m.id === S.sel ? ' sel' : '') + '" data-id="' + m.id + '">' +
            '<span class="b">' + cat.badge + '</span><span class="m"><span class="t' + (m.note ? '' : ' none') + '">' + main +
            '</span><span class="s">' + sub + '</span></span></button>';
  });
  box.innerHTML = html;
}

/* ---------- 印の編集 ---------- */
function fillSheetCtx(m) {
  $('sheetCtx').textContent = pageLabel(m.page, m.pp) + (m.title ? ' ' + m.title : '') + ' ・ ' + posWord(m) + (m.text ? ' ・ 「' + m.text + '」' : '');
}
function fillSheet(m) {
  var html = '';
  CAT_KEYS.forEach(function (key) {
    html += '<button type="button" class="cat-' + key + (m.cat === key ? ' on' : '') + '" data-cat="' + key + '"><i></i>' + CATS[key].label + '</button>';
  });
  $('sheetCats').innerHTML = html;
  fillSheetCtx(m);
  var ph = '';
  (CATS[m.cat] || CATS.err).phrases.forEach(function (p) { ph += '<button type="button">' + esc(p) + '</button>'; });
  $('sheetPhrases').innerHTML = ph;
  var d = new Date(m.created);
  $('sheetInfo').textContent = (d.getMonth() + 1) + '/' + d.getDate() + ' ' + pad2(d.getHours()) + ':' + pad2(d.getMinutes());
}
function placeSheet() {
  var tb = $('toolbar').offsetHeight || 0;
  var bottom = tb + 12;
  var vv = window.visualViewport;
  if (vv) {
    var kb = window.innerHeight - vv.height - vv.offsetTop;
    if (kb > 80) bottom = kb + 8;
  }
  $('toast').style.bottom = (tb + 14) + 'px';
  var m = S.sel ? findMark(S.sel) : null;
  if (m && !isPortrait() && m.shape !== 'page' && (m.x + (m.w || 0) / 2) > 0.55) { sheet.style.left = '12px'; sheet.style.right = 'auto'; }
  else { sheet.style.left = ''; sheet.style.right = ''; }
  // 縦向きでは、印が画面の下半分にあるときメモ欄を上に出す（印と、印の下の文字を隠さないように）
  var atTop = false;
  if (m && isPortrait() && m.shape !== 'page') {
    var r = pageEl.getBoundingClientRect();
    atTop = r.top + (m.y + (m.h || 0) / 2) * r.height > window.innerHeight * 0.5;
  }
  if (atTop) { sheet.style.top = (($('topbar').offsetHeight || 0) + 10) + 'px'; sheet.style.bottom = 'auto'; }
  else { sheet.style.top = 'auto'; sheet.style.bottom = bottom + 'px'; }
}
function openMark(id, focus) {
  var m = findMark(id);
  if (!m) return;
  flushSheet(true);
  hideToast();
  S.sel = id;
  S.sheetBefore = clone(m);
  fillSheet(m);
  $('sheetNote').value = m.note || '';
  sheet.hidden = false;
  placeSheet();
  renderMarks(); renderList();
  if (focus) { try { $('sheetNote').focus(); } catch (e) { /* 無視 */ } }
}
var noteTimer = 0;
function flushSheet(close) {
  clearTimeout(noteTimer);
  if (!sheet.hidden && S.sel) {
    var m = findMark(S.sel);
    if (m) {
      var v = $('sheetNote').value.replace(/\s+$/, '');
      if (v !== (m.note || '')) { m.note = v; m.updated = Date.now(); persist(m); touched(); }
      if (S.sheetBefore && (S.sheetBefore.note !== m.note || S.sheetBefore.cat !== m.cat)) pushUndo({ t: 'upd', before: S.sheetBefore });
      S.sheetBefore = clone(m);
    }
  }
  if (close && !sheet.hidden) {
    sheet.hidden = true;
    try { $('sheetNote').blur(); } catch (e) { /* 無視 */ }
  }
}
function closeSheet() {
  flushSheet(true);
  if (S.sel) { S.sel = null; renderMarks(); renderList(); }
  updateChrome();
}

/* ---------- 指・ペン・マウスの操作 ---------- */
var ptrs = new Map(), G = null, penActive = false, penUntil = 0, lastTap = { t: 0, x: 0, y: 0 }, lastWheel = 0;
function normPt(cx, cy) {
  var r = pageEl.getBoundingClientRect();
  return { x: (cx - r.left) / r.width, y: (cy - r.top) / r.height };
}
function inside(p) { return p.x >= 0 && p.x <= 1 && p.y >= 0 && p.y <= 1; }
function clamp01(p) { return { x: clamp(p.x, 0, 1), y: clamp(p.y, 0, 1) }; }
function twoPtrs() {
  var a = [];
  ptrs.forEach(function (v) { if (a.length < 2) a.push(v); });
  return a.length === 2 ? a : null;
}
function cancelGesture() { G = null; clearPreview(); }
function onDown(e) {
  if (!S.pdf || !S.vp) return;
  if (e.pointerType === 'mouse' && e.button !== 0) return;
  if (e.target.closest && e.target.closest('.nogesture')) return;
  var now = performance.now();
  if (e.pointerType === 'touch' && (penActive || now < penUntil)) return;
  if (e.pointerType === 'pen') {
    penActive = true;
    if (G && G.ptype === 'touch') { cancelGesture(); ptrs.clear(); }
  }
  e.preventDefault();
  var ae = document.activeElement;
  if (ae && (ae.tagName === 'TEXTAREA' || ae.tagName === 'INPUT')) { try { ae.blur(); } catch (er) { /* 無視 */ } }
  ptrs.set(e.pointerId, { x: e.clientX, y: e.clientY });
  try { stage.setPointerCapture(e.pointerId); } catch (er) { /* 合成イベントでは失敗する */ }
  if (ptrs.size === 2) {
    cancelGesture();
    var a = twoPtrs();
    G = { kind: 'pinch', d0: Math.max(10, Math.hypot(a[0].x - a[1].x, a[0].y - a[1].y)), z0: S.zoom };
    return;
  }
  if (ptrs.size > 2) return;
  var mk = e.target.closest ? e.target.closest('[data-mark]') : null;
  var canDraw = S.mode !== 'view' && (e.pointerType !== 'touch' || settings.fingerDraw);
  var p = normPt(e.clientX, e.clientY);
  G = { kind: canDraw ? 'draw' : (S.zoom > 1.01 ? 'pan' : 'swipe'), id: e.pointerId, ptype: e.pointerType,
        x0: e.clientX, y0: e.clientY, n0: p, pts: [clamp01(p)], cur: clamp01(p), lx: e.clientX, ly: e.clientY,
        mark: mk ? mk.getAttribute('data-mark') : null, moved: false, panX0: S.panX, panY0: S.panY };
}
function onMove(e) {
  var p = ptrs.get(e.pointerId);
  if (!p) return;
  var px = p.x, py = p.y;
  p.x = e.clientX; p.y = e.clientY;
  if (G && G.kind === 'pinch') {
    var a = twoPtrs();
    if (!a) return;
    var d = Math.hypot(a[0].x - a[1].x, a[0].y - a[1].y);
    var mx = (a[0].x + a[1].x) / 2, my = (a[0].y + a[1].y) / 2;
    S.panX += (e.clientX - px) / 2; S.panY += (e.clientY - py) / 2;   // 2 本指での移動
    zoomAt(G.z0 * d / G.d0, mx, my);
    return;
  }
  if (!G || G.id !== e.pointerId) return;
  var dx = e.clientX - G.x0, dy = e.clientY - G.y0;
  if (!G.moved) {
    if (Math.hypot(dx, dy) < (e.pointerType === 'mouse' ? 4 : 9)) return;
    G.moved = true;
    if (G.kind === 'draw') hideToast();
  }
  if (G.kind === 'draw') {
    var evs = (e.getCoalescedEvents && settings.shape === 'ink') ? e.getCoalescedEvents() : null;
    if (!evs || !evs.length) evs = [e];
    for (var i = 0; i < evs.length; i++) {
      var ev = evs[i];
      if (Math.hypot(ev.clientX - G.lx, ev.clientY - G.ly) >= 3) {
        G.pts.push(clamp01(normPt(ev.clientX, ev.clientY)));
        G.lx = ev.clientX; G.ly = ev.clientY;
      }
    }
    G.cur = clamp01(normPt(e.clientX, e.clientY));
    drawPreview(G);
  } else if (G.kind === 'pan') {
    S.panX = G.panX0 + dx; S.panY = G.panY0 + dy;
    layout();
  }
}
function onUp(e) {
  var had = ptrs.delete(e.pointerId);
  if (e.pointerType === 'pen') { penActive = false; penUntil = performance.now() + 350; }
  try { stage.releasePointerCapture(e.pointerId); } catch (er) { /* 無視 */ }
  if (!had) return;
  if (G && (G.kind === 'pinch' || G.kind === 'idle')) {
    if (G.kind === 'pinch') repaintSoon();
    G = ptrs.size === 0 ? null : { kind: 'idle' };
    return;
  }
  if (!G || G.id !== e.pointerId) return;
  var g = G;
  G = null;
  clearPreview();
  if (e.type === 'pointercancel') return;
  var dx = e.clientX - g.x0, dy = e.clientY - g.y0;
  if (g.kind === 'draw') {
    if (!g.moved) {
      if (g.mark) openMark(g.mark);
      else if (!sheet.hidden) closeSheet();           // メモ欄が開いているときの空タップは「閉じる」
      else if (inside(g.n0)) createMark('pin', { x: g.n0.x, y: g.n0.y });
      else closeSheet();
      return;
    }
    finishDraw(g, clamp01(normPt(e.clientX, e.clientY)));
  } else if (g.kind === 'swipe' && g.moved) {
    if (Math.abs(dx) > 50 && Math.abs(dx) > Math.abs(dy) * 1.3) { if (dx < 0) nextPage(); else prevPage(); }
  } else if (!g.moved) {
    if (g.mark) { openMark(g.mark); return; }
    var now = performance.now();
    if (now - lastTap.t < 320 && Math.hypot(e.clientX - lastTap.x, e.clientY - lastTap.y) < 40) {
      lastTap.t = 0;
      zoomAt(S.zoom > 1.01 ? 1 : 2.5, e.clientX, e.clientY);
      repaintSoon();
    } else {
      lastTap = { t: now, x: e.clientX, y: e.clientY };
      if (S.hl) { S.hl = null; renderHighlight(); }
      closeSheet();
    }
  }
}
function finishDraw(g, end) {
  flushSheet(true);
  var minPx = 12;
  if (settings.shape === 'ink' && g.pts.length >= 3) {
    var pts = g.pts;
    if (pts.length > 400) {
      var step = pts.length / 400, thin = [];
      for (var i = 0; i < pts.length; i += step) thin.push(pts[Math.floor(i)]);
      thin.push(pts[pts.length - 1]);
      pts = thin;
    }
    var x0 = 1, y0 = 1, x1 = 0, y1 = 0, flat = [];
    pts.forEach(function (p) {
      x0 = Math.min(x0, p.x); y0 = Math.min(y0, p.y); x1 = Math.max(x1, p.x); y1 = Math.max(y1, p.y);
      flat.push(r4(p.x), r4(p.y));
    });
    if ((x1 - x0) * S.cssW < minPx && (y1 - y0) * S.cssH < minPx) { createMark('pin', { x: (x0 + x1) / 2, y: (y0 + y1) / 2 }); return; }
    createMark('ink', { x: x0, y: y0, w: x1 - x0, h: y1 - y0, pts: flat });
    return;
  }
  var a = g.pts[0];
  var x = Math.min(a.x, end.x), y = Math.min(a.y, end.y), w = Math.abs(a.x - end.x), h = Math.abs(a.y - end.y);
  if (w * S.cssW < minPx && h * S.cssH < minPx) { createMark('pin', { x: x + w / 2, y: y + h / 2 }); return; }
  createMark('rect', { x: x, y: y, w: w, h: h });
}
function onWheel(e) {
  if (!S.pdf || !S.vp || anyOverlayOpen()) return;
  e.preventDefault();
  if (e.ctrlKey || e.metaKey) {
    zoomAt(S.zoom * Math.exp(-e.deltaY * 0.0025), e.clientX, e.clientY);
    repaintSoon();
  } else if (S.zoom > 1.01) {
    S.panX -= e.deltaX; S.panY -= e.deltaY;
    layout();
  } else {
    var now = performance.now();
    if (now - lastWheel > 260 && Math.abs(e.deltaY) > 8) {
      lastWheel = now;
      if (e.deltaY > 0) nextPage(); else prevPage();
    }
  }
}

/* ---------- 文書の一覧 ---------- */
function baseName(s) { return String(s || '').replace(/\.pdf$/i, ''); }      // 「本冊.pdf」を「本冊_別冊….pdf」より先に並べる
function natCmp(a, b) { return baseName(a.name).localeCompare(baseName(b.name), 'ja', { numeric: true }); }
function renderLibrary() {
  var box = $('libList');
  if (!S.docs.length) { box.innerHTML = '<p class="muted">まだ PDF がありません。「PDF を追加」で選んでください。</p>'; return; }
  var html = '';
  S.docs.slice().sort(natCmp).forEach(function (d) {
    var ms = S.marks.filter(function (m) { return m.doc === d.id; });
    var seen = (S.doc && S.doc.id === d.id) ? S.seen.size : (d.seen || []).length;
    var cnt = '';
    CAT_KEYS.forEach(function (key) {
      var n = ms.filter(function (m) { return m.cat === key; }).length;
      cnt += '<span class="cnt cat-' + key + '"><i></i>' + n + '</span>';
    });
    html += '<div class="doc' + (S.doc && S.doc.id === d.id ? ' cur' : '') + '">' +
      '<button type="button" class="open" data-id="' + esc(d.id) + '"><span class="nm">' + esc(d.name.replace(/\.pdf$/i, '')) + '</span>' +
      '<span class="meta"><span>' + d.pages + ' ページ</span><span>確認 <b>' + seen + '</b> / ' + d.pages + '</span>' + cnt + '</span>' +
      '<span class="bar"><i style="width:' + Math.round(100 * seen / Math.max(1, d.pages)) + '%"></i></span></button>' +
      '<button type="button" class="del" data-del="' + esc(d.id) + '" aria-label="この文書を消す">×</button></div>';
  });
  box.innerHTML = html;
}

/* ---------- この PC（配信元）に置いた PDF の取り込み ---------- */
async function checkServerPdfs() {
  // パソコン用の配信（tools\serve.py）のときだけ。公開の置き場所には PDF を置かないので、問い合わせもしない
  if (!/^https?:$/.test(location.protocol) || !/^(localhost|127\.0\.0\.1|\[::1\])$/.test(location.hostname)) return;
  try {
    var r = await fetch('pdfs/index.json', { cache: 'no-store' });
    if (!r.ok) return;
    var j = await r.json();
    if (j && j.files && j.files.length) {
      S.serverFiles = j.files;
      var label = 'この PC の PDF を取り込む（' + j.files.length + ' 本）';
      $('btnServer').textContent = label; $('btnServer').hidden = false;
      $('btnServerEmpty').textContent = label; $('btnServerEmpty').hidden = false;
    }
  } catch (e) { /* 置いていなければ何もしない */ }
}
async function importServerPdfs() {
  var list = S.serverFiles || [];
  var ok = 0, skip = 0, ng = [], first = null;
  for (var i = 0; i < list.length; i++) {
    var f = list[i];
    if (S.docs.some(function (d) { return d.name === f.name && d.size === f.size; })) { skip++; continue; }
    busy('取り込み中 ' + (i + 1) + ' / ' + list.length + '\n' + f.name);
    try {
      var r = await fetch('pdfs/' + encodeURIComponent(f.name), { cache: 'no-store' });
      if (!r.ok) throw new Error('HTTP ' + r.status);
      var meta = await importBuffer(f.name, await r.arrayBuffer());
      if (!first) first = meta;
      ok++;
    } catch (e) { console.error(e); ng.push(f.name); }
  }
  busy(false);
  renderLibrary(); updateOfflineChip();
  toast(ng.length ? '取り込めなかった PDF：' + ng.join('、') : ok + ' 本を取り込みました' + (skip ? '（' + skip + ' 本は取り込み済み）' : ''), null, 4500);
  if (!S.doc) {
    var d = first || S.docs.slice().sort(natCmp)[0];
    if (d) { closeOv('ovLib'); await openDoc(d.id); }
  }
}

/* ---------- 書き出し・読み込み ---------- */
function stamp(d) {
  return d.getFullYear() + pad2(d.getMonth() + 1) + pad2(d.getDate()) + '-' + pad2(d.getHours()) + pad2(d.getMinutes());
}
function buildExport() {
  flushSheet(false);
  saveDocNow();
  var now = new Date();
  var docs = {};
  S.docs.forEach(function (d) {
    docs[d.id] = { id: d.id, name: d.name, pages: d.pages, seen: (d.seen || []).slice().sort(function (a, b) { return a - b; }) };
  });
  S.marks.forEach(function (m) { if (!docs[m.doc]) docs[m.doc] = { id: m.doc, name: m.docName || '（不明）', pages: null, seen: [] }; });
  var docList = Object.keys(docs).map(function (key) { return docs[key]; }).sort(natCmp);
  var marks = S.marks.slice().sort(function (a, b) {
    return natCmp(docs[a.doc], docs[b.doc]) || a.page - b.page || a.y - b.y || a.x - b.x;
  });
  var data = { app: APP_NAME, format: 1, version: APP_VERSION, exported: now.toISOString(),
               categories: { err: '誤り', jp: '日本語', more: '説明不足' }, docs: docList, marks: marks };
  var L = [];
  L.push('校正メモ（' + now.getFullYear() + '-' + pad2(now.getMonth() + 1) + '-' + pad2(now.getDate()) + ' ' + pad2(now.getHours()) + ':' + pad2(now.getMinutes()) + ' 書き出し）');
  L.push('印の合計 ' + marks.length + ' 件');
  docList.forEach(function (d) {
    var ms = marks.filter(function (m) { return m.doc === d.id; });
    var c = CAT_KEYS.map(function (key) { return CATS[key].label + ' ' + ms.filter(function (m) { return m.cat === key; }).length; }).join('・');
    L.push('');
    L.push('■ ' + d.name);
    L.push('　' + (d.pages ? d.pages + ' ページ中 ' + d.seen.length + ' ページ確認、' : '') + '印 ' + ms.length + ' 件（' + c + '）');
    var last = -1;
    ms.forEach(function (m) {
      if (m.page !== last) { L.push(''); L.push('　' + pageLabel(m.page, m.pp) + (m.title ? '　' + m.title : '')); last = m.page; }
      L.push('　　【' + (CATS[m.cat] ? CATS[m.cat].label : m.cat) + '】' + posWord(m) + (m.note ? '　' + m.note.replace(/\n/g, ' ／ ') : '　（メモなし）'));
      if (m.text) L.push('　　　　対象：「' + m.text + '」');
    });
  });
  return { data: data, json: JSON.stringify(data, null, 1), text: L.join('\n'), base: '校正メモ_' + stamp(now), count: marks.length };
}
var lastExport = null;
function openExport() {
  lastExport = buildExport();
  var docsWith = {};
  S.marks.forEach(function (m) { docsWith[m.doc] = 1; });
  $('expSummary').textContent = '印 ' + lastExport.count + ' 件（' + Object.keys(docsWith).length + ' 文書）を書き出します。';
  $('expText').value = lastExport.text;
  var canShare = !!(navigator.share && window.File);
  $('expShare').hidden = !canShare;
  $('expHint').innerHTML = (canShare ? '「共有・ファイルに保存」' : '「ダウンロード」') +
    'で、<b>校正メモ_日時.json</b>（修正作業に使うデータ）と <b>.txt</b>（読むための一覧）を保存できます。OneDrive やメールでパソコンへ渡してください。';
  openOv('ovExport');
}
function exported() { settings.exported = Date.now(); saveSettings(); updateChrome(); }
async function shareExport() {
  var x = lastExport || buildExport();
  var fj, ft;
  try {
    fj = new File([x.json], x.base + '.json', { type: 'application/json' });
    ft = new File([x.text], x.base + '.txt', { type: 'text/plain' });
  } catch (e) { downloadExport(); return; }
  var sets = [[fj, ft], [fj]];
  for (var i = 0; i < sets.length; i++) {
    var payload = { files: sets[i], title: x.base };
    if (navigator.canShare && !navigator.canShare(payload)) continue;
    try {
      await navigator.share(payload);
      exported();
      toast('書き出しました');
      return;
    } catch (e) {
      if (e && e.name === 'AbortError') return;      // 利用者が閉じた
      console.warn(e);
    }
  }
  downloadExport();
}
function downloadOne(name, text, type) {
  var url = URL.createObjectURL(new Blob([text], { type: type }));
  var a = document.createElement('a');
  a.href = url; a.download = name;
  document.body.appendChild(a);
  a.click();
  setTimeout(function () { document.body.removeChild(a); URL.revokeObjectURL(url); }, 2000);
}
function downloadExport() {
  var x = lastExport || buildExport();
  downloadOne(x.base + '.json', x.json, 'application/json');
  setTimeout(function () { downloadOne(x.base + '.txt', x.text, 'text/plain'); }, 400);
  exported();
  toast('ダウンロードしました（.json と .txt）');
}
async function copyExport() {
  var x = lastExport || buildExport();
  try {
    await navigator.clipboard.writeText(x.text);
    toast('一覧をコピーしました');
  } catch (e) {
    var t = $('expText');
    t.focus(); t.select();
    try { document.execCommand('copy'); toast('一覧をコピーしました'); } catch (er) { toast('コピーできませんでした。下の欄を選んでコピーしてください'); }
  }
}
async function importMarksFile(file) {
  try {
    var text = new TextDecoder('utf-8').decode(await readFile(file));
    var j = JSON.parse(text);
    if (!j || !Array.isArray(j.marks)) throw new Error('形式が違います');
    var add = 0, upd = 0;
    for (var i = 0; i < j.marks.length; i++) {
      var m = j.marks[i];
      if (!m || !m.id || !m.doc || !m.page || !CATS[m.cat]) continue;
      var cur = findMark(m.id);
      if (!cur) { S.marks.push(m); await DB.put('marks', m); add++; }
      else if ((m.updated || 0) > (cur.updated || 0)) { S.marks = S.marks.map(function (x) { return x.id === m.id ? m : x; }); await DB.put('marks', m); upd++; }
    }
    touched(); refresh(); renderLibrary();
    toast('読み込みました（追加 ' + add + ' 件・更新 ' + upd + ' 件）', null, 4000);
  } catch (e) {
    console.error(e);
    toast('このファイルは読み込めませんでした（校正メモ_….json を選んでください）', null, 5000);
  }
}

/* ---------- オフラインの準備 ---------- */
var hadController = false;
function isIOS() {
  return /iPad|iPhone|iPod/.test(navigator.userAgent) || (navigator.platform === 'MacIntel' && navigator.maxTouchPoints > 1);
}
function isStandalone() {
  return navigator.standalone === true || window.matchMedia('(display-mode: standalone)').matches;
}
async function checkOffline() {
  var http = /^https?:$/.test(location.protocol);
  var total = (window.PRECACHE && PRECACHE.files) ? PRECACHE.files.length : 0;
  var swOK = false, cached = 0, nFiles = 0, persisted = null, usage = null;
  if (http && 'serviceWorker' in navigator) {
    try { var reg = await navigator.serviceWorker.getRegistration(); swOK = !!(reg && reg.active); } catch (e) { /* 無視 */ }
  }
  if (http && window.caches && window.PRECACHE) {
    try {
      var cname = CACHE_PREFIX + PRECACHE.version;
      if (await caches.has(cname)) { var c = await caches.open(cname); cached = (await c.keys()).length; }
    } catch (e) { /* 無視 */ }
  }
  var shellOK = swOK && total > 0 && cached >= total;
  try { nFiles = (await DB.keys('files')).length; } catch (e) { /* 無視 */ }
  if (navigator.storage && navigator.storage.persisted) { try { persisted = await navigator.storage.persisted(); } catch (e) { /* 無視 */ } }
  if (navigator.storage && navigator.storage.estimate) { try { usage = await navigator.storage.estimate(); } catch (e) { /* 無視 */ } }
  var items = [];
  items.push({ st: shellOK ? 'ok' : 'ng', text: 'アプリ本体をこの端末に保存',
    sub: !http ? 'いまは保存できない開き方です（https の置き場所から開いてください）'
      : (shellOK ? total + ' 個のファイルを保存済み' : '保存中… ' + Math.min(cached, total) + ' / ' + total + '（通信できる場所で少し待ってから「もう一度確認」）') });
  items.push({ st: nFiles > 0 ? 'ok' : 'ng', text: 'PDF をこの端末に保存', sub: nFiles > 0 ? nFiles + ' 本を保存済み' : 'まだ PDF がありません' });
  if (isIOS()) {
    items.push({ st: isStandalone() ? 'ok' : 'wa', text: 'ホーム画面のアイコンから起動',
      sub: isStandalone() ? '' : 'Safari の共有ボタン →「ホーム画面に追加」。Safari のままだと、しばらく使わないとデータが消えることがあります。PDF と印はホーム画面のアイコン側に入れてください' });
  }
  items.push({ st: persisted ? 'ok' : 'wa', text: '保存領域の保護',
    sub: persisted ? '自動では消されません' : '保護の指定は付いていません（ホーム画面から起動していれば通常は消えません）' });
  if (usage && usage.usage != null) {
    items.push({ st: 'ok', text: '使用中の容量', sub: (usage.usage / 1048576).toFixed(1) + ' MB' + (usage.quota ? ' ／ 上限 約 ' + Math.round(usage.quota / 1048576) + ' MB' : '') });
  }
  return { items: items, ready: shellOK && nFiles > 0, shellOK: shellOK };
}
var chipTimer = 0, chipTries = 0;
async function updateOfflineChip() {
  var r = await checkOffline();
  var chip = $('offlineChip');
  if (r.shellOK) { chip.textContent = 'アプリ本体は保存済み。PDF を入れれば機内モードでも使えます'; chip.className = 'chip ok'; }
  else if (!/^https?:$/.test(location.protocol)) { chip.textContent = 'この開き方ではオフライン用に保存できません'; chip.className = 'chip ng'; }
  else { chip.textContent = 'アプリ本体を保存中…（通信が必要）'; chip.className = 'chip'; }
  if (!$('ovMenu').hidden) renderOffline(r);
  if (r.ready && settings.readyToast !== (window.PRECACHE ? PRECACHE.version : 'x')) {
    settings.readyToast = window.PRECACHE ? PRECACHE.version : 'x'; saveSettings();
    toast('オフラインで使える準備ができました', null, 3500);
  }
  clearTimeout(chipTimer);
  if (!r.shellOK && /^https?:$/.test(location.protocol) && chipTries < 60) { chipTries++; chipTimer = setTimeout(updateOfflineChip, 1500); }
  return r;
}
function renderOffline(r) {
  var html = '';
  r.items.forEach(function (it) {
    html += '<li><span class="st ' + it.st + '">' + (it.st === 'ok' ? '✓' : (it.st === 'ng' ? '×' : '!')) + '</span><span>' + esc(it.text) +
            (it.sub ? '<small>' + esc(it.sub) + '</small>' : '') + '</span></li>';
  });
  if (r.ready) html += '<li><span class="st ok">✓</span><span><b>機内モードでも使えます</b><small>出発前に、機内モードにして一度開いてみてください</small></span></li>';
  $('offList').innerHTML = html;
}
function registerSW() {
  if (!('serviceWorker' in navigator) || !/^https?:$/.test(location.protocol)) return;
  hadController = !!navigator.serviceWorker.controller;
  // updateViaCache:'none' … 版の確認のとき、sw-manifest.js もブラウザーの一時保存を使わずに取り直す
  navigator.serviceWorker.register('sw.js', { updateViaCache: 'none' }).catch(function (e) { console.warn('service worker を登録できません', e); });
  navigator.serviceWorker.addEventListener('controllerchange', function () {
    if (hadController) toast('アプリを新しい版に更新しました（開き直すと反映されます）', null, 4000);
    hadController = true;
    updateOfflineChip();
  });
}

/* ---------- 画面の操作をつなぐ ---------- */
function bind() {
  stage.addEventListener('pointerdown', onDown);
  stage.addEventListener('pointermove', onMove);
  stage.addEventListener('pointerup', onUp);
  stage.addEventListener('pointercancel', onUp);
  stage.addEventListener('wheel', onWheel, { passive: false });
  stage.addEventListener('contextmenu', function (e) { e.preventDefault(); });
  document.addEventListener('gesturestart', function (e) { e.preventDefault(); });
  document.addEventListener('dblclick', function (e) { e.preventDefault(); });

  $('btnPrev').addEventListener('click', prevPage);
  $('btnNext').addEventListener('click', nextPage);
  $('tools').addEventListener('click', function (e) {
    var b = e.target.closest('.tool');
    if (b) setMode(b.getAttribute('data-mode'));
  });
  $('btnShape').addEventListener('click', function () {
    settings.shape = settings.shape === 'rect' ? 'ink' : 'rect'; saveSettings(); updateChrome();
    toast(settings.shape === 'ink' ? 'なぞった線がそのまま印になります' : 'なぞった範囲が四角の印になります');
  });
  $('btnWhole').addEventListener('click', function () {
    if (S.mode === 'view') { toast('先に「誤り・日本語・説明不足」のどれかを選んでください'); return; }
    createMark('page', { x: 0, y: 0, w: 1, h: 1 });
  });
  $('btnUndo').addEventListener('click', undo);
  $('btnFit').addEventListener('click', function () { S.zoom = 1; layout(); repaintSoon(); });

  $('btnLib').addEventListener('click', function () { flushSheet(true); saveDocNow(); renderLibrary(); openOv('ovLib'); });
  $('libList').addEventListener('click', function (e) {
    var del = e.target.closest('[data-del]');
    if (del) { deleteDoc(del.getAttribute('data-del')); return; }
    var op = e.target.closest('.open');
    if (op) { closeOv('ovLib'); openDoc(op.getAttribute('data-id')); }
  });
  function pickPdf() { $('filePdf').value = ''; $('filePdf').click(); }
  $('btnAdd').addEventListener('click', pickPdf);
  $('btnAddEmpty').addEventListener('click', pickPdf);
  $('filePdf').addEventListener('change', function (e) { importFiles(e.target.files); });
  $('btnServer').addEventListener('click', importServerPdfs);
  $('btnServerEmpty').addEventListener('click', importServerPdfs);

  $('btnList').addEventListener('click', function () {
    settings.panel = !settings.panel; saveSettings(); updateChrome(); layout(); repaintSoon(); placeSheet();
  });
  $('btnPanelClose').addEventListener('click', function () {
    settings.panel = false; saveSettings(); updateChrome(); layout(); repaintSoon();
  });
  $('segScope').addEventListener('click', function (e) {
    var b = e.target.closest('button');
    if (!b) return;
    S.listScope = b.getAttribute('data-scope');
    var bs = $('segScope').querySelectorAll('button');
    for (var i = 0; i < bs.length; i++) bs[i].classList.toggle('on', bs[i] === b);
    renderList();
  });
  $('filters').addEventListener('click', function (e) {
    var b = e.target.closest('.fchip');
    if (b) { S.listCat = b.getAttribute('data-cat'); renderList(); }
  });
  $('list').addEventListener('click', function (e) {
    var b = e.target.closest('.li');
    if (!b) return;
    var m = findMark(b.getAttribute('data-id'));
    if (!m) return;
    // 縦向きの一覧はページに重なっているので、選んだら畳んで印を見せる
    if (isPortrait() && settings.panel) { settings.panel = false; saveSettings(); updateChrome(); }
    if (m.page !== S.pageNo) showPage(m.page).then(function () { openMark(m.id); });
    else openMark(m.id);
  });

  $('sheetClose').addEventListener('click', closeSheet);
  $('sheetCats').addEventListener('click', function (e) {
    var b = e.target.closest('button');
    var m = S.sel ? findMark(S.sel) : null;
    if (!b || !m) return;
    m.cat = b.getAttribute('data-cat'); m.updated = Date.now();
    persist(m); touched(); fillSheet(m); refresh();
  });
  $('sheetNote').addEventListener('input', function () {
    clearTimeout(noteTimer);
    noteTimer = setTimeout(function () {
      var m = S.sel ? findMark(S.sel) : null;
      if (!m || sheet.hidden) return;
      m.note = $('sheetNote').value.replace(/\s+$/, ''); m.updated = Date.now();
      persist(m); touched(); renderMarks(); renderList(); updateChrome();
    }, 350);
  });
  $('sheetPhrases').addEventListener('click', function (e) {
    var b = e.target.closest('button');
    if (!b) return;
    var t = $('sheetNote');
    t.value = (t.value && !/[、。\s：:]$/.test(t.value) ? t.value + '、' : t.value) + b.textContent;
    t.dispatchEvent(new Event('input'));
  });
  $('sheetDelete').addEventListener('click', function () {
    var id = S.sel;
    if (!id) return;
    clearTimeout(noteTimer);
    sheet.hidden = true;
    removeMark(id);
    refresh();
    toast('印を消しました', [{ label: '元に戻す', fn: undo }], 4500);
  });

  $('btnPage').addEventListener('click', function () {
    if (!S.pdf) return;
    flushSheet(true);
    $('jumpNum').value = S.pageNo; $('jumpNum').max = S.pageCount;
    $('jumpPP').value = pdfToPp(S.pageNo);
    $('jumpRange').max = S.pageCount; $('jumpRange').value = S.pageNo;
    $('jumpOf').textContent = '/ ' + S.pageCount;
    $('jumpSeen').textContent = '確認済み ' + S.seen.size + ' / ' + S.pageCount + ' ページ（1 秒以上表示したページを数えています）';
    openOv('ovJump');
    renderToc(true);
  });
  $('jumpRange').addEventListener('input', function () { $('jumpNum').value = $('jumpRange').value; $('jumpPP').value = pdfToPp(+$('jumpRange').value); });
  $('jumpNum').addEventListener('input', function () {
    var n = parseInt($('jumpNum').value, 10);
    if (n >= 1 && n <= S.pageCount) { $('jumpRange').value = n; $('jumpPP').value = pdfToPp(n); }
  });
  $('jumpPP').addEventListener('input', function () {
    var n = ppToPdf($('jumpPP').value);
    if (n) { $('jumpNum').value = n; $('jumpRange').value = n; }
  });
  function go() { closeOv('ovJump'); showPage(parseInt($('jumpNum').value, 10) || S.pageNo); }
  $('jumpGo').addEventListener('click', go);
  $('jumpNum').addEventListener('keydown', function (e) { if (e.key === 'Enter') go(); });
  $('jumpPP').addEventListener('keydown', function (e) { if (e.key === 'Enter') go(); });
  $('jumpUnseen').addEventListener('click', function () {
    for (var n = 1; n <= S.pageCount; n++) { if (!S.seen.has(n)) { closeOv('ovJump'); showPage(n); return; } }
    toast('すべてのページを確認済みです');
  });
  $('tocList').addEventListener('click', function (e) {
    var b = e.target.closest('.toc');
    if (!b) return;
    closeOv('ovJump');
    showPage(parseInt(b.getAttribute('data-p'), 10));
  });

  $('btnSearch').addEventListener('click', function () {
    if (!S.pdf) return;
    flushSheet(true);
    openOv('ovSearch');
    renderSearch();
    var q = $('searchQ');
    if (!S.searchHits) { try { q.focus(); } catch (e) { /* 無視 */ } }
  });
  function doSearch() {
    var q = $('searchQ').value;
    if (!normQ(q)) { S.searchHits = null; renderSearch(); return; }
    S.searchQ = q;
    S.searchHits = runSearch(q);
    renderSearch();
    try { $('searchQ').blur(); } catch (e) { /* 無視 */ }
  }
  $('searchGo').addEventListener('click', doSearch);
  $('searchQ').addEventListener('keydown', function (e) { if (e.key === 'Enter') { e.preventDefault(); doSearch(); } });
  $('searchList').addEventListener('click', function (e) {
    var b = e.target.closest('.hit');
    if (!b || !S.searchHits) return;
    var h = S.searchHits.hits[parseInt(b.getAttribute('data-i'), 10)];
    if (!h) return;
    closeOv('ovSearch');
    S.hl = { p: h.p, k: h.k, len: h.len };
    if (h.p === S.pageNo) renderHighlight(); else showPage(h.p);
  });

  $('btnExport').addEventListener('click', openExport);
  $('expShare').addEventListener('click', shareExport);
  $('expDownload').addEventListener('click', downloadExport);
  $('expCopy').addEventListener('click', copyExport);

  $('btnMenu').addEventListener('click', function () {
    flushSheet(true);
    $('optFinger').checked = !!settings.fingerDraw;
    $('optMemo').checked = !!settings.memoOnAdd;
    $('optSafeFont').checked = !!settings.safeFont;
    $('verInfo').textContent = APP_NAME + ' ' + APP_VERSION + (window.PRECACHE ? '（' + PRECACHE.version + '）' : '') + ' ／ PDF の描画：pdf.js（Mozilla, Apache-2.0）';
    $('btnClearMarks').disabled = !S.doc;
    openOv('ovMenu');
    $('offList').innerHTML = '<li><span class="muted">確認中…</span></li>';
    updateOfflineChip();
  });
  $('btnRecheck').addEventListener('click', function () { chipTries = 0; updateOfflineChip(); });
  $('optFinger').addEventListener('change', function (e) { settings.fingerDraw = e.target.checked; saveSettings(); });
  $('optMemo').addEventListener('change', function (e) { settings.memoOnAdd = e.target.checked; saveSettings(); });
  $('optSafeFont').addEventListener('change', function (e) {
    settings.safeFont = e.target.checked; saveSettings();
    if (S.doc) { closeOv('ovMenu'); openDoc(S.doc.id); }
  });
  $('btnImportMarks').addEventListener('click', function () { $('fileJson').value = ''; $('fileJson').click(); });
  $('fileJson').addEventListener('change', function (e) { if (e.target.files && e.target.files[0]) importMarksFile(e.target.files[0]); });
  $('btnClearMarks').addEventListener('click', async function () {
    if (!S.doc) return;
    var ms = docMarks();
    if (!ms.length) { toast('この文書に印はありません'); return; }
    var yes = await ask('「' + S.doc.name + '」の印 ' + ms.length + ' 件をすべて消しますか？\nこの操作は元に戻せません。先に「書き出し」で保存しておくと安心です。', 'すべて消す');
    if (!yes) return;
    for (var i = 0; i < ms.length; i++) { try { await DB.del('marks', ms[i].id); } catch (e) { console.error(e); } }
    var id = S.doc.id;
    S.marks = S.marks.filter(function (m) { return m.doc !== id; });
    S.undo = []; S.sel = null;
    touched(); refresh();
    toast('印を消しました');
  });

  var ovs = document.querySelectorAll('.ov');
  for (var i = 0; i < ovs.length; i++) {
    (function (ov) {
      ov.addEventListener('click', function (e) {
        if (e.target.closest('[data-close]') || (e.target === ov && ov.id !== 'ovAsk' && ov.id !== 'busy')) ov.hidden = true;
      });
    })(ovs[i]);
  }

  document.addEventListener('keydown', function (e) {
    var tag = e.target && e.target.tagName;
    if (tag === 'TEXTAREA' || tag === 'INPUT') { if (e.key === 'Escape') closeSheet(); return; }
    if (anyOverlayOpen()) { if (e.key === 'Escape') { ['ovLib', 'ovJump', 'ovSearch', 'ovExport', 'ovMenu'].forEach(closeOv); } return; }
    if ((e.ctrlKey || e.metaKey) && (e.key === 'f' || e.key === 'F')) { e.preventDefault(); $('btnSearch').click(); return; }
    if ((e.ctrlKey || e.metaKey) && (e.key === 'z' || e.key === 'Z')) { e.preventDefault(); undo(); return; }
    if (e.ctrlKey || e.metaKey || e.altKey) return;
    if (e.key === 'ArrowRight' || e.key === 'PageDown' || e.key === ' ') { e.preventDefault(); nextPage(); }
    else if (e.key === 'ArrowLeft' || e.key === 'PageUp') { e.preventDefault(); prevPage(); }
    else if (e.key === 'Home') showPage(1);
    else if (e.key === 'End') showPage(S.pageCount);
    else if (e.key === '1') setMode('err');
    else if (e.key === '2') setMode('jp');
    else if (e.key === '3') setMode('more');
    else if (e.key === '0' || e.key === 'Escape') { if (!sheet.hidden) closeSheet(); else setMode('view'); }
    else if (e.key === 'Delete' || e.key === 'Backspace') { if (S.sel) $('sheetDelete').click(); }
  });

  var resizeTimer = 0;
  function onResize() {
    clearTimeout(resizeTimer);
    resizeTimer = setTimeout(function () { if (S.vp) { layout(); repaintSoon(); } placeSheet(); }, 60);
  }
  window.addEventListener('resize', onResize);
  window.addEventListener('orientationchange', onResize);
  if (window.visualViewport) {
    window.visualViewport.addEventListener('resize', placeSheet);
    window.visualViewport.addEventListener('scroll', placeSheet);
  }
  document.addEventListener('visibilitychange', function () { if (document.hidden) { flushSheet(false); saveDocNow(); } });
  window.addEventListener('pagehide', function () { flushSheet(false); saveDocNow(); });
}

/* ---------- 起動 ---------- */
async function init() {
  bind();
  updateChrome();
  placeSheet();
  try {
    S.docs = (await DB.all('docs')) || [];
    S.marks = (await DB.all('marks')) || [];
  } catch (e) {
    console.error(e);
    toast('この端末の保存領域を使えません（プライベートブラウズでは使えません）', null, 8000);
  }
  if (!S.marks.length) {
    try {
      var bk = JSON.parse(localStorage.getItem(LS + 'marksBackup') || '[]');
      if (Array.isArray(bk) && bk.length) {
        for (var i = 0; i < bk.length; i++) { if (bk[i] && bk[i].id) { S.marks.push(bk[i]); await DB.put('marks', bk[i]); } }
        toast('控えから印 ' + S.marks.length + ' 件を復元しました', null, 5000);
      }
    } catch (e) { /* 控えが無い・壊れている */ }
  }
  registerSW();
  if (navigator.storage && navigator.storage.persist) { try { navigator.storage.persist(); } catch (e) { /* 無視 */ } }
  renderLibrary();
  updateOfflineChip();
  checkServerPdfs();
  if (!pdfReady()) { toast('PDF を読む部品を読み込めませんでした。通信できる場所で開き直してください', null, 8000); return; }
  var d = S.docs.filter(function (x) { return x.id === settings.lastDoc; })[0] || S.docs.slice().sort(natCmp)[0];
  if (d) await openDoc(d.id);
}

window.KV = { S: S, settings: settings, showPage: showPage, openDoc: openDoc, buildExport: buildExport, checkOffline: checkOffline, importBuffer: importBuffer,
              runSearch: runSearch, pageItems: pageItems, pageMeta: pageMeta, headingsOf: headingsOf };
init();

})();
