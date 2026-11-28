/* app.js — wires the page: modes, input, live preview, solving, answer, graph and working. */
{
  'use strict';
  const C = window.CAS, SV = window.SOLVE, PR = window.PARSE;
  const $ = (id) => document.getElementById(id);
  const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
  const hasKatex = typeof window.katex !== 'undefined';
  const K = (tex, display = false) => {
    if (!hasKatex) return '<code>' + esc(tex) + '</code>';
    try { return window.katex.renderToString(tex, { displayMode: display, throwOnError: false, output: 'htmlAndMathml', strict: false }); }
    catch (e) { return '<code>' + esc(tex) + '</code>'; }
  };
  const md = (s) => s.split(/(\$[^$]+\$)/g).map((p) => (p.startsWith('$') && p.endsWith('$') && p.length > 2 ? K(p.slice(1, -1)) : esc(p))).join('');
  const GRK = { theta: 'θ', alpha: 'α', beta: 'β', phi: 'φ', lambda: 'λ', mu: 'μ', omega: 'ω' };
  const dvar = (x) => (GRK[x] ? "\\" + x : x);
  const vtxt = (x) => GRK[x] || x;

  // ---------- examples ----------
  const d = (expr, extra = {}) => ({ mode: 'derivative', expr, ...extra });
  const EXAMPLES = [
    { name: 'Basics', items: [d('x^3 + 2x - 5'), d('4x^5 - 3x^2 + 7'), d('sqrt(x)'), d('1/x^2'), d('3/x^4 + 2x'), d('∛x'), d('(x^2 + 1)(x - 3)'), d('x^2/3 - 5/x')] },
    { name: 'Chain rule', items: [d('sin(2x)'), d('(2x + 1)^5'), d('e^(x^2)'), d('√(1-x²)'), d('sin^3(2x + 1)'), d('ln(x^2 + 1)'), d('e^(sin x)'), d('sin(cos x)')] },
    { name: 'Product & quotient', items: [d('x^2 sin x'), d('x e^x'), d('x ln x'), d('e^x sin x'), d('x/(x + 1)'), d('(x^2 - 1)/(x^2 + 1)'), d('sin x / x'), d('(x sin x)/(1 + cos x)')] },
    { name: 'Trig & inverse trig', items: [d('tan x'), d('sec x'), d('sin x / cos x'), d('sin^2 x'), d('arcsin x'), d('arctan(x/2)'), d('sin^-1(x/3)'), d('x arctan x')] },
    { name: 'Exponential & log', items: [d('2^x'), d('3^(2x)'), d('x e^(-x)'), d('ln|x|'), d('ln(sin x)'), d('log(x)'), d('ln((x + 1)/(x - 1))'), d('e^x ln x')] },
    { name: 'Logarithmic differentiation', items: [d('x^x'), d('x^(sin x)'), d('(sin x)^x'), d('x^(1/x)'), d('(x+1)^2 (x-3)^5 / (x^2+1)^3'), d('sqrt(x) (x+1)^3 (x-2)^2'), d('x^(ln x)'), d('(ln x)^x')] },
    { name: 'Implicit', items: [
      { mode: 'implicit', expr: 'x^2 + y^2 = 25', p0: '3', p1: '4' }, { mode: 'implicit', expr: 'x^3 + y^3 = 6xy', p0: '3', p1: '3' }, { mode: 'implicit', expr: 'xy = 1' },
      { mode: 'implicit', expr: 'x^2 - y^2 = 1' }, { mode: 'implicit', expr: 'y^2 = 4x', p0: '1', p1: '2' }, { mode: 'implicit', expr: 'sin(xy) = x' },
      { mode: 'implicit', expr: 'e^y = x + y' }, { mode: 'implicit', expr: 'x^2 + xy + y^2 = 7', p0: '1', p1: '2' }] },
    { name: 'Parametric', items: [
      { mode: 'param', xs: 'cos t', ys: 'sin t', at: 'pi/4' }, { mode: 'param', xs: 't^2', ys: 't^3', at: '2' }, { mode: 'param', xs: '3cos t', ys: '2sin t' },
      { mode: 'param', xs: 't - sin t', ys: '1 - cos t' }, { mode: 'param', xs: 'cos^3 t', ys: 'sin^3 t' }, { mode: 'param', xs: 't^3 - 3t', ys: 't^2', at: '2' },
      { mode: 'param', xs: 'e^t', ys: 't e^t' }, { mode: 'param', xs: '2cos t + cos 2t', ys: '2sin t - sin 2t' }] },
    { name: 'Higher order', items: [d('x^5', { order: '2' }), d('sin x', { order: '3' }), d('e^(2x)', { order: 'n', n: 4 }), d('x e^x', { order: '2' }), d('ln x', { order: '3' }), d('1/x', { order: '2' }), d('tan x', { order: '2' }), d('arctan x', { order: '3' })] },
    { name: 'At a point', items: [
      { mode: 'point', expr: 'x^2', at: '3' }, { mode: 'point', expr: 'sin x', at: 'pi/4' }, { mode: 'point', expr: 'x^x', at: '1' }, { mode: 'point', expr: 'arctan(x/2)', at: '2' },
      { mode: 'point', expr: 'x^3 - 3x', at: '1' }, { mode: 'point', expr: 'ln x', at: 'e' }, { mode: 'point', expr: 'x^2 e^(-x)', at: '1' }, { mode: 'point', expr: '|x|', at: '0' }] },
    { name: 'Partial', items: [
      { mode: 'partial', expr: 'x^2 y + y^3' }, { mode: 'partial', expr: 'sin(xy)' }, { mode: 'partial', expr: 'e^(x^2 + y^2)' }, { mode: 'partial', expr: 'x/y' },
      { mode: 'partial', expr: 'ln(x^2 + y^2)' }, { mode: 'partial', expr: 'sqrt(x^2 + y^2)', p0: '3', p1: '4' }, { mode: 'partial', expr: 'x^2 y^3 z' }, { mode: 'partial', expr: 'arctan(y/x)' }] },
  ];
  const HELP = [
    ['x^2', 'x^{2}'], ['x sin x', 'x\\sin x'], ['sin^2 x', '\\sin^{2} x'], ['sqrt(1-x^2)  or  √(1-x²)', '\\sqrt{1-x^{2}}'], ['e^2x', 'e^{2x}'],
    ['ln x / x', '\\frac{\\ln x}{x}'], ['ln|x|', '\\ln\\left|x\\right|'], ['x^x', 'x^{x}'], ['arctan(x/2)', '\\arctan\\frac{x}{2}'], ['sin^-1 x', '\\arcsin x'],
    ['x^(1/3)  or  ∛x  or  cbrt(x)', 'x^{1/3}'], ['abs(x)', '\\left|x\\right|'], ['exp(2x)', 'e^{2x}'], ['log x', '\\log_{10} x'], ['log_2 x  or  log2(x)', '\\log_{2} x'], ['1e3', '1000'], ['pi', '\\pi'], ['d/dt (t^2 sin t)', '\\frac{d}{dt}\\left(t^{2}\\sin t\\right)'], ['x^2 + y^2 = 25', 'x^{2} + y^{2} = 25 \\text{ (Implicit)}'], ['a x^2 + b', 'ax^{2} + b \\text{ (a, b constants)}'],
  ];
  const DEFAULTS = {
    derivative: { expr: '', var: '' }, point: { expr: '', var: '', at: '1' },
    implicit: { expr: 'x^2 + y^2 = 25', p0: '3', p1: '4' }, param: { xs: 'cos t', ys: 'sin t', at: 'pi/4' }, partial: { expr: 'x^2 y + y^3', p0: '', p1: '', p2: '' },
  };

  const state = { mode: 'derivative', order: '1', lastFocus: null, result: null, timer: null, errTimer: null, showAll: true, recent: [], fields: {}, view: null, statCache: null };
  const els = {
    expr: $('expr'), v: $('var'), xs: $('xs'), ys: $('ys'), at: $('at'), p0: $('p0'), p1: $('p1'), p2: $('p2'), nOrder: $('nOrder'),
    preview: $('preview'), msg: $('msg'), ansMath: $('ansMath'), ansMore: $('ansMore'), ansText: $('ansText'), checks: $('checks'), ansActions: $('ansActions'),
    steps: $('steps'), legend: $('legend'), cv: $('cv'), fig: $('fig'), readout: $('readout'), toggleAll: $('toggleAll'), stats: $('stats'), gHint: $('gHint'), gEmpty: $('gEmpty'),
  };
  const INPUTS = [els.expr, els.v, els.xs, els.ys, els.at, els.p0, els.p1, els.p2];
  const STORE = 'derivative-solver-v1';
  const load = () => { try { return JSON.parse(localStorage.getItem(STORE) || 'null'); } catch (e) { return null; } };
  const save = () => {
    stash();
    try { localStorage.setItem(STORE, JSON.stringify({ mode: state.mode, order: state.order, n: els.nOrder.value, fields: state.fields, recent: state.recent })); } catch (e) { /* storage unavailable */ }
  };

  // ---------- mode & fields ----------
  const FIELD_IDS = { derivative: ['expr', 'v'], point: ['expr', 'v', 'at'], implicit: ['expr', 'p0', 'p1'], param: ['xs', 'ys', 'at'], partial: ['expr', 'p0', 'p1', 'p2'] };
  const fieldKey = (k) => (k === 'v' ? 'var' : k);
  function stash() {
    const f = {};
    for (const k of FIELD_IDS[state.mode]) f[fieldKey(k)] = els[k].value;
    state.fields[state.mode] = f;
    // derivative and point share the function
    if (state.mode === 'derivative' || state.mode === 'point') {
      const other = state.mode === 'derivative' ? 'point' : 'derivative';
      state.fields[other] = { ...(state.fields[other] || DEFAULTS[other]), expr: f.expr, var: f.var };
    }
  }
  function fill(mode) {
    const f = state.fields[mode] || DEFAULTS[mode];
    for (const k of ['expr', 'v', 'xs', 'ys', 'at', 'p0', 'p1', 'p2']) els[k].value = (f[fieldKey(k)] ?? '');
  }
  function setMode(m, opts = {}) {
    if (opts.stash !== false && m !== state.mode) stash();
    state.mode = m;
    if (opts.fill !== false) fill(m);
    document.querySelectorAll('.modes button').forEach((b) => b.setAttribute('aria-checked', String(b.dataset.mode === m)));
    const fnMode = m !== 'param';
    $('rowFn').hidden = !fnMode;
    $('rowParam').hidden = fnMode;
    $('dop').hidden = !(m === 'derivative' || m === 'point');
    $('fname').hidden = m !== 'partial';
    $('optOrder').hidden = m !== 'derivative';
    $('optPoint').hidden = !(m === 'point' || m === 'param');
    $('optPair').hidden = !(m === 'implicit' || m === 'partial');
    $('atHint').textContent = m === 'param' ? 'optional' : '';
    els.at.placeholder = m === 'param' ? 'e.g. pi/4' : 'e.g. 2';
    const k12 = $('key12');
    if (m === 'implicit') { k12.dataset.ins = '='; k12.dataset.close = ''; k12.textContent = '='; k12.setAttribute('aria-label', 'Equals'); }
    else { k12.dataset.ins = 'arctan('; k12.dataset.close = ')'; k12.textContent = 'arctan'; k12.setAttribute('aria-label', 'arctan'); }
    els.expr.placeholder = { derivative: 'e.g. x sin x', point: 'e.g. x^2 e^(-x)', implicit: 'e.g. x^2 + y^2 = 25', partial: 'e.g. x^2 y + y^3' }[m] || '';
    els.expr.setAttribute('aria-label', m === 'implicit' ? 'Equation in x and y' : 'Function to differentiate');
    $('solveBtn').textContent = 'Differentiate';
    state.view = null;
    updateOrderUI();
    if (opts.focus) (m === 'param' ? els.xs : els.expr).focus();
    // the examples follow the mode, however it changed (mode buttons, arrow keys, a script);
    // a problem picked from a tab keeps that tab
    if (opts.followTab !== false) followTab();
  }
  const MODE_TAB = { point: 9, implicit: 6, param: 7, partial: 10 };
  function followTab() {
    const want = MODE_TAB[state.mode];
    const cur = exTab;
    if (want !== undefined) exTab = want;
    else if (Object.values(MODE_TAB).includes(exTab)) exTab = 0;
    if (exTab !== cur) renderTabs();
  }
  document.querySelectorAll('.modes button').forEach((b) => b.addEventListener('click', () => { setMode(b.dataset.mode, { focus: false }); followTab(); update(true); }));
  document.querySelector('.modes').addEventListener('keydown', (e) => {
    const ms = ['derivative', 'point', 'implicit', 'param', 'partial'];
    if (!['ArrowLeft', 'ArrowRight', 'ArrowUp', 'ArrowDown'].includes(e.key)) return;
    e.preventDefault();
    const i = ms.indexOf(state.mode), j = (i + (e.key === 'ArrowRight' || e.key === 'ArrowDown' ? 1 : ms.length - 1)) % ms.length;
    setMode(ms[j]); followTab(); document.querySelector(`.modes [data-mode="${ms[j]}"]`).focus(); update(true);
  });
  // roving tabindex for the mode radios
  function syncModeTabindex() { document.querySelectorAll('.modes button').forEach((b) => { b.tabIndex = b.dataset.mode === state.mode ? 0 : -1; }); }

  // ---------- order ----------
  function updateOrderUI() {
    document.querySelectorAll('#optOrder button').forEach((b) => { b.setAttribute('aria-checked', String(b.dataset.order === state.order)); b.tabIndex = b.dataset.order === state.order ? 0 : -1; });
    $('nWrap').hidden = state.order !== 'n';
    const n = orderN();
    const sup = state.mode === 'derivative' && n > 1 ? String(state.order === 'n' ? 'n' : n) : '';
    $('dopPowTop').textContent = sup; $('dopPowBot').textContent = sup;
    syncModeTabindex();
  }
  function orderN() {
    if (state.mode !== 'derivative') return 1;
    if (state.order === 'n') { const n = parseInt(els.nOrder.value, 10); return Number.isFinite(n) ? Math.max(1, Math.min(99, n)) : 1; }
    return +state.order;
  }
  document.querySelectorAll('#optOrder button').forEach((b) => b.addEventListener('click', () => {
    state.order = b.dataset.order; updateOrderUI(); update(true);
    if (state.order === 'n') els.nOrder.focus();
  }));
  $('optOrder').addEventListener('keydown', (e) => {
    if (e.target.tagName !== 'BUTTON' || !['ArrowLeft', 'ArrowRight'].includes(e.key)) return;
    const os = ['1', '2', '3', 'n'], i = os.indexOf(state.order), j = (i + (e.key === 'ArrowRight' ? 1 : 3)) % 4;
    state.order = os[j]; updateOrderUI(); document.querySelector(`#optOrder [data-order="${os[j]}"]`).focus(); update(true); e.preventDefault();
  });
  els.nOrder.addEventListener('input', () => { updateOrderUI(); update(false); });

  // ---------- keypad ----------
  INPUTS.forEach((i) => i.addEventListener('focus', () => { state.lastFocus = i; }));
  // on touch screens the keypad shows only while a field is being edited; it goes ~250 ms
  // after focus leaves so a tap on a key still lands
  const problemCard = document.querySelector('.problem');
  let kpTimer = null;
  const editingNow = () => { const a = document.activeElement; return !!a && problemCard.contains(a) && a.matches('input[type="text"], .keypad button'); };
  // focus landing on Differentiate or the mode switch ends editing at once (some phones focus buttons)
  problemCard.addEventListener('focusin', () => { clearTimeout(kpTimer); problemCard.classList.toggle('editing', editingNow()); });
  problemCard.addEventListener('focusout', () => { clearTimeout(kpTimer); kpTimer = setTimeout(() => { if (!editingNow()) problemCard.classList.remove('editing'); }, 250); });
  $('keypad').addEventListener('mousedown', (e) => { if (e.target.closest('button')) e.preventDefault(); });
  $('keypad').addEventListener('click', (e) => {
    const b = e.target.closest('button');
    if (!b) return;
    let target = state.lastFocus && state.lastFocus !== els.v && !state.lastFocus.closest('[hidden]') ? state.lastFocus : (state.mode === 'param' ? els.xs : els.expr);
    const ins = b.dataset.ins, close = b.dataset.close || '';
    const s = target.selectionStart ?? target.value.length, en = target.selectionEnd ?? s;
    const sel = target.value.slice(s, en);
    target.value = target.value.slice(0, s) + ins + sel + close + target.value.slice(en);
    const caret = s + ins.length + sel.length + (sel ? close.length : 0);
    target.focus();
    target.setSelectionRange(caret, caret);
    update(false);
  });

  // ---------- examples ----------
  let exTab = 0;
  const TABS = () => [...EXAMPLES.map((g) => g.name), 'Recent'];
  function renderTabs() {
    $('exTabs').innerHTML = TABS().map((t, i) => `<button type="button" role="tab" id="tab${i}" aria-selected="${i === exTab}" aria-controls="exList" tabindex="${i === exTab ? 0 : -1}">${esc(t)}</button>`).join('');
    renderExamples();
  }
  function itemTex(it) {
    try {
      const at = (s) => PR.astTex(PR.parse(s));
      if (it.mode === 'param') return `x = ${at(it.xs)},\\ y = ${at(it.ys)}` + (it.at ? `\\ \\text{at } t = ${at(it.at)}` : '');
      if (it.mode === 'implicit') { const { L, R } = SV.splitEq(it.expr); return `${at(L)} = ${at(R)}` + (it.p0 ? `\\ \\text{at } (${at(it.p0)}, ${at(it.p1)})` : ''); }
      const p = SV.preview(it.expr);
      if (it.mode === 'partial') { const vs = ['x', 'y', 'z'].filter((q) => PR.vars(p.tree).has(q)); return `f(${vs.join(',')}) = ${p.tex}`; }
      const n = it.order === 'n' ? it.n : +(it.order || 1);
      const op = n > 1 ? `\\frac{d^{${n}}}{d${dvar(p.x)}^{${n}}}` : `\\frac{d}{d${dvar(p.x)}}`;
      if (it.mode === 'point') return `\\left.${op}\\left[${p.tex}\\right]\\right|_{${dvar(p.x)} = ${at(it.at)}}`;
      return `${op}\\left[${p.tex}\\right]`;
    } catch (e) { return '\\text{' + (it.expr || '') + '}'; }
  }
  function itemLabel(it) {
    if (it.mode === 'param') return `Parametric: x = ${it.xs}, y = ${it.ys}`;
    if (it.mode === 'implicit') return `Implicit: ${it.expr}`;
    if (it.mode === 'partial') return `Partial derivatives of ${it.expr}`;
    if (it.mode === 'point') return `Derivative of ${it.expr} at ${it.at}`;
    const n = it.order === 'n' ? it.n : +(it.order || 1);
    return `${n > 1 ? SV.ordName(n) + ' derivative' : 'Derivative'} of ${it.expr}`;
  }
  function renderExamples() {
    const items = exTab < EXAMPLES.length ? EXAMPLES[exTab].items : state.recent;
    $('exList').setAttribute('aria-labelledby', 'tab' + exTab);
    if (!items.length) { $('exList').innerHTML = '<p class="empty">Problems you solve will appear here.</p>'; return; }
    $('exList').innerHTML = items.map((it, i) => `<button type="button" data-i="${i}" aria-label="${esc(itemLabel(it))}">${K('\\displaystyle ' + itemTex(it))}</button>`).join('');
  }
  $('exTabs').addEventListener('click', (e) => {
    const b = e.target.closest('button'); if (!b) return;
    exTab = [...$('exTabs').children].indexOf(b); renderTabs(); $('tab' + exTab).focus();
  });
  $('exTabs').addEventListener('keydown', (e) => {
    const n = TABS().length;
    if (e.key === 'ArrowRight' || e.key === 'ArrowLeft') {
      exTab = (exTab + (e.key === 'ArrowRight' ? 1 : n - 1)) % n; renderTabs(); $('tab' + exTab).focus(); e.preventDefault();
    }
  });
  $('exList').addEventListener('click', (e) => {
    const b = e.target.closest('button[data-i]'); if (!b) return;
    const items = exTab < EXAMPLES.length ? EXAMPLES[exTab].items : state.recent;
    loadProblem(items[+b.dataset.i]);
    if (window.matchMedia('(max-width: 900px)').matches) document.querySelector('.problem').scrollIntoView({ behavior: 'smooth', block: 'start' });
  });
  function loadProblem(it) {
    stash();
    const f = { ...DEFAULTS[it.mode], var: '', p0: '', p1: '', p2: '', at: '' };
    for (const k of ['expr', 'xs', 'ys', 'at', 'p0', 'p1', 'p2']) if (it[k] !== undefined) f[k] = it[k];
    if (it.mode === 'point' && !f.at) f.at = '1';
    state.fields[it.mode] = f;
    if (it.mode === 'derivative') { state.order = it.order || '1'; if (it.n) els.nOrder.value = it.n; }
    setMode(it.mode, { stash: false, followTab: false });
    update(true);
  }

  // ---------- input handling ----------
  function update(now) {
    clearTimeout(state.timer);
    renderPreview();
    if (now) solveNow();
    else state.timer = setTimeout(solveNow, 450);
  }
  function setStale(on) { document.querySelectorAll('.answer, .graph, .working').forEach((c) => c.classList.toggle('stale', on)); }
  function showMsg(text, kind) {
    els.msg.textContent = text || '';
    els.msg.className = 'msg' + (kind ? ' ' + kind : '');
  }
  function clearBad() { INPUTS.forEach((i) => i.classList.remove('bad')); }
  function valTex(s) { try { return PR.astTex(PR.parse(s)); } catch (e) { return '\\square'; } }
  function previewTex() {
    const m = state.mode;
    if (m === 'param') {
      const xs = els.xs.value.trim(), ys = els.ys.value.trim();
      if (!xs && !ys) return null;
      const t = (s) => (s ? PR.astTex(PR.parse(SV.cleanFn(s).s)) : '\\square');
      return `x = ${t(xs)},\\quad y = ${t(ys)}`;
    }
    const src = els.expr.value.trim();
    if (!src) return null;
    if (m === 'implicit') {
      const { L, R, had } = SV.splitEq(src);
      const lt = L ? PR.astTex(PR.parse(L)) : '\\square';
      const rt = had ? (R ? PR.astTex(PR.parse(R)) : '\\square') : '0';
      return `${lt} = ${rt}`;
    }
    const p = SV.preview(src, els.v.value.trim());
    if (m === 'partial') {
      let vs = ['x', 'y', 'z'].filter((q) => PR.vars(p.tree).has(q));
      if (!vs.length) vs = [...PR.vars(p.tree)].sort().slice(0, 2);
      if (!vs.length) vs = ['x', 'y'];
      $('fname').innerHTML = `<i>f</i><span class="up">(</span>${vs.map((q) => `<i>${esc(vtxt(q))}</i>`).join('<span class="up">, </span>')}<span class="up">) =</span>`;
      $('pairLabel').innerHTML = `at (${vs.map((q) => `<i>${esc(vtxt(q))}</i>`).join(', ')}) =`;
      $('p2wrap').hidden = vs.length < 3;
      els.p0.setAttribute('aria-label', `${vtxt(vs[0])} coordinate`); els.p1.setAttribute('aria-label', `${vtxt(vs[1] || 'y')} coordinate`);
      els.p0.placeholder = vtxt(vs[0]); els.p1.placeholder = vtxt(vs[1] || 'y');
      return `f(${vs.map(dvar).join(', ')}) = ${p.tex}`;
    }
    if (!els.v.value.trim()) els.v.placeholder = vtxt(p.x);
    $('atLabel').innerHTML = `at <i>${esc(vtxt(p.x))}</i> =`;
    const n = orderN();
    const op = n > 1 ? `\\frac{d^{${state.order === 'n' ? n : n}}}{d${dvar(p.x)}^{${n}}}` : `\\frac{d}{d${dvar(p.x)}}`;
    if (m === 'point') return `\\left.${op}\\left[${p.tex}\\right]\\right|_{${dvar(p.x)} = ${els.at.value.trim() ? valTex(els.at.value) : '\\square'}}`;
    return `${op}\\left[${p.tex}\\right]`;
  }
  // the variable a half-typed expression is most likely in: the first of x, t, θ, … standing alone
  function guessVarLabels(src) {
    const text = String(src || '').toLowerCase().replace(/θ/g, ' theta ');
    const v = ['x', 't', 'theta', 'u', 'z', 's', 'r', 'v', 'w', 'y'].find((c) => new RegExp(`(^|[^a-z])${c}([^a-z]|$)`).test(text)) || 'x';
    if (!els.v.value.trim()) els.v.placeholder = vtxt(v);
    $('atLabel').innerHTML = `at <i>${esc(vtxt(v))}</i> =`;
  }
  function renderPreview() {
    clearTimeout(state.errTimer);
    els.preview.classList.remove('fade-l', 'fade-r');
    clearBad();
    if (state.mode === 'implicit') { $('pairLabel').innerHTML = 'at (<i>x</i>, <i>y</i>) ='; $('p2wrap').hidden = true; els.p0.placeholder = 'x'; els.p1.placeholder = 'y'; }
    if (state.mode === 'param') { $('atLabel').innerHTML = 'at <i>t</i> ='; }
    let tex;
    try { tex = previewTex(); }
    catch (e) {
      // the d/d□ hint and the "at x =" label follow the text even when it doesn't parse yet
      if (state.mode === 'derivative' || state.mode === 'point') guessVarLabels(els.expr.value);
      els.preview.classList.add('empty');
      els.preview.textContent = e.incomplete ? 'Waiting for the rest of the expression…' : 'This can’t be read yet. See the note below.';
      setStale(true);
      const focusEl = document.activeElement;
      const typing = INPUTS.includes(focusEl);
      const bad = state.mode === 'param' ? (focusEl === els.ys ? els.ys : els.xs) : els.expr;
      if (e.incomplete && typing) { showMsg('Keep typing…'); state.errTimer = setTimeout(() => { showMsg(e.message, 'error'); bad.classList.add('bad'); }, 1400); }
      else if (typing) { showMsg(''); state.errTimer = setTimeout(() => { showMsg(e.message, 'error'); bad.classList.add('bad'); }, 850); }
      else { showMsg(e.message, 'error'); bad.classList.add('bad'); }
      return null;
    }
    if (!tex) {
      if (state.mode === 'derivative' || state.mode === 'point') guessVarLabels('');
      els.preview.classList.add('empty');
      els.preview.innerHTML = state.mode === 'implicit' ? 'Your equation will appear here as it is read.' : 'Your function will appear here as it is read.';
      showMsg('');
      return null;
    }
    els.preview.classList.remove('empty');
    els.preview.innerHTML = K(tex, true);
    setFade(els.preview); // a long problem scrolls sideways: fade the cut-off side
    showMsg('');
    return tex;
  }
  INPUTS.forEach((i) => {
    i.addEventListener('input', () => update(false));
    i.addEventListener('keydown', (e) => { if (e.key === 'Enter') { e.preventDefault(); update(true); } });
    i.addEventListener('blur', () => { if (els.msg.textContent === 'Keep typing…') renderPreview(); });
  });
  els.nOrder.addEventListener('keydown', (e) => { if (e.key === 'Enter') { e.preventDefault(); update(true); } });
  $('solveBtn').addEventListener('click', () => {
    update(true);
    // touch screens: Differentiate ends editing, so the keypad closes and the answer has room
    if (window.matchMedia('(pointer: coarse)').matches) { clearTimeout(kpTimer); problemCard.classList.remove('editing'); if (INPUTS.includes(document.activeElement)) document.activeElement.blur(); }
  });

  // ---------- solving ----------
  function currentInput() {
    const m = state.mode;
    if (m === 'derivative') return { mode: m, expr: els.expr.value, variable: els.v.value.trim(), order: orderN() };
    if (m === 'point') return { mode: m, expr: els.expr.value, variable: els.v.value.trim(), at: els.at.value };
    if (m === 'implicit') return { mode: m, expr: els.expr.value, px: els.p0.value, py: els.p1.value };
    if (m === 'param') return { mode: m, xs: els.xs.value, ys: els.ys.value, at: els.at.value };
    return { mode: m, expr: els.expr.value, pt: [els.p0.value, els.p1.value, els.p2.value] };
  }
  const ICON_OK = '<svg viewBox="0 0 20 20" aria-hidden="true"><circle cx="10" cy="10" r="8"/><path d="M6.5 10.2l2.4 2.4 4.6-5"/></svg>';
  const ICON_WARN = '<svg viewBox="0 0 20 20" aria-hidden="true"><path d="M10 3l8 14H2z"/><path d="M10 8.5v3.8M10 14.6v.2"/></svg>';
  const ICON_INFO = '<svg viewBox="0 0 20 20" aria-hidden="true"><circle cx="10" cy="10" r="8"/><path d="M10 9v5M10 6.2v.2"/></svg>';
  function solveNow(opts = {}) {
    clearTimeout(state.timer);
    let r;
    try { r = SV.solve(currentInput()); }
    catch (e) {
      if (e instanceof SV.InputError || e instanceof PR.ParseError) {
        const fieldEl = e.field ? els[{ expr: 'expr', variable: 'v', xs: 'xs', ys: 'ys', at: 'at', px: 'p0', py: 'p1', pt0: 'p0', pt1: 'p1', pt2: 'p2' }[e.field]] : null;
        const typing = INPUTS.includes(document.activeElement);
        if (!(e.incomplete && typing)) { showMsg(e.message, 'error'); if (fieldEl) fieldEl.classList.add('bad'); }
        setStale(true);
        return;
      }
      console.error(e);
      showMsg('Something went wrong while differentiating this one. Try writing it another way.', 'error');
      return;
    }
    setStale(false);
    if (r.empty) { state.result = null; renderEmpty(); save(); return; }
    const sameProblem = state.result && state.result.mode === r.mode && key(state.result) === key(r);
    state.result = r;
    if (!sameProblem && !opts.keepView) { state.view = null; state.statCache = null; }
    renderAnswer(r);
    if (!opts.skipSteps) renderSteps(r);
    drawGraph();
    if (!opts.skipSteps) remember();
    save();
  }
  function key(r) { return r.mode + '|' + (r.f ? C.key(r.f) : r.F ? C.key(r.F) : r.X ? C.key(r.X) + C.key(r.Y) : ''); }
  function renderEmpty() {
    els.ansMath.dataset.tex = '';
    const what = { implicit: 'Type an equation in x and y, or pick an example.', param: 'Type x and y in terms of t, or pick an example.' }[state.mode] || 'Type a function, or pick an example.';
    els.ansMath.innerHTML = `<span class="placeholder">${what}</span>`;
    els.ansMore.innerHTML = ''; els.ansText.textContent = ''; els.checks.innerHTML = ''; els.ansActions.hidden = true;
    markScroll(els.ansMath, '');
    els.steps.innerHTML = ''; els.toggleAll.hidden = true; els.legend.innerHTML = ''; els.stats.innerHTML = ''; els.gHint.textContent = '';
    drawGraph();
  }
  function addCheck(kind, html) {
    const icon = kind === 'ok' ? ICON_OK : kind === 'warn' ? ICON_WARN : ICON_INFO;
    els.checks.insertAdjacentHTML('beforeend', `<p class="check ${kind}">${icon}<span>${html}</span></p>`);
  }
  const ap = (t) => (/\\frac|\\sqrt/.test(t) ? `\\left(${t}\\right)` : `(${t})`);
  const aTxt = (a) => (/^-?[\d.]+$/.test(a.tex) ? a.tex : C.txt(a.e));
  const approxPart = (q) => (q && q.approx ? ' \\approx ' + q.approx : '');
  const plainApprox = (q) => (q && q.approx ? ' ≈ ' + (q.approxTxt || C.fmtNum(q.v)) : '');
  // "=" or "≈" (the shown digits are rounded), and the value's plain text
  const eqT = (q) => (q && q.eq) || '=';
  const eqP = (q) => (q && q.eqTxt) || '=';
  // a derivative whose coefficients are shown rounded (10 figures of a 40-digit integer) is "≈"
  const fEqT = (s) => (s && s.approx ? '\\approx' : '=');
  const primeTxt = (k, x) => SV.primeLabel(k, 'f', x).replace(/\\theta/g, 'θ').replace(/\\(alpha|beta|phi|lambda|mu|omega)/g, (m, g) => ({ alpha: 'α', beta: 'β', phi: 'φ', lambda: 'λ', mu: 'μ', omega: 'ω' })[g]).replace(/\^\{\((\d+)\)\}/, '^($1)');
  const valTxt = (q) => (q && q.txt) || C.txt(q.e);
  function opTex(x, n) { return n > 1 ? `\\frac{d^{${n}}}{d${dvar(x)}^{${n}}}` : `\\frac{d}{d${dvar(x)}}`; }

  function renderAnswer(r) {
    els.checks.innerHTML = '';
    els.ansText.classList.remove('show');
    const more = []; // [label, tex, text]
    let main = '', copyMain = '', copyMainTex = '';
    const x = r.x || r.t || 'x';
    if (r.mode === 'derivative') {
      const n = r.order;
      main = `${opTex(x, n)}\\left[${r.fTex}\\right] ${fEqT(r.final)} ${r.final.tex}`;
      // from the second order on, the copied text says which derivative it is, like the lines below it
      copyMain = n > 1 ? `${primeTxt(n, x)} = ${r.final.txt}` : r.final.txt; copyMainTex = n > 1 ? `${SV.primeLabel(n, 'f', x)} ${fEqT(r.final)} ${r.final.tex}` : r.final.tex;
      if (n > 1) r.results.slice(0, -1).forEach((q) => more.push([`${SV.ordName(q.k)} derivative`, `${SV.primeLabel(q.k, 'f', x)} ${fEqT(q.simp)} ${q.simp.tex}`, `${primeTxt(q.k, x)} = ${q.simp.txt}`]));
    } else if (r.mode === 'point') {
      const xv = dvar(x);
      if (r.needPoint) {
        main = `f'(${xv}) = ${r.final.tex}`; copyMain = r.final.txt; copyMainTex = r.final.tex;
        addCheck('info', `Enter a value for ${esc(vtxt(x))} to get the gradient, tangent and normal there.`);
      } else if (r.undefinedAt) {
        main = `f${ap(r.a.tex)} \\text{ is undefined}`;
        addCheck('warn', md(r.undefinedWhy === 'hole' ? `$f$ is not defined at $${xv} = ${r.a.tex}$: the formula divides by $0$. The graph has a hole (a removable discontinuity)${r.holeLimit ? `, where $f(${xv}) \\to ${r.holeLimit.tex}$` : ''}, so it has no tangent line at that point.`
          : r.undefinedWhy === 'div0' ? `$f$ is not defined at $${xv} = ${r.a.tex}$: the formula divides by $0$, so the graph has no tangent line at that point.`
          : `$f$ is not defined at $${xv} = ${r.a.tex}$, so the graph has no tangent line at that point.`));
      } else if (r.notDiff) {
        main = `f'${ap(r.a.tex)} \\text{ does not exist}`;
        copyMain = `f'(${aTxt(r.a)}) does not exist`;
        addCheck('warn', md(`Not differentiable at $${xv} = ${r.a.tex}$: ${SV.describeKink(r.notDiff, x)}`));
        more.push(['Value', `f${ap(r.a.tex)} ${eqT(r.fa)} ${r.fa.tex}${approxPart(r.fa)}`, `f(${aTxt(r.a)}) ${eqP(r.fa)} ${valTxt(r.fa)}${plainApprox(r.fa)}`]);
        if (r.tangent && r.tangent.vertical) more.push(['Tangent', r.tangent.tex, 'tangent: ' + r.tangent.txt]);
        more.push(['Derivative', `f'(${xv}) = ${r.final.tex}`, `f'(${vtxt(x)}) = ${r.final.txt}`]);
      } else {
        main = `f'${ap(r.a.tex)} ${eqT(r.ma)} ${r.ma.tex}${approxPart(r.ma)}`;
        copyMain = `f'(${aTxt(r.a)}) ${eqP(r.ma)} ${valTxt(r.ma)}${plainApprox(r.ma)}`; copyMainTex = `f'${ap(r.a.tex)} ${eqT(r.ma)} ${r.ma.tex}`;
        // the point's decimal uses the same 10 figures as every other value
        const aDec = /^-?[\d.]+$/.test(r.a.tex) ? r.a.tex : SV.approxTex(r.a.v);
        more.push(['Point', `${eqT(r.fa) === '=' ? '' : '\\approx '}\\left(${r.a.tex},\\ ${r.fa.tex}\\right)${r.fa.approx ? ' \\approx \\left(' + aDec + ',\\ ' + r.fa.approx + '\\right)' : ''}`, `point: ${eqP(r.fa) === '=' ? '' : '≈ '}(${aTxt(r.a)}, ${valTxt(r.fa)})`]);
        more.push(['Tangent', r.tangent.tex, 'tangent: ' + r.tangent.txt]);
        more.push(['Normal', r.normal.tex, 'normal: ' + r.normal.txt]);
        more.push(['Derivative', `f'(${xv}) = ${r.final.tex}`, `f'(${vtxt(x)}) = ${r.final.txt}`]);
      }
    } else if (r.mode === 'implicit') {
      main = `\\frac{dy}{dx} = ${r.final.tex}`; copyMain = `dy/dx = ${r.final.txt}`; copyMainTex = `\\frac{dy}{dx} = ${r.final.tex}`;
      if (r.pt) {
        const at = `(${r.pt.x.tex},\\,${r.pt.y.tex})`;
        if (r.vertical) more.push(['At the point', `\\text{vertical tangent: } ${r.tangent.tex}`, 'tangent: ' + r.tangent.txt]);
        else if (r.m) {
          more.push(['At the point', `\\left.\\frac{dy}{dx}\\right|_{${at}} ${eqT(r.m)} ${r.m.tex}${approxPart(r.m)}`, `at (${els.p0.value.trim()}, ${els.p1.value.trim()}): dy/dx ${eqP(r.m)} ${valTxt(r.m)}${plainApprox(r.m)}`]);
          more.push(['Tangent', r.tangent.tex, 'tangent: ' + r.tangent.txt]);
          if (r.normal) more.push(['Normal', r.normal.tex, 'normal: ' + r.normal.txt]);
        }
      }
    } else if (r.mode === 'param') {
      const tv = dvar(r.t);
      main = `\\frac{dy}{dx} = ${r.final.tex}`; copyMain = `dy/dx = ${r.final.txt}`; copyMainTex = `\\frac{dy}{dx} = ${r.final.tex}`;
      more.push(['Second derivative', `\\frac{d^2y}{dx^2} = ${r.second.tex}`, `d2y/dx2 = ${r.second.txt}`]);
      if (r.t0 && r.undefinedAt) addCheck('warn', md(`$${r.undefinedAt}${ap(r.t0.tex)}$ is not defined, so there is no point on the curve there.`));
      else if (r.t0) {
        const ptAp = eqT(r.pt.x) !== '=' || eqT(r.pt.y) !== '=';
        more.push(['Point', `${tv} = ${r.t0.tex}:\\ ${ptAp ? '\\approx ' : ''}\\left(${r.pt.x.tex},\\ ${r.pt.y.tex}\\right)`, `at ${vtxt(r.t)} = ${aTxt(r.t0)}: ${ptAp ? '≈ ' : ''}(${valTxt(r.pt.x)}, ${valTxt(r.pt.y)})`]);
        if (r.vertical) more.push(['Tangent', `\\text{vertical: } ${r.tangent.tex}`, 'tangent: ' + r.tangent.txt]);
        else {
          more.push(['Gradient there', `\\frac{dy}{dx} ${eqT(r.m)} ${r.m.tex}${approxPart(r.m)}`, `dy/dx ${eqP(r.m)} ${valTxt(r.m)}${plainApprox(r.m)}`]);
          if (r.m2) more.push(['Second derivative there', `\\frac{d^2y}{dx^2} ${eqT(r.m2)} ${r.m2.tex}${approxPart(r.m2)}`, `d2y/dx2 ${eqP(r.m2)} ${valTxt(r.m2)}${plainApprox(r.m2)}`]);
          more.push(['Tangent', r.tangent.tex, 'tangent: ' + r.tangent.txt]);
        }
        if (r.normal) more.push(['Normal', r.normal.tex, 'normal: ' + r.normal.txt]);
      }
    } else if (r.mode === 'partial') {
      const rows = r.parts.map((p) => `${p.lab} &= ${p.simp.tex}`);
      main = `\\begin{aligned} ${rows.join(' \\\\ ')} \\end{aligned}`;
      copyMain = r.parts.map((p) => `∂f/∂${vtxt(p.v)} = ${p.simp.txt}`).join('\n'); copyMainTex = main;
      r.second.forEach((q, i) => more.push([i ? '' : 'Second order', `${q.lab} = ${q.simp.tex}`, `${q.lab.replace(/\\(theta|alpha|beta|phi|lambda|mu|omega)/g, (m0, g) => ({ theta: 'θ', alpha: 'α', beta: 'β', phi: 'φ', lambda: 'λ', mu: 'μ', omega: 'ω' })[g]).replace(/[{}]/g, '')} = ${q.simp.txt}`]));
      if (r.fUndefined) addCheck('warn', md(`$f$ is not defined at $(${r.pt.map((q) => q.tex).join(',\\,')})$, so it has no partial derivatives there.`));
      else if (r.ptVals && r.ptVals.some((q) => q.undef)) {
        const at = `(${r.pt.map((q) => q.tex).join(',\\,')})`;
        more.push(['At the point', r.parts.map((p, k) => `${p.lab}\\Big|_{${at}} ${r.ptVals[k].undef ? '=' : eqT(r.ptVals[k])} ${r.ptVals[k].tex}`).join(',\\quad '), r.parts.map((p, k) => `∂f/∂${vtxt(p.v)} ${r.ptVals[k].undef ? '=' : eqP(r.ptVals[k])} ${r.ptVals[k].undef ? 'not defined' : valTxt(r.ptVals[k])}`).join(', ')]);
        addCheck('warn', md(`${r.parts.filter((p, k) => r.ptVals[k].undef).map((p) => '$' + p.lab + '$').join(' and ')} can't be evaluated at $${at}$, so there is no gradient vector there.`));
      } else if (r.ptVals) {
        const at = `(${r.pt.map((q) => q.tex).join(',\\,')})`;
        more.push(['At the point', r.parts.map((p, k) => `${p.lab}\\Big|_{${at}} ${eqT(r.ptVals[k])} ${r.ptVals[k].tex}`).join(',\\quad '), r.parts.map((p, k) => `∂f/∂${vtxt(p.v)} ${eqP(r.ptVals[k])} ${valTxt(r.ptVals[k])}`).join(', ')]);
        const gAp = r.ptVals.some((q) => eqT(q) !== '=');
        more.push(['Gradient', `\\nabla f${at} ${gAp ? '\\approx' : '='} \\left(${r.ptVals.map((q) => q.tex).join(',\\ ')}\\right)`, `grad f ${gAp ? '≈' : '='} (${r.ptVals.map((q) => valTxt(q)).join(', ')})`]);
      }
    }
    setAns(main);
    els.ansMore.innerHTML = more.map(([l, t]) => `<dt>${esc(l)}</dt><dd>${K(t)}</dd>`).join('');
    const textLines = [copyMain, ...more.map((m) => m[2])].filter(Boolean);
    const texLines = [copyMainTex, ...more.map((m) => m[1])].filter(Boolean);
    state.copy = copyMain ? { text: textLines.join('\n'), tex: texLines.join(' \\\\\n') } : null;
    els.ansText.textContent = state.copy ? state.copy.text : '';
    els.ansActions.hidden = !state.copy;
    renderChecks(r);
    fitAnswer();
  }
  function renderChecks(r) {
    const c = r.check;
    if (c && !(r.mode === 'point' && (r.needPoint || r.undefinedAt))) {
      const n = c.good;
      if (c.ok) {
        const what = {
          derivative: r.order > 1 ? `each of the ${r.order} derivatives matches a numerical central difference` : 'matches a numerical central difference',
          point: 'the derivative matches a numerical central difference', implicit: 'matches −F<sub>x</sub>/F<sub>y</sub> computed numerically',
          param: 'dy/dx and d²y/dx² match numerical differences', partial: 'each partial derivative matches a numerical central difference',
        }[r.mode];
        addCheck('ok', `Checked numerically: ${what} at ${n} points.`);
      } else if (c.bad) {
        const where = c.badAt !== null && c.badAt !== undefined ? ` near ${esc(vtxt(r.x || 'x'))} = ${esc(C.fmtNum(c.badAt, 4))}` : '';
        addCheck('warn', `The numerical check disagreed${where}, so treat this answer with care.`);
      } else addCheck('warn', 'The numerical check could not find enough points where the function is defined, so this answer is unchecked.');
    }
    if (r.params && r.params.length) addCheck('info', md(`${r.params.length > 1 ? 'Letters' : 'The letter'} ${r.params.map((p) => '$' + dvar(p) + '$').join(', ')} ${r.params.length > 1 ? 'are' : 'is'} treated as ${r.params.length > 1 ? 'constants' : 'a constant'}.`));
    if (r.mode === 'derivative' && r.kinks && r.kinks.length) {
      for (const k of r.kinks.slice(0, 3)) addCheck('warn', md(`Not differentiable at $${dvar(r.x)} = ${k.xE ? C.tex(k.xE) : SV.approxTex(k.x, 5)}$: ${SV.describeKink(k, r.x)}`));
      if (r.kinks.length > 3) addCheck('warn', `…and at ${r.kinks.length - 3} more point${r.kinks.length > 4 ? 's' : ''}.`);
    }
    (r.notes || []).forEach((n) => addCheck(n.kind, md(n.text)));
    if (r.mode === 'partial' && r.mixedSame === false) addCheck('warn', 'The mixed partial derivatives differ somewhere, which happens only where the function is not smooth.');
  }
  function setAns(tex) { els.ansMath.dataset.tex = tex; els.ansMath.innerHTML = K(tex, true); }
  function fitAnswer() { fitAnswerLines(); markScroll(els.ansMath, 'Answer, scrolls sideways'); els.ansMore.querySelectorAll('dd').forEach((dd) => markScroll(dd, 'Result, scrolls sideways')); }
  // a line wider than its box scrolls sideways: fade only the side(s) with more to see, and let
  // the keyboard reach it
  function setFade(m) {
    const over = m.scrollWidth > m.clientWidth + 1;
    m.classList.toggle('fade-r', over && Math.ceil(m.scrollLeft + m.clientWidth) < m.scrollWidth - 2);
    m.classList.toggle('fade-l', over && m.scrollLeft > 2);
  }
  function markScroll(m, label) {
    const over = m.scrollWidth > m.clientWidth + 1;
    setFade(m);
    if (over) { m.tabIndex = 0; m.setAttribute('role', 'region'); m.setAttribute('aria-label', label); }
    else { m.removeAttribute('tabindex'); m.removeAttribute('role'); m.removeAttribute('aria-label'); }
  }
  function markScrollers() { els.steps.querySelectorAll('.step .m').forEach((m) => markScroll(m, 'Working line, scrolls sideways')); }
  const onScroll = (e) => { const m = e.target; if (m.classList && (m.matches('.step .m') || m === els.ansMath || m.matches('.ans-more dd'))) setFade(m); };
  els.steps.addEventListener('scroll', onScroll, true);
  els.steps.addEventListener('scrollend', onScroll, true);
  els.ansMath.addEventListener('scroll', onScroll);
  els.preview.addEventListener('scroll', () => setFade(els.preview));
  els.ansMore.addEventListener('scroll', onScroll, true);
  window.addEventListener('resize', () => { clearTimeout(markScrollers.t); markScrollers.t = setTimeout(() => { markScrollers(); fitAnswer(); setFade(els.preview); }, 150); });
  function fitAnswerLines() {
    const box = els.ansMath;
    const tex = box.dataset.tex;
    if (!tex || !box.clientWidth) return;
    box.innerHTML = K(tex, true);
    if (box.scrollWidth <= box.clientWidth + 1) return;
    if (tex.startsWith('\\begin{aligned}')) {
      const rows = tex.replace(/^\\begin\{aligned\}|\\end\{aligned\}$/g, '').split('\\\\').map((q) => q.replace('&=', '=').trim());
      box.innerHTML = `<span class="wrapmath">${rows.map((q) => `<span class="wrow">${K('\\displaystyle ' + q, false)}</span>`).join('')}</span>`;
      return;
    }
    const i = tex.indexOf(' = ');
    if (i < 0) return;
    const parts = tex.slice(i + 3).split(/ (?=\\approx )/);
    box.innerHTML = K(`\\begin{aligned} &${tex.slice(0, i)} \\\\ &= ${parts.join(' \\\\ &')} \\end{aligned}`, true);
    if (box.scrollWidth <= box.clientWidth + 1) return;
    // still too wide: inline maths can wrap after + and − signs
    box.innerHTML = `<span class="wrapmath">${K('\\displaystyle ' + tex, false)}</span>`;
  }

  // ---------- working ----------
  function stepHTML(st, depth) {
    let h = `<li class="step"><span class="rule">${esc(st.rule)}</span>`;
    for (const it of st.items) {
      if (it.p) h += `<p>${md(it.p)}</p>`;
      else if (it.m) h += `<div class="m">${K(it.m, true)}</div>`;
      else if (it.s) {
        const open = depth < 1;
        const id = 'sb' + (++stepHTML.n);
        h += `<div class="sub"><button type="button" class="sub-toggle" aria-expanded="${open}" aria-controls="${id}"><svg viewBox="0 0 14 14" aria-hidden="true"><path d="M3 5l4 4 4-4"/></svg><span>${open ? 'Hide' : 'Show'} working: ${esc(it.s.rule.toLowerCase())}</span></button>` +
          `<div class="sub-body" id="${id}"${open ? '' : ' hidden'}><ol class="steps">${stepHTML(it.s, depth + 1)}</ol></div></div>`;
      }
    }
    return h + '</li>';
  }
  stepHTML.n = 0;
  function renderSteps(r) {
    stepHTML.n = 0;
    let h = (r.steps || []).map((s) => stepHTML(s, 0)).join('');
    if (r.mode === 'derivative' || (r.mode === 'point' && r.needPoint)) {
      const x = r.x, n = r.order || 1;
      h += `<li class="step"><span class="rule">Answer</span><div class="m">${K(`${opTex(x, n)}\\left[${r.fTex}\\right] ${fEqT(r.final)} ${r.final.tex}`, true)}</div></li>`;
    }
    if (!h) h = '<li class="step notice">No working to show yet.</li>';
    els.steps.innerHTML = h;
    els.toggleAll.hidden = !els.steps.querySelector('.sub-toggle');
    state.showAll = true;
    els.toggleAll.textContent = 'Collapse all';
    markScrollers();
  }
  els.steps.addEventListener('click', (e) => {
    const b = e.target.closest('.sub-toggle'); if (!b) return;
    setSub(b, b.getAttribute('aria-expanded') !== 'true');
  });
  function setSub(b, open) {
    b.setAttribute('aria-expanded', String(open));
    $(b.getAttribute('aria-controls')).hidden = !open;
    const sp = b.querySelector('span');
    sp.textContent = sp.textContent.replace(/^(Hide|Show)/, open ? 'Hide' : 'Show');
    if (open) markScrollers();
  }
  els.toggleAll.addEventListener('click', () => {
    state.showAll = !state.showAll;
    els.steps.querySelectorAll('.sub-toggle').forEach((b) => setSub(b, state.showAll));
    els.toggleAll.textContent = state.showAll ? 'Collapse all' : 'Expand all';
  });

  // ---------- copy ----------
  function toast(t) {
    const el = $('toast'); el.textContent = t; el.hidden = false;
    clearTimeout(toast.t); toast.t = setTimeout(() => { el.hidden = true; }, 1600);
  }
  async function copy(text) {
    try { await navigator.clipboard.writeText(text); toast('Copied'); }
    catch (e) {
      els.ansText.textContent = text;
      els.ansText.classList.add('show');
      const rg = document.createRange(); rg.selectNodeContents(els.ansText);
      const s = window.getSelection(); s.removeAllRanges(); s.addRange(rg);
      toast('Press Ctrl+C or ⌘C to copy the selected text');
    }
  }
  $('copyText').addEventListener('click', () => state.copy && copy(state.copy.text));
  $('copyTex').addEventListener('click', () => state.copy && copy(state.copy.tex));

  // ---------- recent ----------
  function remember() {
    const m = state.mode, it = { mode: m };
    for (const k of FIELD_IDS[m]) if (k !== 'v' && els[k].value.trim()) it[k] = els[k].value.trim();
    if (m === 'derivative' && state.order !== '1') { it.order = state.order; if (state.order === 'n') it.n = orderN(); }
    if (!(it.expr || it.xs)) return;
    const j = JSON.stringify(it);
    state.recent = [it, ...state.recent.filter((q) => JSON.stringify(q) !== j)].slice(0, 8);
    if (exTab === EXAMPLES.length) renderExamples();
  }

  // ---------- graph ----------
  const css = (n) => getComputedStyle(document.documentElement).getPropertyValue(n).trim();
  function niceStep(span, px) {
    const raw = span / Math.max(2, px / 80);
    const p = Math.pow(10, Math.floor(Math.log10(raw)));
    const m = raw / p;
    return (m < 1.5 ? 1 : m < 3.5 ? 2 : m < 7.5 ? 5 : 10) * p;
  }
  const SUP = { '0': '⁰', '1': '¹', '2': '²', '3': '³', '4': '⁴', '5': '⁵', '6': '⁶', '7': '⁷', '8': '⁸', '9': '⁹', '-': '⁻' };
  function fmtTick(v, st) {
    if (Math.abs(v) < st * 1e-6) return '0';
    // past six digits (or below 0.0001) use m×10ⁿ, so long labels don't run into each other and
    // tiny ones never show as computer notation (1e-8)
    if (Math.abs(v) >= 1e6 || Math.abs(v) < 1e-4) {
      const E = Math.floor(Math.log10(Math.abs(v)) + 1e-9);
      const d = Math.min(6, Math.max(0, E - Math.floor(Math.log10(st) + 1e-9)));
      const m = +(v / Math.pow(10, E)).toFixed(d);
      return ((m === 1 ? '' : m === -1 ? '-' : m + '×') + '10' + String(E).replace(/./g, (c) => SUP[c])).replace('-', '−');
    }
    const dd = Math.max(0, -Math.floor(Math.log10(st) + 1e-9));
    return (+v.toFixed(dd)).toString().replace('-', '−');
  }
  const pctl = (arr, p) => arr[Math.min(arr.length - 1, Math.max(0, Math.floor(arr.length * p)))];
  function envOf(r) { const e = {}; (r.params || []).forEach((p, i) => { e[p] = 1.3 + 0.37 * i; }); return e; }
  function fnsFor(r) {
    const env = envOf(r);
    if (r.mode === 'derivative' || r.mode === 'point') {
      const x = r.x;
      return { f: SV.fnOf(r.f, x, { ...env }), d1: SV.fnOf(r.d1, x, { ...env }), dn: r.mode === 'derivative' && r.order > 1 ? SV.fnOf(r.dn, x, { ...env }) : null };
    }
    if (r.mode === 'implicit') return { F: (a, b) => C.evalN(r.F, { ...env, x: a, y: b }) };
    if (r.mode === 'param') return { X: SV.fnOf(r.X, r.t, { ...env }), Y: SV.fnOf(r.Y, r.t, { ...env }) };
    if (r.mode === 'partial') {
      const [a, b] = r.vars;
      if (r.vars.length === 1) return { f: SV.fnOf(r.f, a, { ...env }), d1: SV.fnOf(r.parts[0].simp.e, a, { ...env }) };
      if (r.vars.length === 2) return { f2: (p, q) => C.evalN(r.f, { ...env, [a]: p, [b]: q }) };
    }
    return {};
  }
  const equalAspect = (r) => r.mode === 'implicit' || r.mode === 'param' || (r.mode === 'partial' && r.vars.length === 2);
  function paramRange(r) {
    const hasTrig = (e) => /(sin|cos|tan|sec|csc|cot)\(/.test(C.key(e));
    let a = -3, b = 3;
    if (hasTrig(r.X) || hasTrig(r.Y)) { a = 0; b = 2 * Math.PI; }
    if (r.t0 && Number.isFinite(r.t0.v)) { if (r.t0.v < a) a = r.t0.v - 1; if (r.t0.v > b) b = r.t0.v + 1; }
    return [a, b];
  }
  function fitAspect(v, W, H) {
    const cx = (v.x0 + v.x1) / 2, cy = (v.y0 + v.y1) / 2;
    let w = v.x1 - v.x0, h = v.y1 - v.y0;
    if (w / h > W / H) h = w * H / W; else w = h * W / H;
    return { x0: cx - w / 2, x1: cx + w / 2, y0: cy - h / 2, y1: cy + h / 2 };
  }
  function autoView(r, fns, W, H) {
    if (r.mode === 'derivative' || r.mode === 'point' || (r.mode === 'partial' && r.vars.length === 1)) {
      let x0 = -5, x1 = 5;
      let nan = 0, n = 0;
      for (let t = -6; t < 0; t += 0.25) { n++; if (!Number.isFinite(fns.f(t))) nan++; }
      if (nan / n > 0.5) { x0 = -0.6; x1 = 8; }
      if (r.a && Number.isFinite(r.a.v) && (r.a.v < x0 + 0.1 * (x1 - x0) || r.a.v > x1 - 0.1 * (x1 - x0))) { x0 = r.a.v - 5; x1 = r.a.v + 5; }
      const ys = [];
      for (let i = 0; i <= 400; i++) {
        const t = x0 + (x1 - x0) * i / 400;
        for (const g of [fns.f, fns.d1]) { const y = g(t); if (Number.isFinite(y)) ys.push(y); }
      }
      ys.sort((p, q) => p - q);
      let y0 = -1, y1 = 1;
      if (ys.length) {
        y0 = Math.min(pctl(ys, 0.05), 0); y1 = Math.max(pctl(ys, 0.95), 0);
        // keep the interesting points (stationary points, the chosen point, the origin) readable
        const key = [0];
        if (r.fa && Number.isFinite(r.fa.v)) key.push(r.fa.v);
        if (r.mode !== 'partial') { try { SV.stationary(r, x0, x1, 8).forEach((s) => key.push(s.y)); } catch (e) { /* ignore */ } }
        const kl = Math.min(...key), kh = Math.max(...key), cap = Math.max(6, 4 * (kh - kl));
        if (y1 - y0 > cap) { const mid = (kl + kh) / 2; y0 = Math.max(y0, mid - cap / 2); y1 = Math.min(y1, mid + cap / 2); if (y1 - y0 < cap) { if (y0 > mid - cap / 2) y1 = y0 + cap; else y0 = y1 - cap; } }
        if (y1 - y0 < 1e-9) { y0 -= 1; y1 += 1; }
        const m = (y1 - y0) * 0.14; y0 -= m; y1 += m;
      }
      return { x0, x1, y0, y1 };
    }
    if (r.mode === 'implicit') {
      const pts = [];
      const N = 90, R = 12;
      const val = [];
      for (let i = 0; i <= N; i++) { val[i] = []; for (let j = 0; j <= N; j++) val[i][j] = fns.F(-R + 2 * R * i / N, -R + 2 * R * j / N); }
      for (let i = 0; i < N; i++) for (let j = 0; j < N; j++) {
        const a = val[i][j], b = val[i + 1][j], c = val[i][j + 1];
        if ((Number.isFinite(a) && Number.isFinite(b) && a * b <= 0) || (Number.isFinite(a) && Number.isFinite(c) && a * c <= 0)) pts.push([-R + 2 * R * (i + 0.5) / N, -R + 2 * R * (j + 0.5) / N]);
      }
      let v = { x0: -6, x1: 6, y0: -6, y1: 6 };
      // a curve that runs off to infinity (the folium's asymptote, xy = 1) is framed on its part near
      // the origin and the chosen point, so a small loop is not lost in a long branch
      const far = pts.some((p) => Math.max(Math.abs(p[0]), Math.abs(p[1])) > 0.9 * R);
      const C0 = r.pt && Number.isFinite(r.pt.x.v) && Number.isFinite(r.pt.y.v) ? [r.pt.x.v, r.pt.y.v] : [0, 0];
      const near = pts.filter((p) => Math.max(Math.abs(p[0] - C0[0]), Math.abs(p[1] - C0[1])) <= 6);
      if (far && near.length > 3) pts.splice(0, pts.length, ...near);
      if (pts.length > 3) {
        const xs = pts.map((p) => p[0]).sort((p, q) => p - q), ys = pts.map((p) => p[1]).sort((p, q) => p - q);
        let x0 = pctl(xs, 0.02), x1 = pctl(xs, 0.98), y0 = pctl(ys, 0.02), y1 = pctl(ys, 0.98);
        if (r.pt) { x0 = Math.min(x0, r.pt.x.v); x1 = Math.max(x1, r.pt.x.v); y0 = Math.min(y0, r.pt.y.v); y1 = Math.max(y1, r.pt.y.v); }
        x0 = Math.min(x0, 0); y0 = Math.min(y0, 0); x1 = Math.max(x1, 0); y1 = Math.max(y1, 0);
        const px = Math.max((x1 - x0) * 0.15, 0.8), py = Math.max((y1 - y0) * 0.15, 0.8);
        v = { x0: x0 - px, x1: x1 + px, y0: y0 - py, y1: y1 + py };
      }
      return fitAspect(v, W, H);
    }
    if (r.mode === 'param') {
      const [a, b] = paramRange(r);
      const xs = [], ys = [];
      for (let i = 0; i <= 600; i++) { const t = a + (b - a) * i / 600, X = fns.X(t), Y = fns.Y(t); if (Number.isFinite(X) && Number.isFinite(Y)) { xs.push(X); ys.push(Y); } }
      let v = { x0: -3, x1: 3, y0: -3, y1: 3 };
      if (xs.length > 3) {
        xs.sort((p, q) => p - q); ys.sort((p, q) => p - q);
        let x0 = pctl(xs, 0.02), x1 = pctl(xs, 0.98), y0 = pctl(ys, 0.02), y1 = pctl(ys, 0.98);
        x0 = Math.min(x0, 0); y0 = Math.min(y0, 0); x1 = Math.max(x1, 0); y1 = Math.max(y1, 0);
        const px = Math.max((x1 - x0) * 0.14, 0.5), py = Math.max((y1 - y0) * 0.14, 0.5);
        v = { x0: x0 - px, x1: x1 + px, y0: y0 - py, y1: y1 + py };
      }
      return fitAspect(v, W, H);
    }
    if (r.mode === 'partial') {
      const c = r.pt ? [r.pt[0].v, r.pt[1].v] : [0, 0];
      return fitAspect({ x0: c[0] - 3, x1: c[0] + 3, y0: c[1] - 3, y1: c[1] + 3 }, W, H);
    }
    return { x0: -5, x1: 5, y0: -5, y1: 5 };
  }

  // marching squares: draws F = level as a path (with one secant refinement per crossing for smoothness)
  function contourPath(g, F, vw, level, step, grid) {
    const { W, H, wx, wy } = vw;
    const nx = Math.ceil(W / step) + 1, ny = Math.ceil(H / step) + 1;
    let v = grid;
    if (!v) {
      v = new Float64Array(nx * ny);
      for (let j = 0; j < ny; j++) for (let i = 0; i < nx; i++) v[j * nx + i] = F(wx(i * step), wy(j * step));
    }
    const ok = (a) => Number.isFinite(a);
    const edge = (i0, j0, i1, j1, a, b) => {
      let t = a / (a - b);
      const X = (s) => wx((i0 + (i1 - i0) * s) * step), Y = (s) => wy((j0 + (j1 - j0) * s) * step);
      const fm = F(X(t), Y(t)) - level;
      if (!ok(fm) || Math.abs(fm) > 0.6 * (Math.abs(a) + Math.abs(b))) return null; // a jump (pole), not a root
      if (fm !== 0) { if (fm * a < 0) t = t * a / (a - fm); else t = t + (1 - t) * fm / (fm - b); }
      return [(i0 + (i1 - i0) * t) * step, (j0 + (j1 - j0) * t) * step];
    };
    g.beginPath();
    for (let j = 0; j < ny - 1; j++) for (let i = 0; i < nx - 1; i++) {
      const a = v[j * nx + i] - level, b = v[j * nx + i + 1] - level, c = v[(j + 1) * nx + i + 1] - level, dd = v[(j + 1) * nx + i] - level;
      if (!ok(a) || !ok(b) || !ok(c) || !ok(dd)) continue;
      const pts = [];
      if ((a < 0) !== (b < 0)) { const p = edge(i, j, i + 1, j, a, b); if (p) pts.push(p); }
      if ((b < 0) !== (c < 0)) { const p = edge(i + 1, j, i + 1, j + 1, b, c); if (p) pts.push(p); }
      if ((c < 0) !== (dd < 0)) { const p = edge(i + 1, j + 1, i, j + 1, c, dd); if (p) pts.push(p); }
      if ((dd < 0) !== (a < 0)) { const p = edge(i, j + 1, i, j, dd, a); if (p) pts.push(p); }
      if (pts.length >= 2) { g.moveTo(pts[0][0], pts[0][1]); g.lineTo(pts[1][0], pts[1][1]); }
      if (pts.length === 4) { g.moveTo(pts[2][0], pts[2][1]); g.lineTo(pts[3][0], pts[3][1]); }
    }
    return v;
  }

  function drawGraph(opts = {}) {
    const cv = els.cv, W = cv.clientWidth, H = cv.clientHeight;
    if (!W || !H) return;
    const dpr = window.devicePixelRatio || 1;
    cv.width = Math.round(W * dpr); cv.height = Math.round(H * dpr);
    const g = cv.getContext('2d');
    g.setTransform(dpr, 0, 0, dpr, 0, 0);
    g.clearRect(0, 0, W, H);
    const r = state.result;
    state.vw = null;
    els.gEmpty.hidden = true;
    if (!r || r.empty) { els.legend.innerHTML = ''; els.stats.innerHTML = ''; els.gHint.textContent = ''; return; }
    if (r.mode === 'partial' && r.vars.length > 2) {
      els.legend.innerHTML = ''; els.stats.innerHTML = ''; els.gHint.textContent = '';
      els.gEmpty.hidden = false; els.gEmpty.textContent = 'The graph shows functions of one or two variables. This one has three.';
      return;
    }
    const fns = fnsFor(r);
    if (!state.view) state.view = autoView(r, fns, W, H);
    let v = state.view;
    if (equalAspect(r)) v = state.view = fitAspect(v, W, H);
    const { x0, x1, y0, y1 } = v;
    const sx = (t) => (t - x0) / (x1 - x0) * W, sy = (y) => H - (y - y0) / (y1 - y0) * H;
    const wx = (px) => x0 + px / W * (x1 - x0), wy = (py) => y0 + (H - py) / H * (y1 - y0);
    const vw = { sx, sy, wx, wy, W, H, fns, ...v };
    state.vw = vw;
    const C_ACC = css('--accent'), C_D = css('--deriv'), C_T = css('--tangent'), C_AX = css('--axis'), C_CARD = css('--card'), C_INK = css('--ink');

    // shading for partial (before grid)
    if (r.mode === 'partial' && fns.f2) drawHeat(g, fns.f2, vw);
    // grid
    const stx = niceStep(x1 - x0, W), sty = niceStep(y1 - y0, H);
    g.lineWidth = 1; g.strokeStyle = css('--grid');
    g.beginPath();
    for (let t = Math.ceil(x0 / stx) * stx; t <= x1; t += stx) { const p = Math.round(sx(t)) + 0.5; g.moveTo(p, 0); g.lineTo(p, H); }
    for (let t = Math.ceil(y0 / sty) * sty; t <= y1; t += sty) { const p = Math.round(sy(t)) + 0.5; g.moveTo(0, p); g.lineTo(W, p); }
    if (r.mode !== 'partial') g.stroke();
    // axes
    g.strokeStyle = C_AX; g.lineWidth = 1.2;
    g.beginPath();
    if (y0 <= 0 && y1 >= 0) { const p = Math.round(sy(0)) + 0.5; g.moveTo(0, p); g.lineTo(W, p); }
    if (x0 <= 0 && x1 >= 0) { const p = Math.round(sx(0)) + 0.5; g.moveTo(p, 0); g.lineTo(p, H); }
    g.stroke();
    // tick labels: drawn after the curves, each with a halo in the card colour so a dense curve
    // can't hide them; kept clear of the canvas edges, of each other and of the zoom buttons
    // the zoom buttons' box (taller on touch screens): labels keep out of it
    const zr = document.querySelector('.zoom').getBoundingClientRect(), cr = cv.getBoundingClientRect();
    const zL = zr.width ? zr.left - cr.left - 6 : W - 48, zB = zr.width ? zr.bottom - cr.top + 4 : 118;
    const ticks = () => {
      g.font = '12px Inter, system-ui, sans-serif'; g.fillStyle = css('--muted');
      g.strokeStyle = C_CARD; g.lineWidth = 3; g.lineJoin = 'round'; g.setLineDash([]);
      const ax = Math.min(Math.max(sy(0), 4), H - 18), ay = Math.min(Math.max(sx(0), 4), W - 30);
      g.textAlign = 'center'; g.textBaseline = 'top';
      let lastRight = -Infinity;
      for (let t = Math.ceil(x0 / stx) * stx; t <= x1; t += stx) {
        if (Math.abs(t) < stx / 2) continue;
        const px = sx(t); if (px < 10 || px > W - 10) continue;
        const lab = fmtTick(t, stx), hw = g.measureText(lab).width / 2;
        if (px - hw < lastRight + 8 || px - hw < 2 || px + hw > W - 2 || (px + hw > zL && ax + 4 < zB)) continue;
        g.strokeText(lab, px, ax + 4); g.fillText(lab, px, ax + 4); lastRight = px + hw;
      }
      g.textAlign = 'left'; g.textBaseline = 'middle';
      for (let t = Math.ceil(y0 / sty) * sty; t <= y1; t += sty) {
        if (Math.abs(t) < sty / 2) continue;
        const py = sy(t); if (py < 8 || py > H - 8) continue;
        const lab = fmtTick(t, sty);
        if (py - 8 < zB && ay + 5 + g.measureText(lab).width > zL) continue;
        g.strokeText(lab, ay + 5, py); g.fillText(lab, ay + 5, py);
      }
    };
    if (r.mode === 'partial') ticks();

    const curve = (fn, color, dash, width = 2.4) => {
      g.strokeStyle = color; g.lineWidth = width; g.setLineDash(dash || []); g.lineJoin = 'round'; g.lineCap = 'round';
      g.beginPath();
      let pen = false, lastY = null;
      for (let px = 0; px <= W; px += 0.5) {
        const y = fn(wx(px));
        if (!Number.isFinite(y)) { pen = false; continue; }
        const py = sy(y);
        if (pen && lastY !== null && Math.abs(py - lastY) > H * 1.5) pen = false;
        const cy = Math.max(-H, Math.min(2 * H, py));
        if (pen) g.lineTo(px, cy); else g.moveTo(px, cy);
        pen = true; lastY = py;
      }
      g.stroke(); g.setLineDash([]);
    };
    const line = (px0, py0, m, color, dash, width = 1.8) => { // through (px0, py0) world, slope m (world); m === null → vertical
      g.strokeStyle = color; g.lineWidth = width; g.setLineDash(dash || []);
      g.beginPath();
      if (m === null) { g.moveTo(sx(px0), 0); g.lineTo(sx(px0), H); }
      else { g.moveTo(0, sy(py0 + m * (x0 - px0))); g.lineTo(W, sy(py0 + m * (x1 - px0))); }
      g.stroke(); g.setLineDash([]);
    };
    const dot = (X, Y, fill, rr = 5) => { g.fillStyle = fill; g.strokeStyle = C_CARD; g.lineWidth = 2.2; g.beginPath(); g.arc(sx(X), sy(Y), rr, 0, 7); g.fill(); g.stroke(); };
    const legend = [];
    let hint = '';
    const xv = vtxt(r.x || (r.vars && r.vars[0]) || 'x');

    if (fns.f) {
      if (fns.dn) curve(fns.dn, C_D, [2, 4], 2.2);
      curve(fns.d1, C_D, [7, 5], 2.2);
      curve(fns.f, C_ACC);
      ticks();
      legend.push(`<span><i></i>f(${esc(xv)})</span>`, `<span><i class="d"></i>f′(${esc(xv)})</span>`);
      if (fns.dn) legend.push(`<span><i class="dn"></i>${esc(r.order <= 3 ? 'f' + '′'.repeat(r.order) : 'f⁽' + r.order + '⁾')}(${esc(xv)})</span>`);
      // stationary points & corners
      const ck = `${x0},${x1}`;
      if (!state.statCache || state.statCache.k !== ck || state.statCache.r !== r) {
        let st = [];
        try { st = r.mode === 'partial' ? [] : SV.stationary(r, x0, x1, 8); } catch (e) { st = []; }
        state.statCache = { k: ck, r, st };
      }
      const stp = state.statCache.st;
      // the zoom buttons cover the top right corner: no markers or labels under them
      const underZoom = (x0r, y0r, x1r, y1r) => x1r > zL && y0r < zB && x0r < W;
      const placed = [];
      const hits = (b) => placed.some((q) => b.x0 < q.x1 && q.x0 < b.x1 && b.y0 < q.y1 && q.y0 < b.y1);
      const shown = stp.filter((s) => { const px = sx(s.x), py = sy(s.y); return py >= -10 && py <= H + 10 && !underZoom(px - 5, py - 5, px + 5, py + 5); });
      for (const s of shown) { const px = sx(s.x), py = sy(s.y); placed.push({ x0: px - 6, x1: px + 6, y0: py - 6, y1: py + 6 }); }
      for (const s of shown) {
        const px = sx(s.x), py = sy(s.y);
        g.fillStyle = C_CARD; g.strokeStyle = C_INK; g.lineWidth = 2;
        g.beginPath(); g.arc(px, py, 4.5, 0, 7); g.fill(); g.stroke();
      }
      g.font = '600 11.5px Inter, system-ui, sans-serif'; g.textAlign = 'center';
      for (const s of shown) {
        const px = sx(s.x), py = sy(s.y);
        const lab = s.kind === 'max' ? 'max' : s.kind === 'min' ? 'min' : 'inflection';
        const tw = g.measureText(lab).width / 2 + 3;
        // the label goes above a max, below a min; if that spot is taken (another label, a marker,
        // the zoom buttons) try the other side, and if both are, leave it out (the list below the
        // graph still names every point)
        const sides = s.kind === 'min' ? ['below', 'above'] : ['above', 'below'];
        let spot = null;
        for (const side of sides) {
          const ly = side === 'below' ? py + 8 : py - 8, top = side === 'below' ? ly : ly - 14;
          const lx = Math.min(Math.max(px, tw), W - tw);
          const box = { x0: lx - tw, x1: lx + tw, y0: top, y1: top + 14 };
          if (top < 0 || top + 14 > H || underZoom(box.x0, box.y0, box.x1, box.y1) || hits(box)) continue;
          spot = { lx, ly, side, box }; break;
        }
        if (!spot) continue;
        placed.push(spot.box);
        g.textBaseline = spot.side === 'below' ? 'top' : 'bottom';
        g.strokeStyle = C_CARD; g.lineWidth = 3; g.lineJoin = 'round'; g.fillStyle = C_INK;
        g.strokeText(lab, spot.lx, spot.ly); g.fillText(lab, spot.lx, spot.ly);
      }
      const kk = (r.kinks || []).filter((k) => k.x >= x0 && k.x <= x1);
      for (const k of kk) {
        const y = fns.f(k.x); if (!Number.isFinite(y)) continue;
        g.strokeStyle = C_D; g.lineWidth = 2; g.fillStyle = C_CARD;
        g.beginPath(); g.rect(sx(k.x) - 4.5, sy(y) - 4.5, 9, 9); g.fill(); g.stroke();
      }
      renderStats(r, stp, kk);
      // tangent & normal at the point
      if (r.mode === 'point' && r.a && r.fa && Number.isFinite(r.fa.v)) {
        if (r.ma && Number.isFinite(r.ma.v)) {
          const m = r.ma.v;
          line(r.a.v, r.fa.v, m === 0 ? null : -1 / m, C_AX, [6, 5], 1.6);
          line(r.a.v, r.fa.v, m, C_T, null, 2);
          legend.push('<span><i class="t"></i>tangent</span>', '<span><i class="n"></i>normal</span>');
        } else if (r.tangent && r.tangent.vertical) { line(r.a.v, r.fa.v, null, C_T, null, 2); legend.push('<span><i class="t"></i>tangent</span>'); }
        dot(r.a.v, r.fa.v, C_ACC, 7);
        hint = 'Drag the point along the curve, or focus the graph and use ← →, to move it.';
        const ratio = ((y1 - y0) / H) / ((x1 - x0) / W);
        if (r.ma && (ratio > 1.6 || ratio < 0.6)) hint += ' The axes use different scales, so the normal may not look perpendicular.';
      } else if (r.mode === 'point') hint = '';
    } else if (r.mode === 'implicit') {
      g.strokeStyle = C_ACC; g.lineWidth = 2.4; g.lineJoin = 'round'; g.lineCap = 'round';
      contourPath(g, (a, b) => fns.F(a, b), vw, 0, 3);
      g.stroke();
      ticks();
      legend.push(`<span><i></i>${esc(SV.splitEq(els.expr.value).L ? 'the curve' : 'the curve')}</span>`);
      if (r.pt) {
        if (r.m && Number.isFinite(r.m.v)) {
          line(r.pt.x.v, r.pt.y.v, r.m.v === 0 ? null : -1 / r.m.v, C_AX, [6, 5], 1.6);
          line(r.pt.x.v, r.pt.y.v, r.m.v, C_T, null, 2);
          legend.push('<span><i class="t"></i>tangent</span>', '<span><i class="n"></i>normal</span>');
        } else if (r.vertical) { line(r.pt.x.v, r.pt.y.v, null, C_T, null, 2); legend.push('<span><i class="t"></i>tangent</span>'); }
        dot(r.pt.x.v, r.pt.y.v, r.onCurve ? C_ACC : C_D, 6);
      }
      renderStats(r, [], []);
    } else if (r.mode === 'param') {
      const [a, b] = paramRange(r);
      drawParam(g, fns, vw, a, b, C_ACC);
      ticks();
      legend.push(`<span><i></i>(x(${esc(vtxt(r.t))}), y(${esc(vtxt(r.t))})), ${esc(fmtRange(a, b, r.t))}</span>`);
      if (r.t0 && r.pt && Number.isFinite(r.pt.x.v) && Number.isFinite(r.pt.y.v)) {
        if (r.m && Number.isFinite(r.m.v)) { line(r.pt.x.v, r.pt.y.v, r.m.v, C_T, null, 2); legend.push('<span><i class="t"></i>tangent</span>'); }
        else if (r.vertical) { line(r.pt.x.v, r.pt.y.v, null, C_T, null, 2); legend.push('<span><i class="t"></i>tangent</span>'); }
        dot(r.pt.x.v, r.pt.y.v, C_ACC, 6);
      }
      renderStats(r, [], []);
    } else if (r.mode === 'partial' && fns.f2) {
      legend.push('<span><i class="pos"></i>f &gt; 0</span>', '<span><i class="neg"></i>f &lt; 0</span>', '<span><i></i>level curves</span>');
      if (r.pt && r.ptVals) {
        const [px, py] = [r.pt[0].v, r.pt[1].v], gx = r.ptVals[0].v, gy = r.ptVals[1].v;
        dot(px, py, C_T, 6);
        if (Number.isFinite(gx) && Number.isFinite(gy) && (gx || gy)) {
          const len = Math.hypot(gx, gy), L = Math.min(W, H) * 0.22;
          const ex = sx(px) + gx / len * L, ey = sy(py) - gy / len * L;
          arrow(g, sx(px), sy(py), ex, ey, C_T);
          legend.push('<span><i class="t"></i>direction of ∇f</span>');
        }
      }
      renderStats(r, [], []);
      hint = `Shading shows the sign of f; thin lines are level curves f = constant, and the bold line is f = 0.`;
    }
    els.legend.innerHTML = legend.join('');
    els.gHint.textContent = hint;
    els.cv.setAttribute('aria-label', graphLabel(r));
    if (opts.hover) drawHover(g, opts.hover);
  }
  function fmtRange(a, b, t) {
    const f = (v) => (Math.abs(v - 2 * Math.PI) < 1e-9 ? '2π' : Math.abs(v) < 1e-12 ? '0' : C.fmtNum(v, 3));
    return `${f(a)} ≤ ${vtxt(t)} ≤ ${f(b)}`;
  }
  function arrow(g, x0, y0, x1, y1, color) {
    g.strokeStyle = color; g.fillStyle = color; g.lineWidth = 2.2;
    g.beginPath(); g.moveTo(x0, y0); g.lineTo(x1, y1); g.stroke();
    const a = Math.atan2(y1 - y0, x1 - x0), s = 9;
    g.beginPath(); g.moveTo(x1, y1); g.lineTo(x1 - s * Math.cos(a - 0.4), y1 - s * Math.sin(a - 0.4)); g.lineTo(x1 - s * Math.cos(a + 0.4), y1 - s * Math.sin(a + 0.4)); g.closePath(); g.fill();
  }
  function drawParam(g, fns, vw, a, b, color) {
    const { sx, sy, H } = vw;
    const P = (t) => { const X = fns.X(t), Y = fns.Y(t); return Number.isFinite(X) && Number.isFinite(Y) ? [sx(X), sy(Y)] : null; };
    g.strokeStyle = color; g.lineWidth = 2.4; g.lineJoin = 'round'; g.lineCap = 'round';
    g.beginPath();
    const N = 500;
    let prev = P(a), prevT = a, pen = !!prev;
    if (prev) g.moveTo(prev[0], prev[1]);
    const seg = (t0, p0, t1, p1, depth) => {
      const tm = (t0 + t1) / 2, pm = P(tm);
      if (!pm) return;
      const dx = p1[0] - p0[0], dy = p1[1] - p0[1];
      const dev = Math.abs((pm[0] - p0[0]) * dy - (pm[1] - p0[1]) * dx) / (Math.hypot(dx, dy) || 1);
      if (depth < 8 && (dev > 0.25 || Math.hypot(dx, dy) > 6)) { seg(t0, p0, tm, pm, depth + 1); seg(tm, pm, t1, p1, depth + 1); }
      else g.lineTo(p1[0], p1[1]);
    };
    let mid = null;
    for (let i = 1; i <= N; i++) {
      const t = a + (b - a) * i / N, p = P(t);
      if (!p || Math.abs(p[1]) > 4 * H || (prev && Math.hypot(p[0] - prev[0], p[1] - prev[1]) > 3 * H)) { pen = false; prev = p; prevT = t; if (p) g.moveTo(p[0], p[1]); continue; }
      if (!pen || !prev) { g.moveTo(p[0], p[1]); pen = true; }
      else seg(prevT, prev, t, p, 0);
      if (i === Math.round(N * 0.3)) mid = [prev, p];
      prev = p; prevT = t;
    }
    g.stroke();
    if (mid && mid[0]) { // direction arrow
      const [p, q] = mid;
      const ang = Math.atan2(q[1] - p[1], q[0] - p[0]), s = 9;
      g.fillStyle = color; g.beginPath(); g.moveTo(q[0], q[1]);
      g.lineTo(q[0] - s * Math.cos(ang - 0.45), q[1] - s * Math.sin(ang - 0.45)); g.lineTo(q[0] - s * Math.cos(ang + 0.45), q[1] - s * Math.sin(ang + 0.45)); g.closePath(); g.fill();
    }
  }
  function drawHeat(g, f2, vw) {
    const { W, H, wx, wy } = vw;
    const step = 4, nx = Math.ceil(W / step) + 1, ny = Math.ceil(H / step) + 1;
    const grid = new Float64Array(nx * ny);
    const vals = [];
    for (let j = 0; j < ny; j++) for (let i = 0; i < nx; i++) { const z = f2(wx(i * step), wy(j * step)); grid[j * nx + i] = z; if (Number.isFinite(z)) vals.push(Math.abs(z)); }
    vals.sort((p, q) => p - q);
    const scale = pctl(vals, 0.9) || 1;
    const pos = css('--fill-pos'), neg = css('--fill-neg');
    for (let j = 0; j < ny - 1; j++) for (let i = 0; i < nx - 1; i++) {
      const z = grid[j * nx + i];
      if (!Number.isFinite(z) || z === 0) continue;
      g.globalAlpha = Math.min(1, 0.25 + 0.75 * Math.min(1, Math.abs(z) / scale));
      g.fillStyle = z > 0 ? pos : neg;
      g.fillRect(i * step - step / 2, j * step - step / 2, step, step);
    }
    g.globalAlpha = 1;
    // level curves at nice values
    const sorted = [];
    for (const z of grid) if (Number.isFinite(z)) sorted.push(z);
    sorted.sort((p, q) => p - q);
    if (!sorted.length) return;
    const lo = pctl(sorted, 0.05), hi = pctl(sorted, 0.95);
    const st = niceStep(hi - lo || 1, 520);
    g.strokeStyle = css('--axis'); g.lineWidth = 1;
    let count = 0;
    for (let L = Math.ceil(lo / st) * st; L <= hi && count < 14; L += st, count++) {
      if (Math.abs(L) < st * 1e-6) continue;
      contourPath(g, f2, vw, L, step, grid); g.stroke();
    }
    g.strokeStyle = css('--ink'); g.lineWidth = 1.8;
    contourPath(g, f2, vw, 0, step, grid); g.stroke();
  }
  function graphLabel(r) {
    const keys = r.mode === 'point' ? ' Use ← and → to move the point, ↑ and ↓ to pan, + and − to zoom, 0 to reset.' : ' Use the arrow keys to pan, + and − to zoom, 0 to reset.';
    if (r.mode === 'derivative' || r.mode === 'point') return `Graph of f and its derivative${r.mode === 'point' ? ', with the tangent and normal at the chosen point' : ''}.` + keys;
    if (r.mode === 'implicit') return 'Graph of the implicit curve' + (r.pt ? ' with the tangent at the chosen point.' : '.') + keys;
    if (r.mode === 'param') return 'Graph of the parametric curve' + (r.t0 ? ' with the tangent at the chosen point.' : '.') + keys;
    return 'Shaded map of f over the plane with level curves.' + keys;
  }
  function renderStats(r, st, kk) {
    const xv = dvar(r.x || 'x');
    const fmt = (e, v) => (e ? C.tex(e) : SV.approxTex(v, 4));
    const items = st.map((s) => {
      const name = s.kind === 'max' ? 'Maximum' : s.kind === 'min' ? 'Minimum' : 'Stationary inflection';
      const shape = s.kind === 'max' ? '<svg viewBox="0 0 12 12"><path d="M6 2l4.5 8h-9z" fill="currentColor"/></svg>' : s.kind === 'min' ? '<svg viewBox="0 0 12 12"><path d="M6 10L1.5 2h9z" fill="currentColor"/></svg>' : '<svg viewBox="0 0 12 12"><circle cx="6" cy="6" r="4" fill="none" stroke="currentColor" stroke-width="2"/></svg>';
      // rounded coordinates are marked "≈"
      return `<li>${shape}<span><b>${name}</b> ${K(`${s.xE && s.yE ? '' : '\\approx '}\\left(${fmt(s.xE, s.x)},\\ ${fmt(s.yE, s.y)}\\right)`)}</span></li>`;
    });
    for (const k of kk) items.push(`<li><svg viewBox="0 0 12 12"><rect x="2" y="2" width="8" height="8" fill="none" stroke="currentColor" stroke-width="2"/></svg><span><b>No derivative</b> at ${K(`${xv} = ${fmt(k.xE, k.x)}`)} (${esc(k.kind === 'endpoint' ? 'vertical tangent at the end' : k.kind === 'vertical' ? 'vertical tangent' : k.kind)})</span></li>`);
    els.stats.innerHTML = items.join('');
    els.stats.setAttribute('aria-label', 'Special points in view');
  }
  function drawHover(g, h) {
    const vw = state.vw; if (!vw) return;
    g.fillStyle = css('--accent'); g.strokeStyle = css('--card'); g.lineWidth = 2;
    g.beginPath(); g.arc(h.px, h.py, 4.5, 0, 7); g.fill(); g.stroke();
  }

  // ---------- graph interaction ----------
  function piText(k, den) {
    const gg = C.gcd(Math.abs(k), den), n = k / gg, dd = den / gg;
    return `${n === 1 ? '' : n === -1 ? '-' : n}pi${dd === 1 ? '' : '/' + dd}`;
  }
  function snapA(v, span, trig) {
    const tol = span / 140;
    const ri = Math.round(v);
    if (Math.abs(v - ri) < tol) return String(ri);
    const k = Math.round(v / (Math.PI / 12));
    if (trig && k !== 0 && Math.abs(v - k * Math.PI / 12) < tol && span < 60) return piText(k, 12);
    const stp = Math.pow(10, Math.floor(Math.log10(span / 100)));
    const dec = Math.max(0, -Math.round(Math.log10(stp)));
    return (Math.round(v / stp) * stp).toFixed(dec).replace(/^-0(\.0*)?$/, '0');
  }
  let drag = null;
  function nearPoint(px, py) {
    const r = state.result, vw = state.vw;
    if (!r || r.mode !== 'point' || !vw || !r.a || !r.fa || !Number.isFinite(r.fa.v)) return false;
    return Math.hypot(px - vw.sx(r.a.v), py - vw.sy(r.fa.v)) < 24;
  }
  function moveAto(xw, fromKeys) {
    const vw = state.vw; if (!vw) return;
    const trig = !fromKeys && state.result && state.result.f && /(sin|cos|tan|sec|csc|cot)\(/.test(C.key(state.result.f));
    const txt = snapA(xw, vw.x1 - vw.x0, trig);
    if (txt === els.at.value.trim()) return;
    els.at.value = txt;
    renderPreview();
    solveNow({ skipSteps: true, keepView: true });
  }
  els.cv.addEventListener('pointerdown', (e) => {
    const rect = els.cv.getBoundingClientRect(), px = e.clientX - rect.left, py = e.clientY - rect.top;
    if (!state.vw) return;
    if (nearPoint(px, py)) drag = { kind: 'point' };
    else drag = { kind: 'pan', px, py, v: { ...state.view } };
    els.cv.setPointerCapture(e.pointerId);
    els.cv.classList.add('dragging');
    els.readout.hidden = true;
  });
  els.cv.addEventListener('pointermove', (e) => {
    const rect = els.cv.getBoundingClientRect(), px = e.clientX - rect.left, py = e.clientY - rect.top;
    if (drag && drag.kind === 'point') { moveAto(state.vw.wx(px)); return; }
    if (drag && drag.kind === 'pan') {
      const v = drag.v, W = rect.width, H = rect.height;
      const dx = (px - drag.px) / W * (v.x1 - v.x0), dy = (py - drag.py) / H * (v.y1 - v.y0);
      state.view = { x0: v.x0 - dx, x1: v.x1 - dx, y0: v.y0 + dy, y1: v.y1 + dy };
      drawGraph();
      return;
    }
    els.cv.classList.toggle('on-point', nearPoint(px, py));
    hover(px, py);
  });
  const hideReadout = () => { if (!els.readout.hidden) { els.readout.hidden = true; drawGraph(); } };
  const endDrag = (e) => {
    if (drag && drag.kind === 'point') { renderSteps(state.result); remember(); save(); }
    drag = null; els.cv.classList.remove('dragging');
    if (e && e.pointerType && e.pointerType !== 'mouse') hideReadout();
  };
  els.cv.addEventListener('pointerup', endDrag);
  els.cv.addEventListener('pointercancel', endDrag);
  els.cv.addEventListener('pointerleave', () => { if (!drag) hideReadout(); });
  els.cv.addEventListener('blur', hideReadout);
  els.cv.addEventListener('wheel', (e) => {
    if (!(e.ctrlKey || e.metaKey) || !state.vw) return;
    e.preventDefault();
    const rect = els.cv.getBoundingClientRect();
    zoomAt(Math.exp(e.deltaY * 0.01), state.vw.wx(e.clientX - rect.left), state.vw.wy(e.clientY - rect.top));
  }, { passive: false });
  // keep the view between 10⁻⁴ and 10⁶ wide (and tall) so the axes never lose their numbers
  const clampK = (k, span) => Math.min(Math.max(k, 1e-4 / span), 1e6 / span);
  function zoomAt(f, cx, cy) {
    const v = state.view; if (!v) return;
    const kx = clampK(f, v.x1 - v.x0), ky = clampK(f, v.y1 - v.y0);
    state.view = { x0: cx + (v.x0 - cx) * kx, x1: cx + (v.x1 - cx) * kx, y0: cy + (v.y0 - cy) * ky, y1: cy + (v.y1 - cy) * ky };
    drawGraph();
  }
  const zoomCentre = (f) => { const v = state.view; if (v) zoomAt(f, (v.x0 + v.x1) / 2, (v.y0 + v.y1) / 2); };
  $('zIn').addEventListener('click', () => zoomCentre(1 / 1.5));
  $('zOut').addEventListener('click', () => zoomCentre(1.5));
  $('zReset').addEventListener('click', () => { state.view = null; drawGraph(); });
  els.cv.addEventListener('keydown', (e) => {
    const v = state.view; if (!v) return;
    const r = state.result;
    const w = v.x1 - v.x0, h = v.y1 - v.y0;
    let handled = true;
    if ((e.key === 'ArrowLeft' || e.key === 'ArrowRight') && r && r.mode === 'point' && r.a) {
      const stepW = w / (e.shiftKey ? 20 : 100);
      moveAto(r.a.v + (e.key === 'ArrowRight' ? stepW : -stepW), true);
      clearTimeout(state.kbTimer); state.kbTimer = setTimeout(() => { renderSteps(state.result); remember(); save(); }, 500);
    } else if (e.key === 'ArrowLeft') state.view = { ...v, x0: v.x0 - w * 0.1, x1: v.x1 - w * 0.1 };
    else if (e.key === 'ArrowRight') state.view = { ...v, x0: v.x0 + w * 0.1, x1: v.x1 + w * 0.1 };
    else if (e.key === 'ArrowUp') state.view = { ...v, y0: v.y0 + h * 0.1, y1: v.y1 + h * 0.1 };
    else if (e.key === 'ArrowDown') state.view = { ...v, y0: v.y0 - h * 0.1, y1: v.y1 - h * 0.1 };
    else if (e.key === '+' || e.key === '=') { zoomCentre(1 / 1.5); return e.preventDefault(); }
    else if (e.key === '-' || e.key === '_') { zoomCentre(1.5); return e.preventDefault(); }
    else if (e.key === '0') state.view = null;
    else handled = false;
    if (handled) { e.preventDefault(); drawGraph(); }
  });
  function hover(px, py) {
    const vw = state.vw, r = state.result; if (!vw || !r) return;
    let text = '', hp = null;
    if (vw.fns.f) {
      const t = vw.wx(px), y = vw.fns.f(t), dv = vw.fns.d1(t);
      if (!Number.isFinite(y)) { els.readout.hidden = true; return; }
      const xv = vtxt(r.x || r.vars[0]);
      text = `${xv} = ${C.fmtNum(t, 4)},  f = ${C.fmtNum(y, 4)}` + (Number.isFinite(dv) ? `,  f′ = ${C.fmtNum(dv, 4)}` : '');
      hp = { px, py: vw.sy(y) };
    } else if (vw.fns.f2) {
      const a = vw.wx(px), b = vw.wy(py), z = vw.fns.f2(a, b);
      text = `(${C.fmtNum(a, 3)}, ${C.fmtNum(b, 3)}),  f = ${Number.isFinite(z) ? C.fmtNum(z, 4) : 'undefined'}`;
    } else {
      text = `x = ${C.fmtNum(vw.wx(px), 4)},  y = ${C.fmtNum(vw.wy(py), 4)}`;
    }
    els.readout.textContent = text;
    els.readout.hidden = false;
    const rect = els.cv.getBoundingClientRect(), w = els.readout.offsetWidth;
    els.readout.style.left = Math.min(Math.max(4, px + 12), rect.width - w - 48) + 'px';
    els.readout.style.top = Math.min(Math.max(4, (hp ? hp.py : py) - 34), rect.height - 30) + 'px';
    drawGraph({ hover: hp });
  }
  const ro = new ResizeObserver(() => { if (state.result && state.view && equalAspect(state.result)) state.view = fitAspect(state.view, els.cv.clientWidth || 1, els.cv.clientHeight || 1); drawGraph(); });
  ro.observe(els.fig);
  let lastAnsW = 0;
  const roAns = new ResizeObserver(() => { const w = els.ansMath.clientWidth; if (Math.abs(w - lastAnsW) > 2) { lastAnsW = w; fitAnswer(); } });
  roAns.observe(els.ansMath);
  const mq = window.matchMedia('(prefers-color-scheme: dark)');
  if (mq.addEventListener) mq.addEventListener('change', () => drawGraph());

  // ---------- help ----------
  $('helpRows').innerHTML = HELP.map(([a, b]) => `<tr><td><code>${esc(a)}</code></td><td>${K(b)}</td></tr>`).join('');
  $('helpBtn').addEventListener('click', () => { const dlg = $('help'); if (dlg.showModal) dlg.showModal(); else dlg.setAttribute('open', ''); });
  $('help').addEventListener('click', (e) => { if (e.target === $('help')) $('help').close(); });

  // ---------- start ----------
  const saved = load();
  if (saved && saved.mode && FIELD_IDS[saved.mode]) {
    state.fields = saved.fields && typeof saved.fields === 'object' ? saved.fields : {};
    state.recent = Array.isArray(saved.recent) ? saved.recent.filter((q) => q && typeof q === 'object' && FIELD_IDS[q.mode]).slice(0, 8) : [];
    state.order = ['1', '2', '3', 'n'].includes(saved.order) ? saved.order : '1';
    if (saved.n) els.nOrder.value = saved.n;
    setMode(saved.mode, { stash: false });
  } else {
    state.fields.point = { expr: 'x^2 e^(-x)', var: '', at: '1' };
    state.fields.derivative = { expr: 'x^2 e^(-x)', var: '' };
    setMode('point', { stash: false });
  }
  exTab = { derivative: 0, point: 9, implicit: 6, param: 7, partial: 10 }[state.mode] || 0;
  renderTabs();
  update(true);
  window.addEventListener('beforeunload', save);
  if (window.matchMedia('(pointer: fine)').matches) (state.mode === 'param' ? els.xs : els.expr).focus();
  window.__deriv = { state, solve: SV.solve, load: loadProblem, setMode: (m) => { setMode(m); update(true); } };
}
