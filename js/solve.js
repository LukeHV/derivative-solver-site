/* solve.js — turns typed input into a full solution for each mode:
 * derivative (any order), at a point (value, tangent, normal), implicit, parametric and partial.
 * Every answer is checked against a numerical central difference. */
(function (G) {
  'use strict';
  const C = G.CAS, PR = G.PARSE, DV = G.DERIVE, SP = G.SIMPLIFY;
  const { S, N, ZERO, ONE, NEG1, add, mul, pow, sub, subsVar, has, evalN, isNum, val, isRat, isInt, isOne } = C;
  const GRK = { theta: 'θ', alpha: 'α', beta: 'β', phi: 'φ', lambda: 'λ', mu: 'μ', omega: 'ω' };
  const dvar = (x) => (GRK[x] ? "\\" + x : x);
  const vtxt = (x) => GRK[x] || x;
  class InputError extends Error { constructor(msg, incomplete = false, field = null) { super(msg); this.incomplete = incomplete; this.field = field; } }

  // ---------- recognise exact values from decimals ----------
  function ratApprox(v, maxDen = 200, tol = 1e-10) {
    let h1 = 1, h0 = 0, k1 = 0, k0 = 1, x = v;
    for (let i = 0; i < 20; i++) {
      const a = Math.floor(x);
      [h1, h0] = [a * h1 + h0, h1];
      [k1, k0] = [a * k1 + k0, k1];
      if (k1 > maxDen) break;
      if (Math.abs(h1 / k1 - v) < tol * Math.max(1, Math.abs(v))) return [h1, k1];
      if (x === a) break;
      x = 1 / (x - a);
    }
    return null;
  }
  // tol: how close a numerical estimate must be (a one-sided slope is good to about 10⁻⁷)
  function identify(v, tol = 1e-10) {
    if (!Number.isFinite(v)) return null;
    if (Math.abs(v) < tol) return ZERO;
    const bases = [[ONE, 1], [C.PI, Math.PI], [C.sqrtN(2), Math.SQRT2], [C.sqrtN(3), Math.sqrt(3)], [C.sqrtN(5), Math.sqrt(5)], [C.sqrtN(6), Math.sqrt(6)], [C.E, Math.E], [pow(C.E, NEG1), 1 / Math.E]];
    for (const [b, bv] of bases) {
      const r = ratApprox(v / bv, 60, tol);
      if (r && Math.abs(r[0] / r[1] * bv - v) < tol * Math.max(1, Math.abs(v))) return mul(N(r[0], r[1]), b);
    }
    return null;
  }

  // ---------- input cleaning ----------
  const normV = (c) => PR.normVar(c);
  // the variable box, read like the function box (θ, “theta”, φ…)
  function boxVar(src) {
    try { return PR.normVar(src) || null; } catch (e) { throw new InputError(`The d/d□ box: ${e.message}`, false, 'variable'); }
  }
  const VR = PR.VAR_RE;
  function cleanFn(src) {
    let s = String(src || '').trim(), v = null, vars = null;
    let m = new RegExp('^d\\s*\\/\\s*d\\s*' + VR + '(?![a-z])\\s*', 'i').exec(s) || new RegExp('^d\\s*\\/\\s*d\\s*' + VR + '\\s*', 'i').exec(s);
    if (m) { v = normV(m[1]); s = s.slice(m[0].length).trim(); }
    m = new RegExp('^[a-zA-Z]\\s*\\(\\s*(' + VR + '(?:\\s*,\\s*' + VR + ')*)\\s*\\)\\s*=\\s*').exec(s);
    if (m) { vars = m[1].split(',').map((q) => normV(q.trim())); v = v || vars[0]; s = s.slice(m[0].length); }
    else { m = /^y\s*=\s*/.exec(s); if (m && !s.slice(m[0].length).includes('=')) s = s.slice(m[0].length); }
    if (/^\[.*\]$/.test(s)) s = s.slice(1, -1);
    return { s: s.trim(), v, vars };
  }
  // "log x" with no base written: base 10 (said in a note, since some courses write log for ln)
  function usesLog10(n) {
    if (!n || typeof n !== 'object') return false;
    if (n.k === 'fn' && n.f === 'log' && !n.base) return true;
    return ['a', 'b', 'arg', 'pw'].some((k) => usesLog10(n[k]));
  }
  const LOG_NOTE = { kind: 'info', text: 'Here $\\log$ means the logarithm to base 10, $\\log_{10}$. For the natural logarithm, type ln.' };
  // "x^2 + y^2 = 25" typed as a function: point to the Implicit mode
  function noEquation(s) {
    if (s.includes('=')) throw new InputError('“=” makes this an equation. To find dy/dx from an equation such as x² + y² = 25, choose the Implicit mode.', false, 'expr');
  }
  function parseValue(src, field, label) {
    const s = String(src || '').trim();
    if (!s) return null;
    let tree;
    try { tree = PR.parse(s); } catch (e) { throw new InputError(`${label}: ${e.message}`, e.incomplete, field); }
    const vs = PR.vars(tree);
    if (vs.size) throw new InputError(`${label} must be a number. It can use π, e, √ and fractions, but not letters such as “${[...vs][0]}”.`, false, field);
    const e = PR.toExpr(tree);
    const v = evalN(e, {});
    if (!Number.isFinite(v)) throw new InputError(`${label} isn't a finite number.`, false, field);
    return { e, v, tex: PR.astTex(tree) };
  }
  function pickVar(tree, want) {
    if (want) return want;
    const vs = PR.vars(tree);
    for (const c of ['x', 't', 'theta', 'u', 'z', 's', 'r', 'v', 'w', 'y']) if (vs.has(c)) return c;
    return vs.size ? [...vs].sort()[0] : 'x';
  }
  function parseExpr(s, field, label) {
    if (!s) throw new InputError(`${label} is empty.`, true, field);
    try { return PR.parse(s); } catch (e) { throw new InputError((label ? label + ': ' : '') + e.message, e.incomplete, field); }
  }
  function paramsFor(e, skip) {
    const ps = {};
    [...C.syms(e)].filter((q) => !skip.includes(q) && q !== 'pi' && q !== 'e' && q !== 'dydx').sort().forEach((q, i) => { ps[q] = 1.3 + 0.37 * i; });
    return ps;
  }

  // ---------- numerical checks ----------
  const PTS = [0.37, 0.81, 1.23, 1.71, 2.29, 2.83, -0.43, -0.92, -1.37, -2.11, 0.13, 0.58, -0.27, 3.4];
  function nd(f, p, h0 = 1e-3) {
    const h = h0 * Math.max(1, Math.abs(p));
    const D = (q) => (f(p + q) - f(p - q)) / (2 * q);
    return (4 * D(h / 2) - D(h)) / 3;
  }
  const fnOf = (e, x, env) => (t) => { env[x] = t; return evalN(e, env); };
  // how big the rounding error of evaluating e in doubles can be, relative to one unit: the size of
  // the terms before they cancel (the 10th derivative of sin x/x near 0 is 10¹⁶-sized terms that
  // cancel to 0.1), propagated through products and powers
  function condOf(e, env) {
    switch (e.t) {
      case 'num': return Math.abs(val(e));
      case 'sym': return Math.abs(evalN(e, env));
      case 'add': return e.a.reduce((s0, t) => s0 + condOf(t, env), 0);
      case 'mul': return e.a.reduce((p, t) => p * condOf(t, env), 1);
      case 'pow': {
        const v = Math.abs(evalN(e, env)), b = Math.abs(evalN(e.b, env));
        if (!isNum(e.e) || !(b > 0)) return v;
        return v * Math.max(1, Math.abs(val(e.e)) * condOf(e.b, env) / b);
      }
    }
    return Math.abs(evalN(e, env));
  }
  function checkDeriv(fE, dE, x, params, pts = PTS) {
    let good = 0, bad = 0, badAt = null;
    const f = fnOf(fE, x, { ...params }), d = fnOf(dE, x, { ...params });
    for (const p of pts) {
      const h = 1e-3 * Math.max(1, Math.abs(p));
      if (![f(p), f(p - h), f(p + h)].every(Number.isFinite)) continue;
      // rounding in the formulas themselves: a point where they can't be evaluated to 7 figures is not a test
      const env = { ...params, [x]: p };
      const noiseD = 1e-15 * condOf(dE, env), noiseF = 1e-15 * condOf(fE, env);
      const a = d(p);
      // a huge f′ is checked relative to f (x²⁵'s 20th derivative is 10²³x⁵); near a pole it is skipped
      if (!Number.isFinite(a) || Math.abs(a) > 1e12 * (1 + Math.abs(f(p)))) continue;
      // Richardson-extrapolated central differences at three step sizes (fast oscillation needs a small step)
      if (!(noiseD <= 1e-7 * (1 + Math.abs(a)))) continue;
      const ests = [1e-3, 1e-4, 1.5e-5].map((h0) => [nd(f, p, h0), noiseF / (h0 * Math.max(1, Math.abs(p)))]).filter(([b]) => Number.isFinite(b));
      if (!ests.length) continue;
      if (ests.every(([, n]) => !(n <= 1e-7 * (1 + Math.abs(a))))) continue;
      if (ests.some(([b, n]) => Math.abs(a - b) <= 2e-6 * (1 + Math.abs(a)) + 10 * (noiseD + n))) good++; else { bad++; if (badAt === null) badAt = p; }
    }
    return { ok: good >= 3 && bad === 0, good, bad, badAt };
  }

  // ---------- simplify step text ----------
  function simplifySentence(n) {
    const ps = [];
    const cancels = [...new Set((n.cancel || []).map((b) => (b.t === 'add' ? `\\left(${C.tex(b)}\\right)` : C.tex(b))))];
    if (n.poly) ps.push('Expand the brackets and collect like terms.');
    if (n.pythag.length) ps.push(`Use $${n.pythag[0]}$.`);
    if (n.cleared.length) ps.push('Clear the fractions inside the brackets.');
    if (n.commonDen.length) ps.push(`Write it as a single fraction over the common denominator $${n.commonDen[0]}$.`);
    if (n.common.length) ps.push(`Take out the common factor $${n.common[0]}$.`);
    if (n.expanded) ps.push('Expand and collect like terms in the bracket.');
    if (cancels.length) ps.push(`Cancel the common factor${cancels.length > 1 ? 's' : ''} ${cancels.map((c) => '$' + c + '$').join(' and ')}.`);
    if (n.trig.length) ps.push(`Use $${n.trig[0]}$.`);
    if (n.negPair) ps.push(`Write $${C.tex(n.negPair[0])}$ as $-\\left(${C.tex(n.negPair[1])}\\right)$ and combine the brackets.`);
    if (!ps.length) ps.push('Tidy up: combine the terms into one expression.');
    return ps.join(' ');
  }
  function simplifyStep(label, raw, simp, x) {
    if (!simp.changed) return null;
    if (simp.notes && simp.notes.zero) return { rule: 'Simplify', items: [{ m: `${label} = ${C.tex(raw, x)}` }, { p: 'The terms cancel exactly.' }, { m: '= 0' }] };
    return { rule: 'Simplify', items: [{ m: `${label} = ${C.tex(raw, x)}` }, { p: simplifySentence(simp.notes) }, { m: `= ${simp.tex}` }] };
  }
  const primeLabel = (k, f = 'f', x = 'x') => (k <= 3 ? `${f}${"'".repeat(k)}(${dvar(x)})` : `${f}^{(${k})}(${dvar(x)})`);
  const ORD = ['', 'First', 'Second', 'Third', 'Fourth', 'Fifth', 'Sixth', 'Seventh', 'Eighth', 'Ninth', 'Tenth'];
  const ordName = (k) => ORD[k] || `${k}th`;
  // one decimal precision everywhere a value is shown: 10 significant figures
  const SIG = 10;
  function approx(v, sig = SIG) { return C.fmtNum(v, sig); }
  function approxTex(v, sig = SIG) { return C.fmtTex(v, sig); }
  const TOO_LONG = 46;
  const isConstE = (E) => [...C.syms(E)].every((s) => s === 'pi' || s === 'e');
  // the most bits in an exact big number inside e
  const bigBits = (e) => (e.t === 'num' ? (e.b ? e.b.n.toString(2).length + e.b.d.toString(2).length : 0) : e.t === 'add' || e.t === 'mul' ? Math.max(0, ...e.a.map(bigBits)) : e.t === 'pow' ? Math.max(bigBits(e.b), bigBits(e.e)) : e.t === 'fn' ? bigBits(e.x) : 0);
  const hasFloat = (e) => (e.t === 'num' ? !isRat(e) : e.t === 'add' || e.t === 'mul' ? e.a.some(hasFloat) : e.t === 'pow' ? hasFloat(e.b) || hasFloat(e.e) : e.t === 'fn' ? hasFloat(e.x) : false);
  const tooLong = (E) => C.tex(E).replace(/\\left|\\right/g, '').length > TOO_LONG;
  // an exact value that would be unreadable is replaced by its decimal (kept for the decimal-point mode's f(a))
  function tame(E, force) {
    const v = evalN(E, {});
    if (Number.isFinite(v) && (tooLong(E) || (force && !C.isInt(E))) && isConstE(E)) return C.F(+v.toPrecision(SIG));
    return E;
  }
  // the decimal of a constant, always approximate: 10 figures, from logarithms when a double
  // overflows (e¹⁰⁰⁰) or underflows to 0 (e⁻¹⁰⁰⁰); null when there is none
  function decShow(E, v, params = {}) {
    if (Number.isFinite(v) && v !== 0) return { tex: C.fmtTex(v), txt: C.fmtTxt(v), approx: true, v };
    if (C.isZero(E)) return { tex: '0', txt: '0', approx: false, v: 0 };
    if (!Number.isFinite(v) || v === 0) {
      const q = C.logMag(E, params);
      if (q && Number.isFinite(q.l)) {
        // e^1000/(e^1000 + 1) is ∞/∞ as doubles but about 1: a moderate size prints as a plain decimal
        if (Math.abs(q.l) < 300) { const w = q.s * Math.pow(10, q.l); return { tex: C.fmtTex(w), txt: C.fmtTxt(w), approx: true, v: w }; }
        return { ...C.magShow(q), approx: true, v, big: true };
      }
    }
    return null;
  }
  // does the constant E (whose double is v) have a value? A double that overflows (e¹⁰⁰⁰, 200²⁰⁰), or
  // gives ∞/∞ or ∞ − ∞ (e¹⁰⁰⁰/(1 + e¹⁰⁰⁰)), is finite when its size can be found from logarithms
  function hasValue(E, v, params = {}) {
    if (Number.isFinite(v)) return true;
    if (isNum(E) && E.b) return true;
    const q = C.logMag(E, params);
    return !!(q && Number.isFinite(q.l));
  }
  // is the constant E zero? Not when its double only underflowed (e⁻¹⁰⁰⁰, (10⁻²⁰⁰)²)
  function isZeroVal(E, env = {}) {
    if (C.isZero(E)) return true;
    if (isNum(E)) return false;
    if (evalN(E, env) !== 0) return false;
    const q = C.logMag(E, env);
    return !(q && Number.isFinite(q.l));
  }
  // how a constant value is shown: {tex, txt, approx (digits rounded?), v, sym (an exact symbolic form)}.
  // Rationals stay exact; a big rational (BigInt) is exact or m × 10ⁿ marked approximate; with a decimal
  // point typed, non-integers are decimals; anything holding a float (an overflowed product) is a decimal
  function showVal(E, x, opts = {}) {
    const { dec, big } = opts;
    if (big) { const sh = C.bigShow(big, dec), pf = sh.approx && C.powForm(C.mkBig(big)); return pf ? { tex: `${pf[0]}^{${pf[1]}}`, txt: `${pf[0]}^${pf[1]}`, approx: false, v: C.bigToNum(big), sym: true } : { ...sh, v: C.bigToNum(big) }; }
    const v = evalN(E, opts.params || {});
    // an exact number past 2⁵² (10⁴⁰⁰): its digits, exact when they fit
    if (isNum(E) && E.b) { const sh = C.bigShow(E.b, dec), pf = sh.approx && C.powForm(E); return pf ? { tex: `${pf[0]}^{${pf[1]}}`, txt: `${pf[0]}^${pf[1]}`, approx: false, v, sym: true } : { ...sh, v: C.bigToNum(E.b) }; }
    if (isRat(E)) {
      if (dec && E.d !== 1) return { ...C.bigShow(C.ratToBig(E), true), v };
      return { tex: C.tex(E, x), txt: C.txt(E, x), approx: false, v };
    }
    // (an exact big number written as a power, 2^{60}\ln 2, stays exact with its decimal beside it)
    if (isConstE(E) && (C.inexact(E) || dec || tooLong(E))) { const d = decShow(E, v); if (d) return d; }
    return { tex: C.tex(E, x), txt: C.txt(E, x), approx: false, v, sym: true };
  }
  // a value with its decimal: "√2/2 ≈ 0.7071"; eq is "=" or "\approx" (the shown digits are rounded)
  function exactTex(E, x, opts = {}) {
    const s = showVal(E, x, opts);
    if (!s.sym) return { tex: s.tex, txt: s.txt, approx: null, approxTxt: null, eq: s.approx ? '\\approx' : '=', eqTxt: s.approx ? '≈' : '=', v: s.v, plain: true };
    const d = isConstE(E) ? decShow(E, s.v) : null;
    return { tex: s.tex, txt: s.txt, approx: d ? d.tex : null, approxTxt: d ? d.txt : null, eq: '=', eqTxt: '=', v: s.v, plain: !d };
  }

  // ---------- factored forms the simplifier doesn't reach ----------
  const NOTES0 = () => ({ common: [], commonDen: [], cancel: [], pythag: [], trig: [], cleared: [], expanded: false, poly: false });
  const sameAt = (a, b, x) => [0.37, 1.23, -0.81, 2.9].every((p) => { const u = evalN(a, { [x]: p }), v = evalN(b, { [x]: p }); return !Number.isFinite(u) || Math.abs(u - v) <= 1e-9 * (1 + Math.abs(u)); });
  // f = c · Π pᵢ^nᵢ (polynomials, some nᵢ ≥ 2): f′ = c · Π pᵢ^(nᵢ−1) · Σ nᵢ pᵢ′ Π_{j≠i} pⱼ, so the
  // answer keeps the factors the question was written in: (x − 1)²(x + 2)³ → (x − 1)(x + 2)²(5x + 1)
  // where each factor first appears in the typed expression (by its CAS key, either sign), so the
  // answer keeps the question's order: ((x − 1)²(x + 2))² → (x − 1)³(x + 2)(x + 1)
  function typedOrder(tree) {
    const pos = new Map();
    let i = 0;
    const walk = (n) => {
      if (!n || typeof n !== 'object' || !n.k) return;
      if (n.k !== 'num' && n.k !== 'const') {
        try { const e = C.expand(PR.toExpr(n)); for (const q of [e, C.expand(C.neg(e))]) { const k = C.key(q); if (!pos.has(k)) pos.set(k, i); } } catch (err) { /* not a value */ }
        i++;
      }
      ['a', 'b', 'arg', 'pw'].forEach((k) => walk(n[k]));
    };
    walk(tree);
    return (b) => { const k = C.key(C.expand(b)); return pos.has(k) ? pos.get(k) : Infinity; };
  }
  function polyProductDeriv(fE, x, order) {
    let c = ONE;
    const ps = [];
    for (const f of fE.t === 'mul' ? fE.a : [fE]) {
      if (isRat(f)) { c = C.nmul(c, f); continue; }
      let [b, n] = f.t === 'pow' && isInt(f.e) && f.e.n > 0 ? [f.b, f.e.n] : [f, 1];
      const bp = C.toPoly(b, x);
      if (!has(b, x) || !bp) return null;
      // (1 − x)² = (x − 1)²: each bracket with a positive leading coefficient, the sign into the number
      if (val(bp[bp.length - 1]) < 0) { b = C.expand(C.neg(b)); if (n % 2) c = C.nneg(c); }
      ps.push([b, n]);
    }
    // one repeated base ((x + 1)²(x + 1)³ = (x + 1)⁵) counts too: 5(x + 1)⁴, not the expansion
    if (!ps.some(([, n]) => n >= 2) || (ps.length < 2 && fE.t !== 'pow')) return null;
    if (order) ps.sort((p, q) => order(p[0]) - order(q[0]));
    const Q0 = C.expand(add(...ps.map(([b, n], i) => mul(N(n), C.diff(b, x), ...ps.filter((_, j) => j !== i).map(([q]) => q)))));
    const P = C.toPoly(Q0, x);
    if (!P || !P.length) return null;
    let g = 0, l = 1;
    for (const q of P) { if (!isRat(q)) return null; g = C.gcd(g, q.n); l = lcm(l, q.d); }
    const cont = N((val(P[P.length - 1]) < 0 ? -1 : 1) * (g || 1), l);
    let Q = C.expand(mul(pow(cont, NEG1), Q0));
    // a power of x common to the new bracket comes out too: 2(x² − 1)(3x³ + x) = 2x(x² − 1)(3x² + 1)
    let kx = 0;
    while (kx < P.length - 1 && C.isZero(P[kx])) kx++;
    if (kx && C.toPoly(Q, x).length > kx + 1) Q = C.expand(mul(Q, pow(S(x), N(-kx)))); else kx = 0;
    const common = ps.filter(([, n]) => n >= 2).map(([b, n]) => [b, n - 1]);
    if (kx) { const ix = common.find(([b]) => b.t === 'sym' && b.s === x); if (ix) ix[1] += kx; else common.unshift([S(x), kx]); }
    const commonE = common.map(([b, n]) => pow(b, N(n)));
    const coef = C.nmul(c, cont);
    const e = mul(coef, ...commonE, Q);
    // written in the question's order: the number, the common factors, then the new bracket
    const pieces = [...commonE, ...(isOne(Q) ? [] : [Q])].map((f) => ({ tex: f.t === 'add' ? `\\left(${C.tex(f, x)}\\right)` : C.tex(f, x), txt: f.t === 'add' ? `(${C.txt(f, x)})` : C.txt(f, x) }));
    const cs = isOne(coef) ? '' : C.isNeg(coef) ? (val(coef) === -1 ? '-' : C.tex(coef, x)) : C.tex(coef, x);
    const ct = isOne(coef) ? '' : val(coef) === -1 ? '-' : C.txt(coef, x);
    // a space between letters ("x (x + 1)" needs none), never after the number in front ("2x")
    const joinP = (k, lead) => pieces.reduce((s, p) => s + (s && !/^-?\d+$/.test(s) && !/^[(\\]/.test(p[k]) && /[a-z0-9}]$/i.test(s) && !/^\\left/.test(p[k]) ? ' ' : '') + p[k], lead);
    const notes = NOTES0();
    notes.common.push(pieces.slice(0, -1).map((p) => p.tex).join('')); notes.expanded = true;
    return { fr: null, e, tex: joinP('tex', cs), txt: joinP('txt', ct), changed: true, notes };
  }
  // a rational function of x written as one fraction in lowest terms with the bottom factored, when
  // the simplifier left a fraction inside a fraction: 1/(1 + 1/(1 + 1/x)) → f′ = −1/(2x + 1)²
  function isRatFn(e, x) {
    if (isNum(e)) return isRat(e);
    if (e.t === 'sym') return e.s === x;
    if (e.t === 'add' || e.t === 'mul') return e.a.every((t) => isRatFn(t, x));
    if (e.t === 'pow') return isInt(e.e) && isRatFn(e.b, x);
    return false;
  }
  function pgcd(a, b) {
    for (let i = 0; i < 50 && b.length; i++) { const [, r] = C.pdivmod(a, b); [a, b] = [b, r]; }
    const lc = a[a.length - 1];
    return a.map((q) => C.ndiv(q, lc));
  }
  function ratForm(e, x) {
    if (!isRatFn(e, x)) return null;
    const t = tog(e);
    if (!t) return null;
    let P = C.toPoly(t.n, x), D = C.toPoly(mul(N(t.k), ...[...t.fs.values()].map((f) => pow(f.b, N(f.p)))), x);
    if (!P || !D || !P.every(isRat) || !D.every(isRat)) return null;
    const g = pgcd(P, D);
    if (g.length > 1) { P = C.pdivmod(P, g)[0]; D = C.pdivmod(D, g)[0]; }
    // the bottom as (dx − n)^m factors from its rational roots, and what is left
    const { roots, rest } = C.rationalRoots(D);
    let k = rest.length === 1 ? rest[0] : ONE;
    const facs = [];
    for (const { r, m } of roots) { facs.push(pow(add(mul(N(r.d), S(x)), N(-r.n)), N(-m))); k = C.nmul(k, C.numPow(N(1, r.d), N(m))); }
    const restE = rest.length > 1 ? C.fromPoly(rest, x) : null;
    const out = mul(pow(k, NEG1), C.fromPoly(P, x), ...facs, ...(restE ? [pow(restE, NEG1)] : []));
    return sameAt(out, e, x) ? out : null;
  }
  function betterForm(simp, prevE, x, k, tree) {
    const pp = polyProductDeriv(prevE, x, tree ? typedOrder(tree) : null);
    if (pp && isRatFn(simp.e, x) && sameAt(pp.e, simp.e, x)) return pp;
    if (nestedFracs(simp.tex.replace(/\^\{[^{}]*\}/g, '')) > 0) {
      const rf = ratForm(simp.e, x);
      if (rf) {
        const notes = simp.notes ? { ...simp.notes } : NOTES0();
        notes.commonDen = [...(notes.commonDen || []), C.tex(mul(...(rf.t === 'mul' ? rf.a : [rf]).filter((f) => f.t === 'pow' && isNum(f.e) && val(f.e) < 0).map((f) => pow(f.b, C.nneg(f.e)))), x)];
        return { fr: null, e: rf, tex: C.tex(rf, x), txt: C.txt(rf, x), changed: true, notes };
      }
    }
    return simp;
  }

  // ---------- derivative of a one-variable function, any order ----------
  function chainOrders(tree, x, n, used, params, fE) {
    const res = [];
    let ast = tree, prevE = fE;
    for (let k = 1; k <= n; k++) {
      const r = DV.derive(ast, x, { used });
      const simp = { ...betterForm(SP.simplify(r.d, x, [x]), prevE, x, k, k === 1 ? tree : null) };
      // coefficients shown to 10 figures (a 40-digit integer): the line reads "≈"
      simp.approx = C.inexact(simp.e);
      const check = checkDeriv(prevE, simp.e, x, params);
      res.push({ k, raw: r.d, step: r.step, simp, check, inputAst: ast });
      if (C.size(simp.e) > 2500) break;
      ast = (simp.fr && SP.frAst(simp.fr, x)) || SP.toAst(simp.e, x);
      prevE = simp.e;
    }
    return res;
  }
  function buildOrderSteps(res, x, fTex) {
    const steps = [];
    if (res.length === 1) {
      const r = res[0];
      steps.push(r.step);
      const s = simplifyStep(primeLabel(1, 'f', x), r.raw, r.simp, x);
      if (s) steps.push(s);
      return steps;
    }
    for (const r of res) {
      const items = [];
      if (r.k === 1) items.push({ p: `Differentiate $f(${dvar(x)}) = ${fTex}$.` });
      else items.push({ p: `Differentiate $${primeLabel(r.k - 1, 'f', x)} = ${res[r.k - 2].simp.tex}$ again.` });
      items.push({ s: r.step });
      if (r.simp.changed) items.push({ p: simplifySentence(r.simp.notes) });
      items.push({ m: `${primeLabel(r.k, 'f', x)} ${r.simp.approx ? '\\approx' : '='} ${r.simp.tex}` });
      steps.push({ rule: `${ordName(r.k)} derivative`, items });
    }
    return steps;
  }

  // stationary points of f in [x0, x1], classified with the second derivative test
  function stationary(out, x0 = -10, x1 = 10, max = 8) {
    if (!out || !out.d1) return [];
    const x = out.x, env = { ...out.params };
    const f = fnOf(out.f, x, { ...env }), d = fnOf(out.d1, x, { ...env });
    const d2E = out.d2 || (out.d2 = C.diff(out.d1, x));
    const d2 = fnOf(d2E, x, { ...env });
    const n = 1600, pts = [];
    let prev = null;
    const span = x1 - x0;
    const addRoot = (c) => { if (!pts.some((p) => Math.abs(p - c) < span * 2e-4)) pts.push(c); };
    // "zero" is relative to the size of f′ in view: in the flat tails of e^(−x²) f′ is 10⁻⁴⁰ but
    // not zero, and a run of exact zeros (underflow) is not a stationary point either
    const ys = [];
    let big = 0;
    for (let i = 0; i <= n; i++) { const y = d(x0 + span * i / n); ys.push(y); if (Number.isFinite(y)) big = Math.max(big, Math.abs(y)); }
    const tol = 1e-9 * big;
    // f′ near c when its formula is 0/0 at c itself (|cos x − 1| at 0: sin x·(cos x − 1)/|cos x − 1|)
    const dNear = (c) => { const v = d(c); if (Number.isFinite(v)) return Math.abs(v); const q = 1e-7 * Math.max(1, Math.abs(c)); return Math.max(Math.abs(d(c - q)), Math.abs(d(c + q))); };
    for (let i = 0; i <= n; i++) {
      const t = x0 + span * i / n, y = ys[i];
      if (y === 0 && ys[i - 1] !== 0 && ys[i + 1] !== 0) addRoot(t);
      // a gap in f′ (0/0) where f is defined, the slope changes sign or is tiny either side, and is ~0 next to it
      if (!Number.isFinite(y) && i > 0 && i < n && Number.isFinite(f(t)) && (ys[i - 1] * ys[i + 1] < 0 || Math.max(Math.abs(ys[i - 1]), Math.abs(ys[i + 1])) < 1e-3 * big) && dNear(t) < 1e-6 * big) addRoot(t);
      if (prev && Number.isFinite(y) && Number.isFinite(prev.y) && prev.y * y < 0) {
        let a = prev.t, b = t, ya = prev.y;
        let c = null;
        for (let k = 0; k < 70; k++) { const m = (a + b) / 2, ym = d(m); if (!Number.isFinite(ym)) { c = m; break; } if (ya * ym <= 0) b = m; else { a = m; ya = ym; } }
        if (c === null) c = (a + b) / 2;
        // a sign change through a pole is not a root; where the formula is 0/0 the slope next to it counts
        const fc = f(c);
        if (Number.isFinite(fc) && dNear(c) < 1e-6 * (1 + Math.abs(prev.y) + Math.abs(y))) addRoot(c);
      }
      // touching roots: local minimum of |f'| that is ~0
      if (prev && prev.prev && Number.isFinite(y) && Number.isFinite(prev.y) && Number.isFinite(prev.prev.y)) {
        const a0 = Math.abs(prev.prev.y), a1 = Math.abs(prev.y), a2 = Math.abs(y);
        if (a1 < a0 && a1 < a2 && a1 < 1e-3 * big) {
          let lo = prev.prev.t, hi = t;
          for (let k = 0; k < 80; k++) { const m1 = lo + (hi - lo) / 3, m2 = hi - (hi - lo) / 3; if (Math.abs(d(m1)) < Math.abs(d(m2))) hi = m2; else lo = m1; }
          const c = (lo + hi) / 2;
          if (Math.abs(d(c)) < tol * 10 && Number.isFinite(f(c))) addRoot(c);
        }
      }
      prev = { t, y, prev };
      if (prev.prev) prev.prev.prev = null;
    }
    pts.sort((a, b) => a - b);
    const list = [];
    for (const c0 of pts.slice(0, max * 2)) {
      let c = c0;
      let cE = identify(c);
      if (cE && Math.abs(evalN(cE, {}) - c) < 1e-7 * (1 + Math.abs(c))) c = evalN(cE, {}); else cE = null;
      if (Object.keys(env).length) cE = null;
      const yv = f(c);
      if (!Number.isFinite(yv)) continue;
      let kind;
      const s2 = d2(c);
      const scale = 1 + Math.abs(yv);
      if (Number.isFinite(s2) && s2 > 1e-7 * scale) kind = 'min';
      else if (Number.isFinite(s2) && s2 < -1e-7 * scale) kind = 'max';
      else {
        const h = Math.max(1e-4, span * 1e-4);
        const l = d(c - h), r = d(c + h);
        if (l < 0 && r > 0) kind = 'min'; else if (l > 0 && r < 0) kind = 'max'; else kind = 'inflection';
      }
      let yE = null;
      if (cE) { try { yE = subsVar(out.f, x, cE); if (C.size(yE) > 40 || !Number.isFinite(evalN(yE, {}))) yE = null; } catch (e) { yE = null; } }
      if (!yE) { const yi = identify(yv); if (yi && !Object.keys(env).length) yE = yi; }
      list.push({ x: c, y: yv, xE: cE, yE, kind, d2: s2 });
      if (list.length >= max) break;
    }
    return list;
  }

  // points where f is defined but has no derivative (corners, cusps, vertical tangents)
  // the expressions whose zeros can be corners, cusps or ends of the domain: u in |u| and in u^(p/q), p/q < 1
  function kinkInners(fE, x) {
    const inners = [];
    const walk = (e) => {
      if (e.t === 'fn') {
        if (e.f === 'abs') inners.push(e.x);
        // arccos u and arcsin u have corners where u reaches ±1 (arccos(cos x) at 0, π, …): zeros of 1 − u²
        if ((e.f === 'acos' || e.f === 'asin') && has(e.x, x)) inners.push(sub(ONE, pow(e.x, C.TWO)));
        walk(e.x);
      }
      else if (e.t === 'pow') { if (isNum(e.e) && !(isRat(e.e) && e.e.d === 1) && val(e.e) < 1 && has(e.b, x)) inners.push(e.b); if (isNum(e.e) && val(e.e) < 0 && has(e.b, x)) inners.push(e.b); walk(e.b); walk(e.e); }
      else if (e.t === 'add' || e.t === 'mul') e.a.forEach(walk);
    };
    walk(fE);
    return inners;
  }
  function kinks(out, x0 = -10, x1 = 10) {
    if (!out || !out.f) return [];
    const x = out.x, env = { ...out.params };
    const f = fnOf(out.f, x, { ...env });
    const inners = kinkInners(out.f, x);
    if (!inners.length) return [];
    const cands = [];
    const n = 800, span = x1 - x0;
    for (const g0 of inners) {
      const g = fnOf(g0, x, { ...env });
      let pt = null, py = null;
      for (let i = 0; i <= n; i++) {
        const t = x0 + span * i / n, y = g(t);
        if (y === 0) cands.push(t);
        else if (pt !== null && Number.isFinite(y) && Number.isFinite(py) && py * y < 0) {
          let a = pt, b = t, ya = py;
          for (let k = 0; k < 70; k++) { const m = (a + b) / 2, ym = g(m); if (ya * ym <= 0) b = m; else { a = m; ya = ym; } }
          // a sign change through a pole (tan x at π/2) is not a zero
          const c = (a + b) / 2;
          if (Math.abs(g(c)) < 1e-6 * (1 + Math.abs(py) + Math.abs(y))) cands.push(c);
        }
        pt = t; py = y;
      }
      // zeros that only touch 0 (1 − cos x at 2π): a local minimum of |g| that is 0 to rounding
      const ys = [];
      let big = 0;
      for (let i = 0; i <= n; i++) { const y = Math.abs(g(x0 + span * i / n)); ys.push(y); if (Number.isFinite(y)) big = Math.max(big, y); }
      for (let i = 1; i < n; i++) {
        if (!(ys[i] < ys[i - 1] && ys[i] <= ys[i + 1] && ys[i] > 0 && ys[i] < 1e-2 * big)) continue;
        let lo = x0 + span * (i - 1) / n, hi = x0 + span * (i + 1) / n;
        for (let k = 0; k < 100; k++) { const m1 = lo + (hi - lo) / 3, m2 = hi - (hi - lo) / 3; if (Math.abs(g(m1)) < Math.abs(g(m2))) hi = m2; else lo = m1; }
        let c = (lo + hi) / 2;
        // the minimum is flat, so c is only good to about 10⁻⁸: snap to a nearby multiple of π/12 that is as good
        const s = Math.round(c / (Math.PI / 12)) * Math.PI / 12;
        if (Math.abs(s - c) < 1e-6 && Math.abs(g(s)) <= Math.abs(g(c))) c = s;
        if (Math.abs(g(c)) < 1e-12 * (1 + big)) cands.push(c);
      }
    }
    const res = [];
    for (let c of cands) {
      const id = identify(c);
      if (id && Math.abs(evalN(id, {}) - c) < 1e-8) c = evalN(id, {});
      if (res.some((r) => Math.abs(r.x - c) < 1e-6)) continue;
      // where the formula divides by 0 (arctan(1/x) at 0) f is undefined: no corner or cusp to report
      if (casDivZero(out.f, { ...env, [x]: c })) continue;
      const k = classifyAt(f, c);
      if (k) res.push({ x: c, xE: id && !Object.keys(env).length ? id : null, ...k });
      if (res.length >= 40) break;
    }
    return res;
  }
  // the steps 10⁻⁶ and 10⁻⁸ first; if they see nothing, 10⁻⁴ and 10⁻⁶, because f(a ± h) − f(a) can cancel
  // to nothing for a tiny step (√(1 − cos x) at 0: 1 − cos 10⁻⁸ is 0 in floating point)
  function classifyAt(f, c) {
    let k = classifyPoint(f, c), h = 1e-5;
    if (!k) { k = classifyPoint(f, c, 1e-4, 1e-6); h = 1e-4; }
    if (!k || k.kind !== 'corner') return k;
    // the one-sided slopes to O(h²) (Richardson), good enough to recognise −4, −1, √2/2…
    const fc = f(c);
    const sl = (q) => (fc - f(c - q)) / q, sr = (q) => (f(c + q) - fc) / q;
    return { ...k, left: 2 * sl(h / 2) - sl(h), right: 2 * sr(h / 2) - sr(h), rough: true };
  }
  function classifyPoint(f, c, h1 = 1e-6, h2 = 1e-8) {
    const fc = f(c);
    if (!Number.isFinite(fc)) return null;
    const sl = (h) => (fc - f(c - h)) / h, sr = (h) => (f(c + h) - fc) / h;
    const L1 = sl(h1), L2 = sl(h2), R1 = sr(h1), R2 = sr(h2);
    const infL = Number.isFinite(L1) && Math.abs(L2) > 1.8 * Math.abs(L1) && Math.abs(L2) > 50;
    const infR = Number.isFinite(R1) && Math.abs(R2) > 1.8 * Math.abs(R1) && Math.abs(R2) > 50;
    const hasL = Number.isFinite(L1) && Number.isFinite(L2), hasR = Number.isFinite(R1) && Number.isFinite(R2);
    if (!hasL && !hasR) return null;
    if (!hasL || !hasR) {
      const inf = hasL ? infL : infR;
      return inf ? { kind: 'endpoint', left: hasL ? L2 : null, right: hasR ? R2 : null } : null;
    }
    if (infL && infR) return { kind: Math.sign(L2) === Math.sign(R2) ? 'vertical' : 'cusp', left: L2, right: R2 };
    if (infL || infR) return { kind: 'cusp', left: L2, right: R2 };
    // a corner only when the gap between the one-sided slopes stays as the step shrinks (on a smooth
    // curve it shrinks with the step)
    const gap1 = Math.abs(L1 - R1), gap2 = Math.abs(L2 - R2);
    if (gap1 > 1e-4 * (1 + Math.abs(L1) + Math.abs(R1)) && gap2 > 0.5 * gap1) return { kind: 'corner', left: L1, right: R1 };
    return null;
  }
  // f′(a) as the limit of the formula for f′, when the formula itself is 0/0 at a (x|x|, |x|³ at 0)
  function derivLimit(dE, x, params, a) {
    const d = fnOf(dE, x, { ...params });
    const s = Math.max(1, Math.abs(a));
    let last = null;
    for (let k = 4; k <= (a === 0 ? 30 : 13); k++) {
      const h = s * Math.pow(10, -k), L = d(a - h), R = d(a + h);
      if (Number.isFinite(L) && Number.isFinite(R)) last = { L, R };
    }
    if (!last) return null;
    const { L, R } = last;
    if (Math.abs(L - R) > 1e-6 * (1 + Math.abs(L) + Math.abs(R))) return null;
    const v = (L + R) / 2;
    if (Math.abs(v) < 1e-6) return ZERO;
    const id = identify(v);
    if (id && Math.abs(evalN(id, {}) - v) < 1e-7 * (1 + Math.abs(v))) return id;
    return C.F(+v.toPrecision(6));
  }

  // lim f(x) as x → a from both sides, when the values settle on one number ({tex, v}), else null
  function twoSidedLimit(f, a) {
    const s0 = Math.max(1, Math.abs(a)), vals = [];
    for (let k = 4; k <= 8; k++) { const h = s0 * Math.pow(10, -k), L = f(a - h), R = f(a + h); if (!Number.isFinite(L) || !Number.isFinite(R)) return null; vals.push(L, R); }
    const v = vals[vals.length - 1], tol = 1e-6 * (1 + Math.abs(v));
    if (vals.slice(4).some((w) => Math.abs(w - v) > tol)) return null;
    if (Math.abs(v) < 1e-7) return { tex: '0', v: 0 };
    const id = identify(v, 1e-7);
    return id ? { tex: C.tex(id), v } : { tex: '\\approx ' + approxTex(v, 6), v };
  }
  // does the formula as typed divide by 0 at x = a? (checked on the parse tree, before the CAS cancels x²/x)
  function divZeroAt(tree, x, aE, env) {
    const zeroAt = (n) => {
      if (!n) return false;
      let z;
      try { z = subsVar(PR.toExpr(n), x, aE); } catch (e) { return false; }
      if (C.isZero(z)) return true;
      if (isNum(z) && !isRat(z)) return false;
      return isConstE(z) && isZeroVal(z, env);
    };
    const negPow = (n) => { try { const p = evalN(subsVar(PR.toExpr(n), x, aE), env); return Number.isFinite(p) && p < 0; } catch (e) { return false; } };
    const walk = (n) => {
      if (!n || typeof n !== 'object') return false;
      if (n.k === 'bin' && n.op === '/' && zeroAt(n.b)) return true;
      if (n.k === 'bin' && n.op === '^' && negPow(n.b) && zeroAt(n.a)) return true;
      return ['a', 'b', 'arg', 'pw'].some((k) => walk(n[k]));
    };
    return walk(tree);
  }
  // the same on a CAS expression: a negative power of something that is 0 there
  function casDivZero(e, env) {
    if (e.t === 'pow' && isNum(e.e) && val(e.e) < 0 && evalN(e.b, env) === 0 && isZeroVal(e.b, env)) return true;
    if (e.t === 'add' || e.t === 'mul') return e.a.some((t) => casDivZero(t, env));
    if (e.t === 'pow') return casDivZero(e.b, env) || casDivZero(e.e, env);
    if (e.t === 'fn') return casDivZero(e.x, env);
    return false;
  }

  // ---------- modes ----------
  function solveDerivative(input) {
    const { s, v: typedVar } = cleanFn(input.expr);
    if (!s) return { empty: true };
    noEquation(s);
    const tree = parseExpr(s, 'expr', '');
    const x = pickVar(tree, boxVar(input.variable) || typedVar);
    const f = PR.toExpr(tree);
    const params = paramsFor(f, [x]);
    const used = [...PR.vars(tree)];
    const n = Math.max(1, Math.min(20, input.order | 0 || 1));
    const t0 = now();
    const res = chainOrders(tree, x, n, used, params, f);
    const fTex = PR.astTex(tree);
    const out = { mode: 'derivative', x, f, tree, fTex, params: Object.keys(params), order: res.length, results: res, notes: [] };
    out.final = res[res.length - 1].simp;
    out.d1 = res[0].simp.e;
    out.steps = buildOrderSteps(res, x, fTex);
    out.check = { ok: res.every((r) => r.check.ok), good: res.reduce((a, r) => a + r.check.good, 0), bad: res.reduce((a, r) => a + r.check.bad, 0), badAt: (res.find((r) => r.check.bad) || {}).check?.badAt ?? null, order: (res.find((r) => !r.check.ok) || {}).k };
    out.dn = out.final.e;
    const other = /^[a-z]$/.test(x) ? x.toUpperCase() : /^[A-Z]$/.test(x) ? x.toLowerCase() : null;
    if (!has(f, x) && other && has(f, other)) out.notes.push({ kind: 'warn', text: `The expression has $${other}$ but not $${x}$: letters are case-sensitive, so ${/[A-Z]/.test(x) ? `capital $${x}$` : `lower-case $${x}$`} is a different letter and the derivative with respect to it is $0$. To differentiate with respect to $${other}$, type ${other} in the d/d□ box.` });
    else if (!has(f, x)) out.notes.push({ kind: 'info', text: `The expression doesn't contain $${dvar(x)}$, so it is a constant and its derivative is $0$.` });
    if (usesLog10(tree)) out.notes.push(LOG_NOTE);
    if ((input.order | 0) > 20) out.notes.push({ kind: 'warn', text: `This solver goes up to the 20th derivative, so this is $${primeLabel(20, 'f', x)}$, not the ${input.order | 0}th.` });
    if (n > res.length) out.notes.push({ kind: 'warn', text: `Stopped after the ${ordName(res.length).toLowerCase()} derivative because the expressions became too large.` });
    out.kinks = kinks(out);
    out.ms = now() - t0;
    return out;
  }
  const now = () => (typeof performance !== 'undefined' ? performance.now() : Date.now());

  // y = mx + c, slope first (as a textbook writes a line)
  // sm, sc: simplified forms ({tex, txt}) of the slope and the constant, used instead of the CAS's own
  function lineOut(m, c, x, sm, sc, approxLine) {
    const X = S(x), xv = dvar(x), xt = vtxt(x);
    let mt = '', mx = '';
    if (!C.isZero(m)) {
      if (isNum(m) && val(m) === 1) { mt = xv; mx = xt; }
      else if (isNum(m) && val(m) === -1) { mt = '-' + xv; mx = '-' + xt; }
      // a slope written with the variable already on top: −x/(4(ln 2 + 1))
      else if (sm && sm.xIn) { mt = sm.tex; mx = sm.txt; }
      else if (sm) { const sum = DV.topSum(sm.tex); mt = sum ? `\\left(${sm.tex}\\right)${xv}` : `${sm.tex}${xv}`; mx = sum || /\//.test(sm.txt) ? `(${sm.txt})${xt}` : `${sm.txt}${xt}`; }
      else if (m.t === 'add') { mt = `\\left(${C.tex(m, x)}\\right)${xv}`; mx = `(${C.txt(m, x)})${xt}`; }
      else { mt = C.tex(mul(m, X), x); mx = C.txt(mul(m, X), x); }
    }
    let ct = '', cx = '';
    if (!C.isZero(c)) {
      const t = sc ? sc.tex : C.tex(c, x), tx = sc ? sc.txt : C.txt(c, x);
      if (!mt) { ct = t; cx = tx; }
      else if (!sc && C.isNeg(c)) { ct = ' - ' + C.tex(C.neg(c), x); cx = ' - ' + C.txt(C.neg(c), x); }
      // a leading minus belongs to the first term only, so it folds into the sign even when c is a sum
      else if (/^-/.test(t) && /^-/.test(tx)) { ct = ' - ' + t.slice(1); cx = ' - ' + tx.slice(1); }
      else { ct = ' + ' + t; cx = ' + ' + tx; }
    }
    if (!mt && !ct) { ct = '0'; cx = '0'; }
    // rounded coefficients: the line is approximate
    const ap = approxLine || (sm && sm.approx) || (sc && sc.approx);
    return { tex: `y ${ap ? '\\approx' : '='} ${mt}${ct}`, txt: `y ${ap ? '≈' : '='} ${mx}${cx}`, approx: !!ap };
  }
  // how many \frac sit inside another \frac
  function nestedFracs(t) {
    let n = 0, depth = 0;
    const open = []; // for each \frac being read: its brace depth and how many of its two groups have closed
    for (let i = 0; i < t.length; i++) {
      if (t.startsWith('\\frac', i)) { if (open.length) n++; open.push({ d: depth, g: 0 }); i += 4; continue; }
      if (t[i] === '{') depth++;
      else if (t[i] === '}') {
        depth--;
        const top = open[open.length - 1];
        if (top && depth === top.d && ++top.g === 2) open.pop();
      }
    }
    return n;
  }
  // ---------- tidy coefficients for line equations (constants built from ln 2, π, √3, e⁵, …) ----------
  // A value is held as n / (k · Π bᵖ): n a CAS expression with no fractions inside, k a positive
  // integer, fs the other factors of the bottom (sums such as ln 2 + 1, or e⁵). Building it clears
  // fractions inside fractions, takes common numbers out (4 ln 2 + 4 = 4(ln 2 + 1)), cancels them
  // against the bottom, and rationalises a + b√q.
  const lcm = (a, b) => a / C.gcd(a, b) * b;
  let surdOK = false; // rationalise a + b√q bottoms (only while building a normal's slope)
  const ratTerms = (e) => (e.t === 'add' ? e.a : [e]).every((t) => isRat(C.splitCoef(t)[0]));
  // e = g · rest, g a positive rational and rest's coefficients coprime integers
  function rcontent(e) {
    if (!ratTerms(e)) return [ONE, e];
    let gn = 0, gd = 1;
    for (const t of e.t === 'add' ? e.a : [e]) { const c = C.splitCoef(t)[0]; gn = C.gcd(gn, c.n); gd = lcm(gd, c.d); }
    if (!gn) return [ONE, e];
    const g = N(gn, gd);
    return [g, C.expand(mul(pow(g, NEG1), e))];
  }
  const allNeg = (e) => (e.t === 'add' ? e.a.every((t) => C.isNeg(t)) : C.isNeg(e));
  // a + b√q with rational a, b and integer q
  function surdPair(r) {
    if (r.t !== 'add' || r.a.length !== 2) return null;
    let a = null, b = null, q = null;
    for (const t of r.a) {
      if (isRat(t)) { a = t; continue; }
      const [c, s] = C.splitCoef(t);
      if (isRat(c) && s.t === 'pow' && C.isInt(s.b) && isRat(s.e) && s.e.n === 1 && s.e.d === 2) { b = c; q = s.b; } else return null;
    }
    return a && b ? { a, b, q } : null;
  }
  const fac = (b, p) => ({ b, p });
  function tmul(A, B) {
    const n = C.expand(mul(A.n, B.n));
    if (C.size(n) > 60) return null;
    const fs = new Map(A.fs);
    for (const [k, f] of B.fs) fs.set(k, fac(f.b, (fs.has(k) ? fs.get(k).p : 0) + f.p));
    return { n, k: A.k * B.k, fs };
  }
  function tpow(A, p) {
    let r = { n: ONE, k: 1, fs: new Map() };
    for (let i = 0; i < p; i++) { r = tmul(r, A); if (!r) return null; }
    return r;
  }
  // 1 / A
  function tinv(A) {
    if (C.isZero(A.n)) return null;
    let top = mul(N(A.k), ...[...A.fs.values()].map((f) => pow(f.b, N(f.p))));
    let [g, r] = rcontent(A.n);
    if (allNeg(r)) { r = C.neg(r); top = C.neg(top); }
    // A.n = g·r: 1/A = top / (g·r) = top·g.d / (g.n · r)
    top = mul(top, N(g.d));
    if (isNum(r)) return norm({ n: C.expand(mul(top, pow(r, NEG1))), k: g.n, fs: new Map() });
    const sp = surdPair(r);
    // 1/(a + b√q) = (a − b√q)/(a² − b²q), when the top is a plain number (−2/(1 − √3) = 1 + √3); with
    // a symbolic top the conjugate only spreads it over more terms
    if (sp && surdOK && isNum(C.expand(top))) {
      const conj = add(sp.a, mul(C.nneg(sp.b), pow(sp.q, C.HALF)));
      const d = C.nadd(C.nmul(sp.a, sp.a), C.nneg(C.nmul(C.nmul(sp.b, sp.b), sp.q)));
      if (!C.isZero(d)) return norm({ n: C.expand(mul(top, conj, pow(d, NEG1))), k: g.n, fs: new Map() });
    }
    const fs = new Map();
    if (r.t === 'pow' && isInt(r.e) && r.e.n > 0) fs.set(C.key(r.b), fac(r.b, r.e.n));
    else fs.set(C.key(r), fac(r, 1));
    return norm({ n: C.expand(top), k: g.n, fs });
  }
  // take the content of the top out, and cancel it (and a factor the top equals) against the bottom
  function norm(A) {
    if (!A) return null;
    let { n, k } = A;
    const fs = new Map(A.fs);
    if (!ratTerms(n)) return { n, k, fs };
    const [g, r] = rcontent(n);
    if (C.isZero(n)) return { n: ZERO, k: 1, fs: new Map() };
    // n = r · g.n / g.d
    k *= g.d;
    let top = g.n;
    const c = C.gcd(top, k);
    top /= c; k /= c;
    let rest = r;
    for (const [key, f] of fs) {
      if (C.key(rest) === key) { rest = ONE; if (f.p > 1) fs.set(key, fac(f.b, f.p - 1)); else fs.delete(key); break; }
      if (C.key(C.neg(rest)) === key) { rest = NEG1; if (f.p > 1) fs.set(key, fac(f.b, f.p - 1)); else fs.delete(key); break; }
    }
    return { n: C.expand(mul(N(top), rest)), k, fs };
  }
  function tog(e, depth = 0) {
    if (depth > 10) return null;
    if (isRat(e)) return { n: N(e.n), k: e.d, fs: new Map() };
    if (isNum(e)) return { n: e, k: 1, fs: new Map() };
    if (e.t === 'add') {
      const ps = e.a.map((t) => tog(t, depth + 1));
      if (ps.some((p) => !p)) return null;
      let K = 1;
      const F = new Map();
      for (const p of ps) { K = lcm(K, p.k); for (const [key, f] of p.fs) if (!F.has(key) || F.get(key).p < f.p) F.set(key, f); }
      if (K > 1e9) return null;
      const n = add(...ps.map((p) => C.expand(mul(p.n, N(K / p.k), ...[...F].map(([key, f]) => pow(f.b, N(f.p - (p.fs.has(key) ? p.fs.get(key).p : 0))))))));
      if (C.size(n) > 60) return null;
      return norm({ n, k: K, fs: F });
    }
    if (e.t === 'mul') {
      let acc = { n: ONE, k: 1, fs: new Map() };
      for (const t of e.a) { const p = tog(t, depth + 1); if (!p) return null; acc = tmul(acc, p); if (!acc) return null; }
      return norm(acc);
    }
    if (e.t === 'pow' && isInt(e.e) && e.e.n < 0) {
      const p = tog(e.b, depth + 1);
      const q = p && tinv(p);
      return q && norm(tpow(q, -e.e.n));
    }
    // π^(−1/2) = 1/√π goes to the bottom
    if (e.t === 'pow' && isRat(e.e) && e.e.d !== 1 && e.e.n < 0) {
      const p = tog(pow(e.b, C.nneg(e.e)), depth + 1);
      return p && norm(tinv(p));
    }
    if (e.t === 'pow' && isInt(e.e) && e.e.n > 1 && e.b.t === 'add') {
      const p = tog(e.b, depth + 1);
      if (!p) return null;
      return p.fs.size || p.k !== 1 ? norm(tpow(p, e.e.n)) : { n: e, k: 1, fs: new Map() };
    }
    return { n: e, k: 1, fs: new Map() };
  }
  // the variable to order a constant's terms by: powers of e (e² + 3e + 3), or of π
  const ordVar = (e, x) => (has(e, 'e') ? 'e' : has(e, 'pi') ? 'pi' : x);
  // a sum of constants with the plain number last ("ln 2 + 1", not "1 + ln 2") unless that puts a minus first
  function sumOut(e, x, plainText) {
    if (e.t !== 'add') return plainText ? C.txt(e, x) : C.tex(e, x);
    const v = ordVar(e, x);
    let ts = C.orderTerms(e.a, v);
    const i = ts.findIndex((t) => isNum(t));
    if (i === 0 && ts.length > 1 && !C.isNeg(ts[1])) ts = [...ts.slice(1), ts[0]];
    const one = (t) => (plainText ? C.txt(t, v) : C.tex(t, v));
    return ts.map((t, j) => (j === 0 ? one(t) : C.isNeg(t) ? ' - ' + one(C.neg(t)) : ' + ' + one(t))).join('');
  }
  // √q (q an integer) that is a factor of every term of the sum n, or null
  function commonSurd(n) {
    let cand = null;
    for (const t of n.a) {
      const ss = (t.t === 'mul' ? t.a : [t]).filter((f) => f.t === 'pow' && C.isInt(f.b) && isRat(f.e) && f.e.n === 1 && f.e.d === 2);
      cand = cand ? cand.filter((q) => ss.some((r) => C.eq(q, r))) : ss;
      if (!cand.length) return null;
    }
    return cand && cand[0];
  }
  // TeX and text for A; withX puts the variable on top ("−x/(4(ln 2 + 1))") when the top is one term
  function togOut(A, x, withX) {
    const X = S(x);
    const facs = [...A.fs.values()];
    let n = A.n, sign = '';
    if (n.t !== 'add' && C.isNeg(n)) { sign = '-'; n = C.neg(n); }
    const topSum = n.t === 'add';
    const xOnTop = withX && !topSum;
    let topT = xOnTop ? C.tex(mul(n, X), x) : sumOut(n, x), topX = xOnTop ? C.txt(mul(n, X), x) : sumOut(n, x, true);
    if (!facs.length && A.k === 1) return { tex: sign + topT, txt: sign + topX, xIn: xOnTop };
    // a surd in every term of the top comes out: (2√2 − √2 ln 2)/2 = √2(2 − ln 2)/2
    const sq = topSum && !xOnTop ? commonSurd(n) : null;
    if (sq) {
      const rest = C.expand(mul(n, pow(sq, NEG1)));
      if (rest.t === 'add') { topT = `${C.tex(sq, x)}\\left(${sumOut(rest, x)}\\right)`; topX = `${C.txt(sq, x)} (${sumOut(rest, x, true)})`; }
    }
    const pieces = facs.map((f) => ({ t: f.b.t === 'add' && f.p === 1 && (facs.length > 1 || A.k > 1) ? `\\left(${sumOut(f.b, x)}\\right)` : f.b.t === 'add' && f.p === 1 ? sumOut(f.b, x) : C.tex(pow(f.b, N(f.p)), x), x: f.b.t === 'add' && f.p === 1 ? `(${sumOut(f.b, x, true)})` : C.txt(pow(f.b, N(f.p)), x) }));
    let bot = A.k > 1 ? String(A.k) : '';
    for (const p of pieces) bot += bot && /^\d/.test(p.t) ? ' \\cdot ' + p.t : bot && /[a-zA-Z}]$/.test(bot) && /^[a-zA-Z]/.test(p.t) ? ' ' + p.t : p.t;
    // text: 4(ln(2) + 1), and the whole bottom bracketed when it is more than one plain piece
    const several = pieces.length + (A.k > 1 ? 1 : 0) > 1;
    const xs = [A.k > 1 ? String(A.k) : '', ...pieces.map((p) => (several ? p.x : p.x.replace(/^\((.*)\)$/, '$1')))].filter(Boolean);
    const botX = xs.reduce((s, p) => (!s ? p : p.startsWith('(') ? s + p : s + ' ' + p), '');
    const botTxt = several || /[+\- ]/.test(botX) ? `(${botX})` : botX;
    return { tex: `${sign}\\frac{${topT}}{${bot}}`, txt: `${sign}${topSum ? `(${topX})` : topX}/${botTxt}`, xIn: xOnTop };
  }
  // the constant of a line: one fraction when every bottom is a number (so π/6 and π/3 points read
  // alike); with a symbolic bottom (ln 2 + 1), one fraction or the terms grouped by bottom, whichever is shorter
  function constOut(c, x) {
    const plain = { tex: C.tex(c, x), txt: C.txt(c, x) };
    if (isNum(c) || !/\\frac/.test(plain.tex)) return null;
    const all = tog(c);
    if (!all) return null;
    // the simplifier's form competes too (it may factor: √2π(π + 12)/(8(π + 4)), or use cos² + sin² = 1)
    const q = SP.simplify(c, x, [x]);
    const simp = q.changed && !q.error ? { tex: q.tex, txt: q.txt } : null;
    const cost = (t) => t.replace(/\\left|\\right|\s/g, '').length + 25 * nestedFracs(t.replace(/\^\{[^{}]*\\frac\{[^{}]*\}\{[^{}]*\}[^{}]*\}/g, '^{}')) + (DV.topSum(t) && /\\frac/.test(t) ? 12 : 0) + 10 * (t.match(/\\right\)\^\{/g) || []).length;
    const pick = (...cs) => cs.filter(Boolean).reduce((p, r) => (cost(r.tex) < cost(p.tex) ? r : p));
    const one = togOut(all, x);
    if (!all.fs.size || c.t !== 'add') return pick(one, simp);
    // grouped: terms that share a bottom made into one fraction, the rest left as they are
    const groups = new Map();
    for (const t of c.a) {
      const q = tog(t);
      if (!q) return one;
      const key = [...q.fs.keys()].sort().join('|');
      groups.set(key, [...(groups.get(key) || []), t]);
    }
    const parts = [...groups.entries()].sort((p, q) => (p[0] === '' ? -1 : q[0] === '' ? 1 : 0)).map(([key, ts]) => {
      const s = add(...ts);
      if (key === '' && !/\\frac/.test(C.tex(s, x))) return { tex: sumOut(s, x), txt: sumOut(s, x, true) };
      const q = tog(s);
      return q ? togOut(q, x) : { tex: C.tex(s, x), txt: C.txt(s, x) };
    });
    const join = (k) => parts.map((p, i) => (i === 0 ? p[k] : /^-/.test(p[k]) ? ' - ' + p[k].slice(1) : ' + ' + p[k])).join('');
    const grouped = { tex: join('tex'), txt: join('txt') };
    // a power of a bracketed constant ((ln 2)², made by clearing the bottom) costs extra; ties go to one fraction
    return pick(one, grouped, simp);
  }
  // the slope −1/m of a normal: the simplifier's form of −1/m when it is tidier (cos² rather than
  // 1/sec²), then written as one fraction with the content out and surds rationalised
  function normalSlope(m, x) {
    const nm = mul(NEG1, pow(m, NEG1));
    let ns = nm;
    if (!isNum(nm)) {
      const q = SP.simplify(nm, x, [x]);
      if (q.changed && isConstE(q.e) && Math.abs(evalN(q.e, {}) - evalN(nm, {})) <= 1e-9 * (1 + Math.abs(evalN(nm, {})))) ns = q.e;
    }
    if (isRat(ns)) return { e: ns, out: null };
    // rationalised (−2/(1 − √3) = 1 + √3) only when that leaves no bottom and no longer a top
    const t0 = tog(ns); surdOK = true; const t1 = tog(ns); surdOK = false;
    const t = t1 && (!t0 || (!t1.fs.size && C.size(t1.n) <= C.size(t0.n) + 4)) ? t1 : t0;
    if (!t) return { e: ns, out: null };
    // the value as a CAS expression again, so the constant c = y₀ − n·a is built from this same form
    const e = mul(t.n, pow(mul(N(t.k), ...[...t.fs.values()].map((f) => pow(f.b, N(f.p)))), NEG1));
    return { e: Math.abs(evalN(e, {}) - evalN(nm, {})) <= 1e-9 * (1 + Math.abs(evalN(nm, {}))) ? e : ns, out: togOut(t, x, true), t };
  }
  // y = mx + c for a normal (slope from normalSlope) or a tangent (slope null: the CAS's own form)
  function lineNice(m, c, x, slope) {
    const sc = C.isZero(c) ? null : constOut(c, x);
    const sm = slope && slope.out ? slope.out : null;
    return { ...lineOut(m, c, x, sm, sc), slopeTex: slope && slope.t ? togOut(slope.t, x, false).tex : C.tex(m, x) };
  }
  // y − y₀ = m(x − a), with "− (−2)" written "+ 2", no "− 0", and nothing for a gradient of 0
  // the values are display objects {tex, zero, approx}; see disp()
  function pointSlope(x, a, y0, m) {
    if (m.zero) return null;
    const shift = (v, s) => (s.zero ? v : /^-/.test(s.tex) && !DV.topSum(s.tex) ? `${v} + ${s.tex.slice(1)}` : `${v} - ${wrapT(s.tex)}`);
    const lhs = shift('y', y0), inner = shift(dvar(x), a);
    const bracket = a.zero ? inner : `\\left(${inner}\\right)`;
    const mt = m.tex === '1' ? '' : m.tex === '-1' ? '-' : DV.topSum(m.tex) ? `\\left(${m.tex}\\right)` : m.tex;
    return `${lhs} ${y0.approx || m.approx || a.approx ? '\\approx' : '='} ${mt}${bracket}`;
  }
  // a CAS constant, or a big rational, as a display object for pointSlope and lineOut
  function disp(e, x, opts = {}, big = null) {
    const s = big ? showVal(null, x, { ...opts, big }) : opts.dec || hasFloat(e) ? showVal(e, x, opts) : { tex: C.tex(e, x), txt: C.txt(e, x), approx: false };
    return { ...s, zero: big ? big.n === 0n : C.isZero(e) };
  }
  // tangent and normal through (a, y0) with slope m (null: vertical). opts.dec: a decimal point was typed;
  // opts.big: {a, y, m} as exact big rationals, when the CAS lost exactness (values past 2⁵²) or to
  // keep a decimal point's results free of float noise
  function tangentLines(x, a, y0, m, opts = {}) {
    const X = S(x);
    const out = {};
    const { dec } = opts;
    if (m === null) {
      const at = disp(a, x, opts), yv = disp(y0, x, opts);
      out.tangent = { vertical: true, tex: `${dvar(x)} ${at.approx ? '\\approx' : '='} ${at.tex}`, txt: `${vtxt(x)} ${at.approx ? '≈' : '='} ${at.txt}` };
      out.normal = { tex: `y ${yv.approx ? '\\approx' : '='} ${yv.tex}`, txt: `y ${yv.approx ? '≈' : '='} ${yv.txt}`, e: y0 };
      return out;
    }
    // exact numbers (rationals, or past 2⁵²) with a decimal point typed, or too big for the CAS's own
    // rationals: the lines come from exact big-rational arithmetic, as in point mode
    if (!opts.big && isNum(a) && isNum(y0) && isNum(m)) {
      const A = C.exactOf(a), Y = C.exactOf(y0), M = C.exactOf(m);
      if (A && Y && M && (dec || !isRat(a) || !isRat(y0) || !isRat(m))) opts = { ...opts, big: { a: A, y: Y, m: M } };
    }
    const B = opts.big;
    if (B && B.a && B.y && B.m) {
      // exact arithmetic on big rationals; each coefficient is shown exactly or marked approximate
      const neg = (q) => C.brat(-q.n, q.d), inv = (q) => C.brat(q.d, q.n);
      const cT = C.bAdd(B.y, neg(C.bMul(B.m, B.a)));
      const asCAS = (q) => C.bigToCAS(q) || C.F(C.bigToNum(q));
      // what lineOut is given: the CAS number, or (too big for it) a stand-in with the right sign that is not ±1 or 0
      const stand = (q) => C.bigToCAS(q) || C.F(q.n < 0n ? -2.5 : q.n === 0n ? 0 : 2.5);
      const ov = (q) => { const c = C.bigToCAS(q); return !c || (dec && c.d !== 1) ? disp(null, x, opts, q) : null; };
      const mC = asCAS(B.m);
      out.tangent = { e: C.expand(add(asCAS(B.y), mul(mC, sub(X, asCAS(B.a))))), ...lineOut(stand(B.m), stand(cT), x, ov(B.m), ov(cT)), ps: pointSlope(x, disp(null, x, opts, B.a), disp(null, x, opts, B.y), disp(null, x, opts, B.m)) };
      if (B.m.n === 0n) out.normal = { vertical: true, tex: `${dvar(x)} = ${disp(null, x, opts, B.a).tex}`, txt: `${vtxt(x)} = ${disp(null, x, opts, B.a).txt}` };
      else {
        const n = neg(inv(B.m)), cN = C.bAdd(B.y, neg(C.bMul(n, B.a)));
        const nC = asCAS(n);
        out.normal = { e: C.expand(add(asCAS(B.y), mul(nC, sub(X, asCAS(B.a))))), slope: nC, ...lineOut(stand(n), stand(cN), x, ov(n), ov(cN)), slopeTex: disp(nC, x, opts, n).tex };
      }
      return out;
    }
    // a value holding a number of hundreds of digits ((1001/1000)¹⁰⁰⁰) is shown in decimals, and
    // the slow tidying of exact forms is skipped: such numbers become their doubles when those are finite
    const huge = [a, y0, m].some((e) => bigBits(e) > 256);
    if (huge) {
      const fl = (e) => (e.t === 'num' ? (e.b && Number.isFinite(e.f) && e.f !== 0 ? C.F(e.f) : e) : e.t === 'sym' ? e : C.rebuild(e, fl));
      a = fl(a); y0 = fl(y0); m = fl(m);
    }
    const tE = C.expand(add(y0, mul(m, sub(X, a))));
    const cT = C.expand(sub(y0, mul(m, a)));
    // decimals (a decimal point was typed, or a float crept in): every coefficient to 10 figures
    const decimal = (e) => (dec || huge || hasFloat(e)) && isConstE(e) ? disp(e, x, { dec: true }) : null;
    // an exact slope or constant too long to read ((1 + 1/x)^x at 10): its decimal, and the line is "≈"
    const longDec = (e, t) => (isConstE(e) && !isNum(e) && t.replace(/\\left|\\right|\s/g, '').length > 2 * TOO_LONG ? disp(e, x, { dec: true }) : null);
    const cOut = C.isZero(cT) || huge ? null : constOut(cT, x);
    const smT = decimal(m) || longDec(m, C.tex(m, x)), scT = decimal(cT) || longDec(cT, (cOut || { tex: C.tex(cT, x) }).tex);
    const bp = opts.bigParts || {};
    out.tangent = { e: tE, ...lineOut(m, cT, x, smT, scT || cOut), ps: pointSlope(x, disp(a, x, opts, bp.a), disp(y0, x, opts, bp.y), smT && !decimal(m) ? { ...smT, zero: false } : disp(m, x, opts, bp.m)) };
    if (isNum(m) && val(m) === 0) out.normal = { vertical: true, tex: `${dvar(x)} = ${disp(a, x, opts).tex}`, txt: `${vtxt(x)} = ${disp(a, x, opts).txt}` };
    else {
      // the slope −1/m in its tidy form, and the constant built from that same form
      const ns = huge ? { e: mul(NEG1, pow(m, NEG1)), out: null } : normalSlope(m, x), nm = ns.e;
      const nE = C.expand(add(y0, mul(nm, sub(X, a))));
      const cN = C.expand(sub(y0, mul(nm, a)));
      const smN = decimal(nm), scN = decimal(cN);
      const nice = smN || scN ? null : lineNice(nm, cN, x, ns);
      // an unreadably long exact normal: decimals, like the tangent
      const longN = nice && nice.tex.replace(/\\left|\\right|\s/g, '').length > 3 * TOO_LONG;
      const dN = longN ? disp(nm, x, { dec: true }) : smN, dC = longN ? disp(cN, x, { dec: true }) : scN;
      out.normal = dN || dC ? { e: nE, slope: nm, ...lineOut(nm, cN, x, dN, dC), slopeTex: (dN || disp(nm, x)).tex } : { e: nE, slope: nm, ...nice };
    }
    return out;
  }
  const ap = (t) => (/\\frac|\\sqrt/.test(t) ? `\\left(${t}\\right)` : `(${t})`);
  const wrapT = (t) => (DV.topSum(t) || /^-/.test(t) ? `\\left(${t}\\right)` : t);

  // a decimal point typed in a value: results are shown as decimals
  const typedDec = (...srcs) => srcs.some((q) => /\d\.\d|^\s*\.\d/.test(String(q || '')));
  function solvePoint(input) {
    const out = solveDerivative({ ...input, order: 1 });
    if (out.empty) return out;
    out.mode = 'point';
    const a = parseValue(input.at, 'at', 'The point');
    if (!a) { out.needPoint = true; return out; }
    out.a = a;
    const x = out.x;
    const params = { ...Object.fromEntries(out.params.map((p, i) => [p, 1.3 + 0.37 * i])) };
    const dec = typedDec(input.at);
    const xv = dvar(x);
    const env = { ...params, [x]: a.v };
    const steps = out.steps;
    // f(a) is undefined when the formula as typed divides by 0 there — even when the value only
    // exists as a limit (e^(−1/x²) at 0), or the division cancels (x²/x at 0: a hole in the graph)
    const div0 = divZeroAt(out.tree, x, a.e, env);
    const fa0 = subsVar(out.f, x, a.e);
    const fav = evalN(fa0, params);
    // exact big rationals where the CAS's numbers overflowed into floats (x⁴ at 12345), and for a
    // decimal point, so the line equations come from exact values (no float noise)
    const aB = isRat(a.e) ? C.ratToBig(a.e) : null;
    const bigOf = (E, F) => (isRat(E) ? C.ratToBig(E) : aB && isNum(E) ? C.bigEval(F, { [x]: aB }) : null);
    const yB = bigOf(fa0, out.f);
    // a value too big for a double (e^710) is large, not undefined
    const hugeF = !Number.isFinite(fav) && (hasValue(fa0, fav, params) || yB);
    if (div0 || (!Number.isFinite(fav) && !hugeF)) {
      out.undefinedAt = true;
      const hole = div0 && Number.isFinite(fav) && !casDivZero(out.f, env);
      // sin x/x at 0: no cancelling form, but the two-sided limit exists, so it is a hole too
      const lim = div0 && !hole ? twoSidedLimit(fnOf(out.f, x, { ...params }), a.v) : null;
      if (lim) out.holeLimit = lim;
      steps.push({ rule: 'Evaluate at the point', items: [{ p: div0
        ? `$f${ap(a.tex)}$ is not defined: the formula divides by $0$ at $${xv} = ${a.tex}$${hole ? `. It simplifies to $${C.tex(out.f, x)}$, which is defined there, so the graph has a hole at $${xv} = ${a.tex}$ (a removable discontinuity)` : lim ? `. The graph has a hole there (a removable discontinuity): the limit of $f(${xv})$ as $${xv} \\to ${a.tex}$ is $${lim.tex}$` : ''}. So there is no tangent line there.`
        : `$f${ap(a.tex)}$ is not defined, so there is no tangent line at $${xv} = ${a.tex}$.` }] });
      out.undefinedWhy = div0 ? (hole || lim ? 'hole' : 'div0') : 'nan';
      return out;
    }
    let ma = subsVar(out.d1, x, a.e);
    const mav = evalN(ma, params);
    const mB0 = bigOf(ma, out.d1);
    const hugeM = !Number.isFinite(mav) && (hasValue(ma, mav, params) || mB0);
    const mBad = !Number.isFinite(mav) && !hugeM;
    // look for a corner or cusp only where there can be one: where the formula for f′ fails, or
    // where the inside of a |…| or of a root is zero. Elsewhere f′(a) stands (it is checked numerically)
    const atKink = kinkInners(out.f, x).some((g) => { const v = evalN(g, env); return Number.isFinite(v) && Math.abs(v) < 1e-12; });
    const kink = mBad || atKink ? classifyAt(fnOf(out.f, x, { ...params }), a.v) : null;
    const lim = !kink && mBad ? derivLimit(out.d1, x, params, a.v) : null;
    const showOpts = { dec, params };
    // with a decimal point the value's CAS form is the decimal (a point typed as 1.5 gives 2.25, not 9/4)
    out.fa = { ...exactTex(fa0, x, { ...showOpts, big: !isRat(fa0) && yB ? yB : null }), e: tame(fa0, dec) };
    if (kink || (mBad && !lim)) {
      out.notDiff = kink || { kind: 'undefined' };
      const why = describeKink(out.notDiff, x);
      steps.push({ rule: 'Evaluate at the point', items: [{ m: `f${ap(a.tex)} ${out.fa.eq} ${out.fa.tex}` }, { p: `$f$ has no derivative at $${xv} = ${a.tex}$: ${why}` }] });
      if (out.notDiff.kind === 'vertical') { const tl = tangentLines(x, a.e, fa0, null, showOpts); out.tangent = tl.tangent; out.normal = tl.normal; }
      return out;
    }
    if (lim) ma = lim;
    // f defined on one side only (x√x at 0): the derivative there is one-sided
    const fOf = fnOf(out.f, x, { ...params }), hs = [1e-8, 1e-5, 1e-3].map((k) => k * Math.max(1, Math.abs(a.v)));
    const leftNo = hs.every((h) => !Number.isFinite(fOf(a.v - h))), rightNo = hs.every((h) => !Number.isFinite(fOf(a.v + h)));
    if (leftNo !== rightNo) out.oneSided = leftNo ? 'right' : 'left';
    const mB = lim ? (isRat(lim) ? C.ratToBig(lim) : null) : mB0;
    out.ma = { ...exactTex(ma, x, { ...showOpts, big: !isRat(ma) && mB ? mB : null }), e: tame(ma, dec) };
    const useBig = aB && yB && mB && (dec || !isRat(fa0) || !isRat(ma));
    const tl = tangentLines(x, a.e, fa0, ma, { ...showOpts, big: useBig ? { a: aB, y: yB, m: mB } : null, bigParts: { a: null, y: !isRat(fa0) ? yB : null, m: !isRat(ma) ? mB : null } });
    out.tangent = tl.tangent; out.normal = tl.normal;
    const val2 = (q) => `${q.eq} ${q.tex}${q.approx ? ' \\approx ' + q.approx : ''}`;
    steps.push({ rule: 'Evaluate at the point', items: lim ? [
      { p: `Substitute $${xv} = ${a.tex}$ into $f$.` },
      { m: `f${ap(a.tex)} ${val2(out.fa)}` },
      { p: `The formula for $f'(${xv})$ gives $\\frac{0}{0}$ at $${xv} = ${a.tex}$, but the slopes from the left and from the right agree, so $f$ is differentiable there and $f'${ap(a.tex)}$ is the limit of the formula.` },
      { m: `f'${ap(a.tex)} = \\lim_{${xv} \\to ${a.tex}} f'(${xv}) ${val2(out.ma)}` }] : [
      { p: `Substitute $${xv} = ${a.tex}$ into $f$ and into $f'$.` },
      { m: `f${ap(a.tex)} ${val2(out.fa)}` },
      { m: `f'${ap(a.tex)} ${val2(out.ma)}` },
      ...(out.oneSided ? [{ p: oneSidedText(out.oneSided, xv, a.tex) }] : [])] });
    if (out.oneSided) out.notes.push({ kind: 'info', text: oneSidedText(out.oneSided, xv, a.tex) });
    steps.push({ rule: 'Tangent line', items: [
      { p: `The tangent passes through $${out.fa.eq === '=' ? '' : '\\approx '}\\left(${a.tex},\\ ${out.fa.tex}\\right)$ with gradient $f'${ap(a.tex)}$, so $y - f(a) = f'(a)(${xv} - a)$.` },
      ...(tl.tangent.ps ? [{ m: tl.tangent.ps }] : []),
      { m: tl.tangent.tex }] });
    steps.push({ rule: 'Normal line', items: tl.normal.vertical
      ? [{ p: `The tangent is horizontal, so the normal is the vertical line through the point.` }, { m: tl.normal.tex }]
      : [{ p: `The normal is perpendicular to the tangent, so its gradient is $-\\frac{1}{f'(a)} = ${tl.normal.slopeTex || C.tex(tl.normal.slope, x)}$.` }, { m: tl.normal.tex }] });
    return out;
  }
  const oneSidedText = (side, xv, at) => `$f$ is not defined to the ${side === 'right' ? 'left' : 'right'} of $${xv} = ${at}$, so this is a one-sided derivative, from the ${side}.`;
  function describeKink(k, x) {
    const xv = dvar(x);
    // a slope estimated from a larger step is matched more loosely; one that matches nothing is marked ≈
    const fmt = (v) => { if (Math.abs(v) > 1e3) return v > 0 ? '\\infty' : '-\\infty'; const id = identify(v, k.rough ? 1e-6 : 1e-10); return id ? C.tex(id, x) : '\\approx ' + approxTex(v, 4); };
    switch (k.kind) {
      case 'corner': return `the graph has a corner there (slope $${fmt(k.left)}$ from the left, $${fmt(k.right)}$ from the right).`;
      case 'cusp': return 'the graph has a cusp there (the slopes either side go off to infinity in opposite directions).';
      case 'vertical': return `the tangent there is vertical, so the gradient is infinite.`;
      case 'endpoint': return `it is the end of the domain and the graph meets it with a vertical tangent.`;
      default: return `$f'(${xv})$ is not defined there.`;
    }
  }

  function splitEq(src) {
    const s = String(src || '').replace(/==/g, '=');
    const parts = s.split('=');
    if (parts.length > 2) throw new InputError('Use a single “=” in the equation.');
    return parts.length === 2 ? { L: parts[0].trim(), R: parts[1].trim(), had: true } : { L: s.trim(), R: '0', had: false };
  }
  function solveImplicit(input) {
    const raw = String(input.expr || '').trim();
    if (!raw) return { empty: true };
    const { L, R, had } = splitEq(raw);
    if (!L) throw new InputError('The left side of the equation is empty.', true, 'expr');
    if (!R) throw new InputError('The right side of the equation is missing after “=”.', true, 'expr');
    const tL = parseExpr(L, 'expr', had ? 'Left side' : ''), tR = parseExpr(R, 'expr', 'Right side');
    const vs = new Set([...PR.vars(tL), ...PR.vars(tR)]);
    if (!vs.has('y')) throw new InputError('An implicit equation needs y in it, e.g. x² + y² = 25.', false, 'expr');
    const x = 'x', used = [...vs];
    const eL = PR.toExpr(tL), eR = PR.toExpr(tR);
    const Fe = sub(eL, eR);
    const params = paramsFor(Fe, ['x', 'y']);
    const rL = DV.derive(tL, x, { implicit: 'y', used }), rR = DV.derive(tR, x, { implicit: 'y', used });
    const Gx = sub(rL.d, rR.d);
    const A = subsVar(Gx, 'dydx', ZERO), B = C.diff(Gx, 'dydx');
    if (has(B, 'dydx')) throw new InputError('This equation isn\'t linear in dy/dx after differentiating, which shouldn\'t happen — try rewriting it.');
    const out = { mode: 'implicit', x, F: Fe, L: eL, R: eR, lTex: PR.astTex(tL), rTex: PR.astTex(tR), params: Object.keys(params), notes: [] };
    if (!had) out.notes.push({ kind: 'info', text: `There is no “=”, so this is read as $${out.lTex} = 0$.` });
    if (usesLog10(tL) || usesLog10(tR)) out.notes.push(LOG_NOTE);
    if (isNum(B) && val(B) === 0) throw new InputError('After differentiating, dy/dx cancels out, so the slope is not determined by this equation.');
    const rawD = mul(NEG1, A, pow(B, NEG1));
    const simp = SP.simplify(rawD, x, ['x', 'y']);
    out.final = simp; out.raw = rawD; out.B = B; out.A = A;
    const dL = C.tex(rL.d, x), dR = C.tex(rR.d, x);
    const side = (lab, r, t) => (r.trivial ? [{ p: `${lab}: $${DV.D ? '' : ''}\\frac{d}{dx}${DV.paren(t)} = ${C.tex(r.d, x)}$ (${r.why}).` }] : [{ p: `${lab}:` }, { s: r.step }]);
    const steps = [];
    steps.push({ rule: 'Implicit differentiation', items: [
      { p: 'Differentiate both sides with respect to $x$. $y$ is a function of $x$, so every time $y$ is differentiated the chain rule adds a factor $\\frac{dy}{dx}$.' },
      { m: `\\frac{d}{dx}\\left(${out.lTex}\\right) = \\frac{d}{dx}\\left(${out.rTex}\\right)` },
      ...side('Left side', rL, out.lTex), ...side('Right side', rR, out.rTex),
      { m: `${dL} = ${dR}` }] });
    const negA = C.neg(A);
    steps.push({ rule: 'Collect the dy/dx terms', items: [
      { p: 'Move every term containing $\\frac{dy}{dx}$ to the left, everything else to the right, and factor out $\\frac{dy}{dx}$.' },
      { m: `${DV.wrapF(C.tex(B, x)) === '1' ? '' : wrapT(C.tex(B, x))}\\frac{dy}{dx} = ${C.tex(negA, x)}` }] });
    // −2x/(2y) is written −(2x)/(2y): a minus goes in front of the fraction, not on top of it
    const topN = C.isNeg(negA) && negA.t !== 'add', botN = C.isNeg(B) && B.t !== 'add';
    const lit = `${topN !== botN ? '-' : ''}\\frac{${C.tex(topN ? C.neg(negA) : negA, x)}}{${C.tex(botN ? C.neg(B) : B, x)}}`;
    steps.push({ rule: 'Solve for dy/dx', items: [{ p: `Divide both sides by $${C.tex(B, x)}$.` }, { m: `\\frac{dy}{dx} = ${lit}` }] });
    let st = simplifyStep('\\frac{dy}{dx}', rawD, simp, x);
    const flat = (t) => t.replace(/\\left|\\right|\s/g, '');
    if (st && flat(lit) === flat(simp.tex)) st = null;
    else if (st && st.items[0].m) st.items[0] = { m: `\\frac{dy}{dx} = ${lit}` };
    // the CAS cancels numbers on its own (−2x/(2y) → −x/y), so say so when the fraction changed
    if (!st && DV.topSum(lit) === DV.topSum(simp.tex) && lit.replace(/\s/g, '') !== simp.tex.replace(/\s/g, '')) {
      const cont = (e) => { const ts = e.t === 'add' ? e.a : [e]; let g = 0; for (const t of ts) { const c = C.splitCoef(t)[0]; if (!isRat(c) || c.d !== 1) return 1; g = C.gcd(g, c.n); } return g || 1; };
      const g = C.gcd(cont(negA), cont(B));
      st = { rule: 'Simplify', items: [{ m: `\\frac{dy}{dx} = ${lit}` }, { p: g > 1 ? `Cancel the common factor $${g}$.` : 'Cancel the common factors.' }, { m: `= ${simp.tex}` }] };
    }
    if (!st && lit.replace(/\s/g, '') !== simp.tex.replace(/\s/g, '')) st = { rule: 'Simplify', items: [{ m: `\\frac{dy}{dx} = ${lit}` }, { p: 'Cancel the common factors.' }, { m: `= ${simp.tex}` }] };
    if (st) steps.push(st);
    out.steps = steps;
    // check: −F_x / F_y numerically at sample (x, y)
    let good = 0, bad = 0;
    const env = { ...params };
    // F's constant terms don't change its derivatives but swamp a difference quotient (x² + y² − 10⁸)
    const Fd = Fe.t === 'add' ? add(...Fe.a.filter((q) => has(q, 'x') || has(q, 'y'))) : Fe;
    for (let i = 0; i < PTS.length; i++) {
      const px = PTS[i], py = PTS[(i + 5) % PTS.length] * 1.1 + 0.2;
      const Fx = nd((t) => evalN(Fd, { ...env, x: t, y: py }), px), Fy = nd((t) => evalN(Fd, { ...env, x: px, y: t }), py);
      const want = -Fx / Fy, got = evalN(simp.e, { ...env, x: px, y: py });
      if (!Number.isFinite(want) || !Number.isFinite(got) || Math.abs(got) > 1e6 || Math.abs(Fy) < 1e-6) continue;
      if (Math.abs(want - got) <= 2e-6 * (1 + Math.abs(got))) good++; else bad++;
    }
    out.check = { ok: good >= 3 && bad === 0, good, bad, how: 'implicit' };
    // at a point
    const px = parseValue(input.px, 'px', 'x'), py = parseValue(input.py, 'py', 'y');
    if (px && py) {
      out.pt = { x: px, y: py };
      const lv = evalN(eL, { ...env, x: px.v, y: py.v }), rv = evalN(eR, { ...env, x: px.v, y: py.v });
      out.onCurve = Math.abs(lv - rv) <= 1e-9 * (1 + Math.abs(lv) + Math.abs(rv));
      if (!out.onCurve) out.notes.push({ kind: 'warn', text: `The point $(${px.tex}, ${py.tex})$ is not on the curve: there the left side is $${approxTex(lv, 6)}$ and the right side is $${approxTex(rv, 6)}$.` });
      const sub2 = (e) => subsVar(subsVar(e, 'x', px.e), 'y', py.e);
      const dec = typedDec(input.px, input.py);
      const Bv = evalN(sub2(B), env);
      if (Math.abs(Bv) < 1e-12) {
        out.vertical = true;
        const tl = tangentLines('x', px.e, py.e, null, { dec });
        out.tangent = tl.tangent; out.normal = tl.normal;
        steps.push({ rule: 'Evaluate at the point', items: [{ p: `At $(${px.tex}, ${py.tex})$ the bottom of the fraction is $0$, so the tangent is vertical: $${tl.tangent.tex}$.` }] });
      } else {
        const m = sub2(simp.e);
        out.m = { e: m, ...exactTex(m, 'x', { dec }) };
        const tl = tangentLines('x', px.e, py.e, m, { dec });
        out.tangent = tl.tangent; out.normal = tl.normal;
        steps.push({ rule: 'Evaluate at the point', items: [
          { p: `Substitute $x = ${px.tex}$ and $y = ${py.tex}$.` },
          { m: `\\left.\\frac{dy}{dx}\\right|_{(${px.tex},\\,${py.tex})} ${out.m.eq} ${out.m.tex}${out.m.approx ? ' \\approx ' + out.m.approx : ''}` },
          { p: 'Tangent line through the point:' }, { m: tl.tangent.tex }] });
        steps.push({ rule: 'Normal line', items: tl.normal.vertical
          ? [{ p: 'The tangent is horizontal, so the normal is the vertical line through the point.' }, { m: tl.normal.tex }]
          : [{ p: `The normal is perpendicular to the tangent, so its gradient is $-1 \\div \\frac{dy}{dx} = ${tl.normal.slopeTex || C.tex(tl.normal.slope, 'x')}$.` }, { m: tl.normal.tex }] });
      }
    }
    return out;
  }

  function solveParam(input) {
    const xs = cleanFn(input.xs).s, ys = cleanFn(input.ys).s;
    if (!xs && !ys) return { empty: true };
    const tX = parseExpr(xs, 'xs', 'x(t)'), tY = parseExpr(ys, 'ys', 'y(t)');
    const vs = new Set([...PR.vars(tX), ...PR.vars(tY)]);
    let t = boxVar(input.variable);
    if (!t) for (const c of ['t', 'theta', 's', 'u', 'p', 'x']) if (vs.has(c)) { t = c; break; }
    t = t || [...vs].sort()[0] || 't';
    const used = [...vs, 'x', 'y'];
    const X = PR.toExpr(tX), Y = PR.toExpr(tY);
    const params = paramsFor(add(X, Y), [t]);
    const tv = dvar(t);
    const rX = DV.derive(tX, t, { used }), rY = DV.derive(tY, t, { used });
    const sX = SP.simplify(rX.d, t, [t]), sY = SP.simplify(rY.d, t, [t]);
    const out = { mode: 'param', t, X, Y, xTex: PR.astTex(tX), yTex: PR.astTex(tY), params: Object.keys(params), notes: [] };
    if (C.isZero(sX.e)) throw new InputError(`x doesn't change with ${vtxt(t)}, so dy/dx is undefined (the curve is a vertical line).`, false, 'xs');
    const raw = mul(sY.e, pow(sX.e, NEG1));
    const simp = SP.simplify(raw, t, [t]);
    // second derivative: d/dt(dy/dx) ÷ dx/dt
    const astD = (simp.fr && SP.frAst(simp.fr, t)) || SP.toAst(simp.e, t);
    const r2 = DV.derive(astD, t, { used });
    const s2a = SP.simplify(r2.d, t, [t]);
    const raw2 = mul(s2a.e, pow(sX.e, NEG1));
    const simp2 = SP.simplify(raw2, t, [t]);
    Object.assign(out, { dxdt: sX, dydt: sY, final: simp, second: simp2 });
    const stepFor = (lab, r, s, src) => {
      const items = [{ p: `Differentiate $${lab} = ${src}$ with respect to $${tv}$.` }];
      if (r.trivial) items.push({ p: `Use the ${r.why.replace(/^the /, '')}.` }); else items.push({ s: r.step });
      if (s.changed) items.push({ p: simplifySentence(s.notes) });
      items.push({ m: `\\frac{d${lab}}{d${tv}} = ${s.tex}` });
      return { rule: `Differentiate ${lab}`, items };
    };
    const steps = [stepFor('x', rX, sX, out.xTex), stepFor('y', rY, sY, out.yTex)];
    steps.push({ rule: 'Parametric differentiation', items: [
      { p: `By the chain rule, $\\frac{dy}{dx} = \\frac{dy}{d${tv}} \\div \\frac{dx}{d${tv}}$.` },
      { m: `\\frac{dy}{dx} = \\frac{${sY.tex}}{${sX.tex}}` }] });
    const st = simplifyStep('\\frac{dy}{dx}', raw, simp, t);
    if (st) steps.push(st);
    steps.push({ rule: 'Second derivative', items: [
      { p: `$\\frac{d^2y}{dx^2}$ is the derivative of $\\frac{dy}{dx}$ with respect to $x$. Differentiate it with respect to $${tv}$, then divide by $\\frac{dx}{d${tv}}$.` },
      { m: `\\frac{d^2y}{dx^2} = \\frac{d}{d${tv}}\\left(\\frac{dy}{dx}\\right) \\div \\frac{dx}{d${tv}}` },
      ...(r2.trivial ? [{ m: `\\frac{d}{d${tv}}\\left(${simp.tex}\\right) = ${s2a.tex}` }] : [{ s: r2.step }, { m: `\\frac{d}{d${tv}}\\left(\\frac{dy}{dx}\\right) = ${s2a.tex}` }]),
      { m: `\\frac{d^2y}{dx^2} = \\frac{${s2a.tex}}{${sX.tex}}` + (simp2.tex !== `\\frac{${s2a.tex}}{${sX.tex}}` ? ` = ${simp2.tex}` : '') }] });
    out.steps = steps;
    // checks
    let good = 0, bad = 0;
    const fx = fnOf(X, t, { ...params }), fy = fnOf(Y, t, { ...params }), fd = fnOf(simp.e, t, { ...params }), fd2 = fnOf(simp2.e, t, { ...params });
    for (const p of PTS) {
      const h = 1e-4 * Math.max(1, Math.abs(p));
      const dx = nd(fx, p), dy = nd(fy, p);
      if (!Number.isFinite(dx) || !Number.isFinite(dy) || Math.abs(dx) < 1e-6) continue;
      const want = dy / dx, got = fd(p);
      if (!Number.isFinite(got) || Math.abs(got) > 1e6) continue;
      const ok1 = Math.abs(want - got) <= 2e-6 * (1 + Math.abs(got));
      const w2 = nd(fd, p) / dx, g2 = fd2(p);
      const ok2 = !Number.isFinite(g2) || Math.abs(g2) > 1e6 || Math.abs(w2 - g2) <= 2e-5 * (1 + Math.abs(g2));
      void h;
      if (ok1 && ok2) good++; else bad++;
    }
    out.check = { ok: good >= 3 && bad === 0, good, bad, how: 'param' };
    const t0 = parseValue(input.at, 'at', `The value of ${vtxt(t)}`);
    if (t0) {
      out.t0 = t0;
      const xe = subsVar(X, t, t0.e), ye = subsVar(Y, t, t0.e);
      // x(t₀) or y(t₀) undefined (1/t, sin t/t at 0; ln t at −1): there is no point, so no tangent
      const envT = { ...params, [t]: t0.v };
      const noVal = (tr, e) => divZeroAt(tr, t, t0.e, envT) || !hasValue(e, evalN(e, params), params);
      const bad = noVal(tX, xe) ? 'x' : noVal(tY, ye) ? 'y' : null;
      if (bad) {
        out.undefinedAt = bad;
        steps.push({ rule: 'Evaluate at the point', items: [{ p: `$${bad}${ap(t0.tex)}$ is not defined, so there is no point on the curve there.` }] });
        return out;
      }
      const dec = typedDec(input.at);
      out.pt = { x: { e: xe, ...exactTex(xe, t, { dec }) }, y: { e: ye, ...exactTex(ye, t, { dec }) } };
      const dxv = evalN(subsVar(sX.e, t, t0.e), params), dyv = evalN(subsVar(sY.e, t, t0.e), params);
      // dx/dt = dy/dt = 0 (x = t², y = t³ at t = 0): the slope is the limit of dy/dx, which the
      // simplified dy/dx gives directly when the common factor has cancelled
      const mv = evalN(subsVar(simp.e, t, t0.e), params);
      const bothZero = Math.abs(dxv) < 1e-12 && Math.abs(dyv) < 1e-12 && Number.isFinite(mv);
      const items = [{ p: `At $${tv} = ${t0.tex}$ the point is $\\left(${out.pt.x.tex},\\ ${out.pt.y.tex}\\right)$.` }];
      if (bothZero) items.push({ p: `There $\\frac{dx}{d${tv}} = \\frac{dy}{d${tv}} = 0$, so the quotient is $\\frac{0}{0}$. The simplified $\\frac{dy}{dx}$ has no such problem, and its value is the limit of the slope there.` });
      if (Math.abs(dxv) < 1e-12 && !bothZero) {
        out.vertical = true;
        const tl = tangentLines('x', xe, ye, null, { dec }); out.tangent = tl.tangent; out.normal = tl.normal;
        items.push({ p: `There $\\frac{dx}{d${tv}} = 0$, so the tangent is vertical: $${tl.tangent.tex}$.` });
      } else {
        const m = subsVar(simp.e, t, t0.e), m2 = subsVar(simp2.e, t, t0.e);
        out.m = { e: m, ...exactTex(m, t, { dec }) }; out.m2 = { e: m2, ...exactTex(m2, t, { dec }) };
        const tl = tangentLines('x', xe, ye, m, { dec }); out.tangent = tl.tangent; out.normal = tl.normal;
        if (Number.isFinite(out.m2.v)) items.push({ m: `\\frac{dy}{dx} ${out.m.eq} ${out.m.tex}${out.m.approx ? ' \\approx ' + out.m.approx : ''}, \\quad \\frac{d^2y}{dx^2} ${out.m2.eq} ${out.m2.tex}${out.m2.approx ? ' \\approx ' + out.m2.approx : ''}` });
        else { out.m2 = null; items.push({ m: `\\frac{dy}{dx} ${out.m.eq} ${out.m.tex}${out.m.approx ? ' \\approx ' + out.m.approx : ''}` }, { p: `$\\frac{d^2y}{dx^2}$ is not defined there.` }); }
        items.push({ p: 'Tangent line:' }); items.push({ m: tl.tangent.tex });
      }
      steps.push({ rule: 'Evaluate at the point', items });
      if (out.normal) steps.push({ rule: 'Normal line', items: out.vertical
        ? [{ p: 'The tangent is vertical, so the normal is the horizontal line through the point.' }, { m: out.normal.tex }]
        : out.normal.vertical ? [{ p: 'The tangent is horizontal, so the normal is the vertical line through the point.' }, { m: out.normal.tex }]
          : [{ p: `The normal is perpendicular to the tangent, so its gradient is $-1 \\div \\frac{dy}{dx} = ${out.normal.slopeTex || C.tex(out.normal.slope, 'x')}$.` }, { m: out.normal.tex }] });
    }
    return out;
  }

  function solvePartial(input) {
    const { s, vars: typed } = cleanFn(input.expr);
    if (!s) return { empty: true };
    const tree = parseExpr(s, 'expr', '');
    const vs = PR.vars(tree);
    let vars = (input.variable || '').split(/[\s,]+/).map((q) => boxVar(q)).filter(Boolean);
    if (!vars.length && typed) vars = typed;
    if (!vars.length) vars = ['x', 'y', 'z'].filter((q) => vs.has(q));
    if (!vars.length) vars = [...vs].sort().slice(0, 2);
    if (!vars.length) vars = ['x', 'y'];
    vars = vars.slice(0, 3);
    const f = PR.toExpr(tree);
    const params = paramsFor(f, vars);
    const used = [...vs];
    const out = { mode: 'partial', vars, f, tree, fTex: PR.astTex(tree), params: Object.keys(params), notes: [], parts: [] };
    if (usesLog10(tree)) out.notes.push(LOG_NOTE);
    const fname = `f(${vars.map(dvar).join(', ')})`;
    const steps = [];
    for (const v of vars) {
      const others = vars.filter((q) => q !== v);
      const r = DV.derive(tree, v, { used, partial: true, others, orderVar: vars[0] });
      const simp = SP.simplify(r.d, vars[0], vars);
      const lab = `\\frac{\\partial f}{\\partial ${dvar(v)}}`;
      const items = [{ p: others.length ? `Treat $${others.map(dvar).join('$ and $')}$ as constant${others.length > 1 ? 's' : ''} and differentiate with respect to $${dvar(v)}$.` : `Differentiate with respect to $${dvar(v)}$.` }];
      if (r.step) items.push({ s: r.step });
      if (simp.changed) { items.push({ p: simplifySentence(simp.notes) }); }
      items.push({ m: `${lab} = ${simp.tex}` });
      steps.push({ rule: `Partial derivative with respect to ${vtxt(v)}`, items });
      out.parts.push({ v, raw: r.d, simp, lab });
    }
    // second-order partials
    const sec = [];
    if (vars.length >= 2 && vars.length <= 3) {
      for (let i = 0; i < vars.length; i++) for (let j = i; j < vars.length; j++) {
        const e = C.diff(out.parts[i].simp.e, vars[j]);
        const simp = SP.simplify(e, vars[0], vars);
        const sub2 = vars[i] === vars[j] ? `${dvar(vars[i])}${dvar(vars[i])}` : `${dvar(vars[i])}${dvar(vars[j])}`;
        sec.push({ i, j, simp, lab: `f_{${sub2}}` });
      }
      // symmetry check
      const a = C.diff(out.parts[0].simp.e, vars[1]), b = C.diff(out.parts[1].simp.e, vars[0]);
      const env = { ...params }; let same = true;
      for (const p of PTS.slice(0, 6)) { vars.forEach((q, k) => { env[q] = p * (k ? 0.7 : 1) + k * 0.3; }); const u = evalN(a, env), w = evalN(b, env); if (Number.isFinite(u) && Number.isFinite(w) && Math.abs(u - w) > 1e-7 * (1 + Math.abs(u))) same = false; }
      out.mixedSame = same;
      steps.push({ rule: 'Second-order partial derivatives', items: [
        { p: 'Differentiate the first partial derivatives again.' },
        ...sec.map((q) => ({ m: `${q.lab} = ${q.simp.tex}` })),
        { p: same ? `The mixed partials agree, $f_{${dvar(vars[0])}${dvar(vars[1])}} = f_{${dvar(vars[1])}${dvar(vars[0])}}$, as expected for a smooth function.` : 'The mixed partials do not agree here, which happens only where the function is not smooth.' }] });
    }
    out.second = sec;
    out.steps = steps;
    out.fname = fname;
    // check each partial numerically
    let good = 0, bad = 0;
    for (const part of out.parts) {
      const env = { ...params };
      for (let i = 0; i < PTS.length; i++) {
        vars.forEach((q, k) => { env[q] = PTS[(i + 4 * k) % PTS.length] * (k ? 0.9 : 1) + k * 0.15; });
        const base = env[part.v];
        const g = (tt) => evalN(out.f, { ...env, [part.v]: tt });
        const want = nd(g, base), got = evalN(part.simp.e, env);
        if (!Number.isFinite(want) || !Number.isFinite(got) || Math.abs(got) > 1e6) continue;
        if (Math.abs(want - got) <= 2e-6 * (1 + Math.abs(got))) good++; else bad++;
      }
    }
    out.check = { ok: good >= 3 && bad === 0, good, bad, how: 'partial' };
    // at a point
    const pv = vars.map((v, k) => parseValue((input.pt || [])[k], 'pt' + k, vtxt(v)));
    if (pv.length && pv.every(Boolean)) {
      out.pt = pv;
      const dec = typedDec(...(input.pt || []));
      const subAll = (e) => vars.reduce((acc, v, k) => subsVar(acc, v, pv[k].e), e);
      // undefined is decided numerically with every variable set at once: substituting x = 0 first
      // would turn x/√(x² + y²) into 0 before y = 0 makes the bottom 0
      const envP = { ...params }; vars.forEach((v, k) => { envP[v] = pv[k].v; });
      const at = `(${pv.map((q) => q.tex).join(',\\,')})`;
      if (!hasValue(f, evalN(f, envP), envP)) {
        out.fUndefined = true;
        steps.push({ rule: 'Evaluate at the point', items: [{ p: `$f$ is not defined at $${at}$, so it has no partial derivatives there.` }] });
        out.steps = steps;
        return out;
      }
      out.ptVals = out.parts.map((p) => {
        if (!hasValue(p.simp.e, evalN(p.simp.e, envP), envP)) return { e: null, undef: true, tex: '\\text{not defined}', v: NaN };
        const e = subAll(p.simp.e); return { e, ...exactTex(e, vars[0], { dec }) };
      });
      const fv = subAll(f);
      out.fAt = { e: fv, ...exactTex(fv, vars[0], { dec }) };
      const undef = out.parts.filter((p, k) => out.ptVals[k].undef);
      if (undef.length) {
        steps.push({ rule: 'Evaluate at the point', items: [
          { p: `Substitute ${vars.map((v, k) => `$${dvar(v)} = ${pv[k].tex}$`).join(', ')}.` },
          ...out.parts.map((p, k) => (out.ptVals[k].undef ? { p: `$${p.lab}$ can't be evaluated at $${at}$: its formula gives $\\frac{0}{0}$ or divides by $0$ there.` } : { m: `${p.lab}\\Big|_{${at}} ${out.ptVals[k].eq} ${out.ptVals[k].tex}` })),
          { p: `So the gradient vector can't be found from these formulas at this point.` }] });
        return out;
      }
      steps.push({ rule: 'Evaluate at the point', items: [
        { p: `Substitute ${vars.map((v, k) => `$${dvar(v)} = ${pv[k].tex}$`).join(', ')}.` },
        ...out.parts.map((p, k) => ({ m: `${p.lab}\\Big|_{${at}} ${out.ptVals[k].eq} ${out.ptVals[k].tex}${out.ptVals[k].approx ? ' \\approx ' + out.ptVals[k].approx : ''}` })),
        { p: `So the gradient vector there is $\\nabla f ${out.ptVals.some((q) => q.eq !== '=') ? '\\approx' : '='} \\left(${out.ptVals.map((q) => q.tex).join(',\\ ')}\\right)$.` }] });
    }
    return out;
  }

  function solve(input) {
    switch (input.mode) {
      case 'point': return solvePoint(input);
      case 'implicit': return solveImplicit(input);
      case 'param': return solveParam(input);
      case 'partial': return solvePartial(input);
      default: return solveDerivative(input);
    }
  }
  function preview(src, varWant) {
    const { s, v } = cleanFn(src);
    if (!s) return { empty: true };
    noEquation(s);
    const tree = PR.parse(s);
    return { tree, x: pickVar(tree, (() => { try { return PR.normVar(varWant) || v; } catch (e) { return v; } })()), tex: PR.astTex(tree) };
  }

  G.SOLVE = { solve, preview, identify, stationary, kinks, classifyPoint, describeKink, checkDeriv, cleanFn, splitEq, parseValue, pickVar, fnOf, InputError, approx, approxTex, primeLabel, ordName };
})(typeof window !== 'undefined' ? window : globalThis);
