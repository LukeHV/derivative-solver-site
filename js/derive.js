/* derive.js — differentiation with recorded, textbook-style working.
 * Works on the parse tree (so a typed fraction is treated with the quotient rule, a typed product
 * with the product rule) and produces CAS expressions for the results.
 * Every rule returns { d, trivial, why, rule, step }:
 *   d       the derivative (CAS expression)
 *   trivial true when a parent can quote it in one line ("u′ = 2x (power rule)")
 *   step    { rule, items: [{p}|{m}|{s: childStep}] } for the working panel */
(function (G) {
  'use strict';
  const C = G.CAS, PR = G.PARSE;
  const { N, S, ZERO, ONE, NEG1, add, mul, pow, fn, sub, has, isNum, isRat, val, isZero, isOne, key } = C;
  const strip = PR.strip;

  const FAMILY = {
    sin: 'Trig derivative', cos: 'Trig derivative', tan: 'Trig derivative', sec: 'Trig derivative', csc: 'Trig derivative', cot: 'Trig derivative',
    asin: 'Inverse trig derivative', acos: 'Inverse trig derivative', atan: 'Inverse trig derivative',
    sinh: 'Hyperbolic derivative', cosh: 'Hyperbolic derivative', tanh: 'Hyperbolic derivative', sech: 'Hyperbolic derivative', csch: 'Hyperbolic derivative', coth: 'Hyperbolic derivative',
    asinh: 'Inverse hyperbolic derivative', acosh: 'Inverse hyperbolic derivative', atanh: 'Inverse hyperbolic derivative',
    ln: 'Log rule', log: 'Log rule', exp: 'Exponential rule', sqrt: 'Power rule', cbrt: 'Power rule', abs: 'Absolute value', erf: 'Standard derivative',
  };
  const FN_NAME = { asin: 'arcsin', acos: 'arccos', atan: 'arctan', asinh: 'arsinh', acosh: 'arcosh', atanh: 'artanh', ln: 'ln', log: 'log₁₀' };
  // function names as upright TeX operators, for the prose ("Standard derivative of arctan")
  const FN_TEXNAME = { asin: '\\arcsin', acos: '\\arccos', atan: '\\arctan', asinh: '\\operatorname{arsinh}', acosh: '\\operatorname{arcosh}', atanh: '\\operatorname{artanh}', sech: '\\operatorname{sech}', csch: '\\operatorname{csch}', erf: '\\operatorname{erf}' };
  const INV = { sin: 'asin', cos: 'acos', tan: 'atan', sinh: 'asinh', cosh: 'acosh', tanh: 'atanh' };

  // ---------- helpers ----------
  const astCache = new WeakMap();
  function cas(n) {
    let e = astCache.get(n);
    if (!e) { e = PR.toExpr(n); astCache.set(n, e); }
    return e;
  }
  const T = (n) => PR.astTex(strip(n));
  const V = (s) => ({ k: 'var', v: s });
  const numA = (v) => ({ k: 'num', v: String(v) });

  // is there a + or − at the top level of a tex string (outside braces and \left…\right)?
  function topSum(t) {
    let d = 0;
    for (let i = 0; i < t.length; i++) {
      const ch = t[i];
      if (t.startsWith('\\left', i)) { d++; i += 4; continue; }
      if (t.startsWith('\\right', i)) { d--; i += 5; continue; }
      if (ch === '{') d++;
      else if (ch === '}') d--;
      else if ((ch === '+' || ch === '-') && d === 0 && i > 0) return true;
    }
    return false;
  }
  const paren = (t) => '\\left(' + t + '\\right)';
  const wrapF = (t, first) => (topSum(t) || (!first && /^-/.test(t)) ? paren(t) : t);
  function juxt(...ts) {
    let s = '';
    ts.forEach((t0, i) => {
      if (t0 === '1' && ts.length > 1) return;
      const t = wrapF(t0, s === '');
      if (!s) s = t;
      else if ((/^[\d.]/.test(t) || /^\\frac/.test(t)) && /[\d}]$/.test(s)) s += ' \\cdot ' + t;
      else s += ' ' + t;
    });
    return s || '1';
  }
  const norm = (t) => t.replace(/\\left|\\right|\s|\\cdot/g, '');
  const powTex = (t, n) => (/^[a-zA-Z0-9]$/.test(t) || /^\\[a-z]+$/.test(t) ? t : paren(t)) + '^{' + n + '}';

  // ---------- normalised view of a parse-tree node ----------
  function flatSum(n, sign, out) {
    n = strip(n);
    if (n.k === 'bin' && (n.op === '+' || n.op === '-')) {
      flatSum(n.a, sign, out);
      flatSum(n.b, n.op === '-' ? -sign : sign, out);
    } else if (n.k === 'neg' && out.length) flatSum(n.a, -sign, out);
    else out.push({ sign, a: n });
    return out;
  }
  function flatProd(n, out) {
    const s = strip(n);
    if (s.k === 'bin' && s.op === '*') { flatProd(s.a, out); flatProd(s.b, out); } else out.push(n);
    return out;
  }
  function view(n) {
    n = strip(n);
    switch (n.k) {
      case 'num': case 'const': return { t: 'const' };
      case 'var': return { t: 'var', v: n.v };
      case 'neg': return { t: 'neg', a: n.a };
      case 'abs': return { t: 'fn', f: 'abs', arg: n.a, node: { k: 'abs', a: n.a } };
      case 'bin':
        if (n.op === '+' || n.op === '-') return { t: 'sum', terms: flatSum(n, 1, []) };
        if (n.op === '*') return { t: 'prod', fs: flatProd(n, []) };
        if (n.op === '/') return { t: 'quot', a: n.a, b: n.b };
        if (n.op === '^') return { t: 'pow', a: n.a, b: n.b };
        break;
      case 'fn': {
        if (n.pw) {
          const p = cas(n.pw);
          if (isNum(p) && val(p) === -1 && INV[n.f]) return { t: 'fn', f: INV[n.f], arg: n.arg, node: { k: 'fn', f: INV[n.f], arg: n.arg, pw: null } };
          return { t: 'pow', a: { k: 'fn', f: n.f, raw: n.raw, arg: n.arg, pw: null }, b: n.pw };
        }
        if (n.f === 'exp') return { t: 'pow', a: { k: 'const', v: 'e' }, b: n.arg, exp: true };
        return { t: 'fn', f: n.f, arg: n.arg, node: n };
      }
    }
    return { t: 'const' };
  }

  // ---------- context ----------
  function makeCtx(x, opts = {}) {
    const used = new Set(opts.used || []);
    const pool = ['u', 'v', 'w', 'p', 'q', 'g', 'h', 'k', 'm', 's'].filter((l) => !used.has(l) && l !== x);
    const yName = ['y', 'z', 'f', 'Y'].find((l) => !used.has(l) && l !== x);
    return {
      x, deps: new Set([x, ...(opts.implicit ? [opts.implicit] : [])]),
      dsym: opts.implicit ? { [opts.implicit]: S('dydx') } : {},
      partial: !!opts.partial, others: opts.others || [], pool, yName,
      xv: C.symTex(x), ox: opts.orderVar || x,
    };
  }
  const dep = (e, ctx) => { for (const s of ctx.deps) if (has(e, s)) return true; return false; };
  const dOp = (ctx) => (ctx.partial ? `\\frac{\\partial}{\\partial ${ctx.xv}}` : `\\frac{d}{d${ctx.xv}}`);
  const dOf = (t, ctx) => dOp(ctx) + (/^[a-zA-Z]$/.test(t) ? ' ' + t : paren(t));
  const dFrac = (top, bot, ctx, last) => (ctx.partial && last ? `\\frac{\\partial ${top}}{\\partial ${bot}}` : `\\frac{d${top}}{d${bot}}`);
  const isX = (n, ctx) => { const s = strip(n); return s.k === 'var' && s.v === ctx.x; };
  const isImp = (n, ctx) => { const s = strip(n); return s.k === 'var' && !!ctx.dsym[s.v]; };
  const T2 = (e, ctx) => C.tex(e, ctx.ox);
  const letters = (ctx, n) => ctx.pool.slice(0, n);

  function linearIn(e, ctx) {
    if (Object.keys(ctx.dsym).some((s) => has(e, s))) return false;
    const p = C.toPoly(e, ctx.x);
    return !!p && p.length === 2;
  }

  // ---------- the rules ----------
  function D(n, ctx) {
    const E = cas(n);
    if (!dep(E, ctx)) return constRule(n, ctx);
    const v = view(n);
    switch (v.t) {
      case 'var': return varRule(v, n, ctx);
      case 'neg': return negRule(v, n, ctx);
      case 'sum': return sumRule(v, n, ctx);
      case 'prod': return prodRule(v, n, ctx);
      case 'quot': return quotRule(v, n, ctx);
      case 'pow': return powRule(v, n, ctx);
      case 'fn': return fnRule(v, n, ctx);
    }
    return constRule(n, ctx);
  }
  function leaf(n, ctx, d, rule, why, p) {
    const items = [];
    if (p) items.push({ p });
    items.push({ m: `${dOf(T(n), ctx)} = ${T2(d, ctx)}` });
    return { d, trivial: true, why, rule, step: { rule, items } };
  }
  function constRule(n, ctx) {
    const others = ctx.partial ? ` (it doesn't contain $${ctx.xv}$, so it is treated as a constant)` : '';
    return leaf(n, ctx, ZERO, 'Constant rule', 'a constant', `The derivative of a constant is $0$${others}.`);
  }
  function varRule(v, n, ctx) {
    if (v.v === ctx.x) return leaf(n, ctx, ONE, 'Power rule', 'power rule', null);
    const d = ctx.dsym[v.v];
    return { d, trivial: true, why: `$${v.v}$ depends on $${ctx.xv}$`, rule: 'Implicit differentiation', step: { rule: 'Implicit differentiation', items: [{ p: `$${v.v}$ is a function of $${ctx.xv}$, so its derivative is written $\\frac{d${v.v}}{d${ctx.xv}}$.` }] } };
  }
  function negRule(v, n, ctx) {
    const r = D(v.a, ctx);
    const d = C.neg(r.d);
    if (r.trivial) return { ...r, d, step: { rule: r.rule, items: [...r.step.items.filter((it) => it.p), { m: `${dOf(T(n), ctx)} = ${negLine(r.d, d, ctx)}` }] } };
    return { d, trivial: false, rule: 'Constant multiple rule', step: { rule: 'Constant multiple rule', items: [
      { p: 'Keep the minus sign and differentiate what follows it.' }, { s: r.step },
      { m: `${dOf(T(n), ctx)} = ${negLine(r.d, d, ctx)}` }] } };
  }
  // −(2x) shown once: "= −2x", not "= −2x = −2x"
  function negLine(rd, d, ctx) {
    const lit = '-' + wrapF(T2(rd, ctx)), fin = T2(d, ctx);
    return norm(lit) === norm(fin) ? fin : `${lit} = ${fin}`;
  }

  // brief or nested explanation of a part's derivative
  function explain(label, r, ctx) {
    if (r.trivial) return [{ p: `$${label} = ${T2(r.d, ctx)}$ (${r.why}).` }];
    return [{ p: `Find $${label}$:` }, { s: r.step }];
  }

  function sumRule(v, n, ctx) {
    const rs = v.terms.map((t) => ({ ...t, r: D(t.a, ctx) }));
    let d = ZERO;
    for (const t of rs) d = add(d, t.sign < 0 ? C.neg(t.r.d) : t.r.d);
    const trivial = rs.every((t) => t.r.trivial) && rs.length <= 4;
    const anyMinus = rs.some((t) => t.sign < 0);
    const rule = anyMinus ? 'Sum and difference rule' : 'Sum rule';
    const items = [];
    const whys = [...new Set(rs.filter((t) => t.r.trivial && t.r.why !== 'a constant').map((t) => t.r.why))];
    items.push({ p: 'Differentiate each term separately' + (whys.length && rs.every((t) => t.r.trivial) ? ', using the ' + listJoin(whys.map((w) => w.replace(/^the /, ''))) + '.' : '.') + (rs.some((t) => t.r.why === 'a constant') ? ' A constant term has derivative $0$.' : '') });
    items.push({ m: `${dOf(T(n), ctx)} = ` + rs.map((t, i) => (i === 0 ? (t.sign < 0 ? '-' : '') : t.sign < 0 ? ' - ' : ' + ') + dOf(T(t.a), ctx)).join('') });
    for (const t of rs) if (!t.r.trivial) { items.push({ p: `For $${T(t.a)}$:` }); items.push({ s: t.r.step }); }
    const contrib = rs.map((t) => (t.sign < 0 ? C.neg(t.r.d) : t.r.d)).filter((c) => !isZero(c));
    let termwise = contrib.map((c, i) => {
      if (i === 0) return T2(c, ctx);
      return C.isNeg(c) ? ' - ' + wrapF(T2(C.neg(c), ctx)) : ' + ' + T2(c, ctx);
    }).join('');
    if (!contrib.length) termwise = '0';
    items.push({ m: '= ' + termwise });
    const fin = T2(d, ctx);
    if (contrib.length !== (d.t === 'add' ? d.a.length : isZero(d) ? 0 : 1)) items.push({ m: '= ' + fin });
    const why = whys.length === 1 ? whys[0] : 'term by term';
    return { d, trivial, why, rule, step: { rule, items } };
  }
  function listJoin(a) { return a.length <= 1 ? a.join('') : a.slice(0, -1).join(', ') + ' and ' + a[a.length - 1]; }

  function constFactor(consts, vr, n, ctx) {
    // c · g(x): constant multiple rule
    const c = mul(...consts.map(cas));
    const cT = consts.map(T).join(' ');
    const r = D(vr, ctx);
    const d = mul(c, r.d);
    const line = { m: `${dOf(T(n), ctx)} = ${juxt(cT, T2(r.d, ctx))}` + (T2(d, ctx) !== juxt(cT, T2(r.d, ctx)) ? ` = ${T2(d, ctx)}` : '') };
    if (r.trivial) {
      return { d, trivial: true, why: r.why, rule: r.rule, step: { rule: r.rule, items: [...r.step.items.filter((it) => it.p && !/^Keep the constant/.test(it.p)), { p: `Keep the constant $${cT}$ and differentiate $${T(vr)}$.` }, line] } };
    }
    return { d, trivial: false, rule: 'Constant multiple rule', step: { rule: 'Constant multiple rule', items: [{ p: `Keep the constant $${cT}$ and differentiate $${T(vr)}$.` }, { s: r.step }, line] } };
  }

  function prodRule(v, n, ctx) {
    const consts = v.fs.filter((f) => !dep(cas(f), ctx));
    const vars = v.fs.filter((f) => dep(cas(f), ctx));
    if (vars.length === 1) return constFactor(consts, vars[0], n, ctx);
    if (logCandidate(vars, [], ctx)) return logDiff(n, ctx, 'product');
    let res;
    if (vars.length === 2) res = product2(vars[0], vars[1], ctx);
    else if (vars.length === 3) res = product3(vars, ctx);
    else {
      const rest = vars.slice(1).reduce((a, b) => ({ k: 'bin', op: '*', a, b, implicit: true }));
      res = product2(vars[0], rest, ctx);
    }
    if (!consts.length) return res;
    const c = mul(...consts.map(cas)), cT = consts.map(T).join(' ');
    const d = mul(c, res.d);
    res.step.items.unshift({ p: `Keep the constant factor $${cT}$ outside; it multiplies the result.` });
    res.step.items.push({ m: `${dOf(T(n), ctx)} = ${juxt(cT, T2(res.d, ctx))}` + ` = ${T2(d, ctx)}` });
    return { ...res, d };
  }
  function product2(a, b, ctx) {
    const [u, w] = letters(ctx, 2);
    const ra = D(a, ctx), rb = D(b, ctx);
    const A = cas(a), B = cas(b);
    const d = add(mul(ra.d, B), mul(A, rb.d));
    const pr = ctx.partial ? ` Here a prime means $\\frac{\\partial}{\\partial ${ctx.xv}}$.` : '';
    const items = [
      { p: `This is a product, so use the product rule with $${u} = ${T(a)}$ and $${w} = ${T(b)}$.${pr}` },
      { m: `${dOp(ctx)}(${u}${w}) = ${u}'${w} + ${u}${w}'` },
      ...explain(`${u}'`, ra, ctx), ...explain(`${w}'`, rb, ctx),
    ];
    const lit = `${juxt(T2(ra.d, ctx), T(b))} + ${juxt(T(a), T2(rb.d, ctx))}`.replace(/\+ -/g, '- ');
    items.push({ m: `${dOp(ctx)}(${u}${w}) = ${lit}` });
    const fin = T2(d, ctx);
    if (norm(fin) !== norm(lit)) items.push({ m: `= ${fin}` });
    return { d, trivial: false, rule: 'Product rule', step: { rule: 'Product rule', items } };
  }
  function product3(fs, ctx) {
    const L = letters(ctx, 3);
    const rs = fs.map((f) => D(f, ctx)), Es = fs.map(cas);
    const d = add(...fs.map((_, i) => mul(...Es.map((E, j) => (i === j ? rs[i].d : E)))));
    const items = [
      { p: `This is a product of three factors: $${L[0]} = ${T(fs[0])}$, $${L[1]} = ${T(fs[1])}$ and $${L[2]} = ${T(fs[2])}$. The product rule extends to three factors.` },
      { m: `${dOp(ctx)}(${L.join('')}) = ${L[0]}'${L[1]}${L[2]} + ${L[0]}${L[1]}'${L[2]} + ${L[0]}${L[1]}${L[2]}'` },
    ];
    rs.forEach((r, i) => items.push(...explain(L[i] + "'", r, ctx)));
    const lit = fs.map((_, i) => juxt(...fs.map((f, j) => (i === j ? T2(rs[i].d, ctx) : T(f))))).join(' + ').replace(/\+ -/g, '- ');
    items.push({ m: `${dOp(ctx)}(${L.join('')}) = ${lit}` });
    const fin = T2(d, ctx);
    if (norm(fin) !== norm(lit)) items.push({ m: `= ${fin}` });
    return { d, trivial: false, rule: 'Product rule', step: { rule: 'Product rule', items } };
  }

  function quotRule(v, n, ctx) {
    const A = cas(v.a), B = cas(v.b);
    const depA = dep(A, ctx), depB = dep(B, ctx);
    if (!depB) {
      const r = D(v.a, ctx);
      const d = mul(r.d, pow(B, NEG1));
      const line = { m: `${dOf(T(n), ctx)} = \\frac{${T2(r.d, ctx)}}{${T(v.b)}}` + ` = ${T2(d, ctx)}` };
      if (r.trivial) return { d, trivial: true, why: r.why, rule: r.rule, step: { rule: r.rule, items: [{ p: `The denominator $${T(v.b)}$ is a constant, so differentiate the top and divide by it.` }, line] } };
      return { d, trivial: false, rule: 'Constant multiple rule', step: { rule: 'Constant multiple rule', items: [{ p: `The denominator $${T(v.b)}$ is a constant, so differentiate the top and divide by it.` }, { s: r.step }, line] } };
    }
    if (!depA) {
      // c / g(x): rewrite as c · g^(−1)
      const bs = strip(v.b);
      const simplePow = isX(bs, ctx) || (bs.k === 'bin' && bs.op === '^' && isX(bs.a, ctx) && !dep(cas(bs.b), ctx)) || (bs.k === 'fn' && (bs.f === 'sqrt' || bs.f === 'cbrt') && !bs.pw && isX(bs.arg, ctx));
      const e = mul(A, pow(B, NEG1));
      if (simplePow) {
        const d = C.diff(e, ctx.x);
        const asPow = `${isOne(A) ? '' : T(v.a) + ' '}${ctx.xv}^{${C.tex(mul(NEG1, expOf(B, ctx)))}}`;
        return { d, trivial: true, why: 'power rule', rule: 'Power rule', step: { rule: 'Power rule', items: [
          { p: `Write it as a power of $${ctx.xv}$: $${T(n)} = ${asPow}$. Then use the power rule, $\\frac{d}{d${ctx.xv}}${ctx.xv}^n = n${ctx.xv}^{n-1}$.` },
          { m: `${dOf(T(n), ctx)} = ${T2(d, ctx)}` }] } };
      }
      const inv = { k: 'bin', op: '^', a: { k: 'paren', a: v.b }, b: { k: 'neg', a: numA(1) } };
      const node = isOne(A) ? inv : { k: 'bin', op: '*', a: v.a, b: inv };
      const r = D(node, ctx);
      const items = [{ p: `The top is a constant, so write it as a negative power, $${T(node)}$, and use the chain rule rather than the quotient rule.` }, ...(r.step ? r.step.items : [])];
      return { d: r.d, trivial: false, rule: 'Chain rule', step: { rule: 'Chain rule', items } };
    }
    const nf = flatProd(v.a, []), df = flatProd(v.b, []);
    if (logCandidate(nf, df, ctx)) return logDiff(n, ctx, 'quotient');
    const [u, w] = letters(ctx, 2);
    const ra = D(v.a, ctx), rb = D(v.b, ctx);
    const d = mul(sub(mul(ra.d, B), mul(A, rb.d)), pow(B, N(-2)));
    const pr = ctx.partial ? ` Here a prime means $\\frac{\\partial}{\\partial ${ctx.xv}}$.` : '';
    const items = [
      { p: `This is a quotient, so use the quotient rule with $${u} = ${T(v.a)}$ (top) and $${w} = ${T(v.b)}$ (bottom).${pr}` },
      { m: `${dOp(ctx)}\\left(\\frac{${u}}{${w}}\\right) = \\frac{${u}'${w} - ${u}${w}'}{${w}^2}` },
      ...explain(`${u}'`, ra, ctx), ...explain(`${w}'`, rb, ctx),
    ];
    const t1 = juxt(T2(ra.d, ctx), T(v.b)), t2 = juxt(T(v.a), T2(rb.d, ctx));
    const lit = `\\frac{${t1} - ${wrapF(t2)}}{${powTex(T(v.b), 2)}}`;
    items.push({ m: `${dOp(ctx)}\\left(\\frac{${u}}{${w}}\\right) = ${lit}` });
    const fin = T2(d, ctx);
    if (norm(fin) !== norm(lit)) items.push({ m: `= ${fin}` });
    return { d, trivial: false, rule: 'Quotient rule', step: { rule: 'Quotient rule', items } };
  }
  function expOf(B, ctx) { // B = x^k → k
    if (B.t === 'sym') return ONE;
    if (B.t === 'pow') return B.e;
    return ONE;
  }

  // big products/quotients of powers → logarithmic differentiation
  function isPowered(f, ctx) {
    const s = strip(f);
    if (s.k === 'bin' && s.op === '^') { const e = cas(s.b); return !dep(e, ctx) && !(isNum(e) && val(e) === 1); }
    if (s.k === 'fn' && (s.f === 'sqrt' || s.f === 'cbrt')) return true;
    if (s.k === 'fn' && s.pw) return true;
    return false;
  }
  function logCandidate(num, den, ctx) {
    const all = [...num, ...den].filter((f) => dep(cas(f), ctx));
    const powered = all.filter((f) => isPowered(f, ctx));
    return all.length >= 3 && powered.length >= 2 && !Object.keys(ctx.dsym).length;
  }
  function logParts(n, ctx) { // [{coef (CAS), base (AST)}] with y = Π base^coef
    const out = [];
    const addF = (f, sgn) => {
      const s = strip(f);
      if (!dep(cas(s), ctx)) return;
      if (s.k === 'bin' && s.op === '^' && !dep(cas(s.b), ctx)) out.push({ c: mul(N(sgn), cas(s.b)), b: strip(s.a) });
      else if (s.k === 'fn' && s.f === 'sqrt' && !s.pw) out.push({ c: N(sgn, 2), b: strip(s.arg) });
      else if (s.k === 'fn' && s.f === 'cbrt' && !s.pw) out.push({ c: N(sgn, 3), b: strip(s.arg) });
      else if (s.k === 'fn' && s.pw && !dep(cas(s.pw), ctx)) out.push({ c: mul(N(sgn), cas(s.pw)), b: { ...s, pw: null } });
      else out.push({ c: N(sgn), b: s });
    };
    const s = strip(n);
    if (s.k === 'bin' && s.op === '/') { flatProd(s.a, []).forEach((f) => addF(f, 1)); flatProd(s.b, []).forEach((f) => addF(f, -1)); }
    else flatProd(s, []).forEach((f) => addF(f, 1));
    return out;
  }
  function logDiff(n, ctx, kind) {
    const y = ctx.yName;
    let lnR, intro;
    if (kind === 'power') {
      const s = view(n);
      lnR = { k: 'bin', op: '*', a: strip(s.b), b: { k: 'fn', f: 'ln', arg: strip(s.a), pw: null }, implicit: true };
      intro = `$${ctx.xv}$ appears in both the base and the power, so neither the power rule nor the exponential rule applies. Take natural logs of both sides first (logarithmic differentiation).`;
    } else {
      const parts = logParts(n, ctx);
      const terms = parts.map(({ c, b }) => {
        const lnb = { k: 'fn', f: 'ln', arg: { k: 'abs', a: b }, pw: null };
        if (isOne(c)) return { sign: 1, a: lnb };
        const neg = val(c) < 0, cc = neg ? C.neg(c) : c;
        const cA = isRat(cc) && cc.d !== 1 ? { k: 'bin', op: '/', a: numA(cc.n), b: numA(cc.d) } : (isRat(cc) ? numA(cc.n) : PR.numNode(cc));
        return { sign: neg ? -1 : 1, a: isOne(cc) ? lnb : { k: 'bin', op: '*', a: cA, b: lnb, implicit: true } };
      });
      lnR = terms.slice(1).reduce((acc, t) => ({ k: 'bin', op: t.sign < 0 ? '-' : '+', a: acc, b: t.a }), terms[0].sign < 0 ? { k: 'neg', a: terms[0].a } : terms[0].a);
      intro = `This is a ${kind} of several powers. Taking logs turns it into a sum, which is much easier to differentiate than repeated ${kind === 'quotient' ? 'quotient and product rules' : 'product rules'}.`;
    }
    const r = D(lnR, ctx);
    const E = cas(n);
    const d = mul(E, r.d);
    const dx = ctx.xv;
    const items = [
      { p: intro },
      { m: `${y} = ${T(n)}` },
      { m: `\\ln ${kind === 'power' ? y : '|' + y + '|'} = ${T(lnR)}` },
      { p: `Differentiate both sides with respect to $${dx}$. On the left the chain rule gives $\\frac{d}{d${dx}}\\ln ${y} = \\frac{1}{${y}}\\frac{d${y}}{d${dx}}$.` },
      ...(r.trivial ? [] : [{ s: r.step }]),
      { m: `\\frac{1}{${y}}\\frac{d${y}}{d${dx}} = ${T2(r.d, ctx)}` },
      { p: `Multiply both sides by $${y} = ${T(n)}$.` },
      { m: `\\frac{d${y}}{d${dx}} = ${juxt(T(n), T2(r.d, ctx))}` },
    ];
    return { d, trivial: false, rule: 'Logarithmic differentiation', step: { rule: 'Logarithmic differentiation', items } };
  }

  function powRule(v, n, ctx) {
    const A = cas(v.a), B = cas(v.b);
    const depA = dep(A, ctx), depB = dep(B, ctx);
    if (depA && depB) return logDiff(n, ctx, 'power');
    if (depA) {
      if (isX(v.a, ctx)) {
        const d = mul(B, pow(S(ctx.x), sub(B, ONE)));
        return leaf(n, ctx, d, 'Power rule', 'power rule', `Power rule: bring the power down and reduce it by one, $\\frac{d}{d${ctx.xv}}${ctx.xv}^n = n${ctx.xv}^{n-1}$.`);
      }
      if (isImp(v.a, ctx)) return impChain(n, ctx);
      return chainRule(n, ctx);
    }
    // constant base, variable power
    if (isX(v.b, ctx)) {
      const isE = A.t === 'sym' && A.s === 'e';
      const d = C.diff(cas(n), ctx.x);
      return leaf(n, ctx, d, 'Exponential rule', 'exponential rule', isE ? `$e^{${ctx.xv}}$ is its own derivative.` : `For a constant base $a$, $\\frac{d}{d${ctx.xv}}a^{${ctx.xv}} = a^{${ctx.xv}}\\ln a$.`);
    }
    if (isImp(v.b, ctx)) return impChain(n, ctx);
    return chainRule(n, ctx);
  }
  function fnRule(v, n, ctx) {
    if (isX(v.arg, ctx)) {
      const d = C.diff(cas(n), ctx.x);
      const rule = FAMILY[v.f] || 'Standard derivative';
      let p = null;
      if (v.f === 'sqrt') p = `Write $\\sqrt{${ctx.xv}} = ${ctx.xv}^{1/2}$ and use the power rule.`;
      else if (v.f === 'cbrt') p = `Write $\\sqrt[3]{${ctx.xv}} = ${ctx.xv}^{1/3}$ and use the power rule.`;
      else if (v.f === 'abs') p = `$|${ctx.xv}|$ has slope $-1$ for $${ctx.xv} < 0$ and $1$ for $${ctx.xv} > 0$, which is $\\frac{${ctx.xv}}{|${ctx.xv}|}$. It has no derivative at $${ctx.xv} = 0$.`;
      else if (v.f === 'log') p = `$\\log_{10} ${ctx.xv} = \\frac{\\ln ${ctx.xv}}{\\ln 10}$.`;
      else p = `Standard derivative of $${FN_TEXNAME[v.f] || '\\' + v.f}$.`;
      const why = v.f === 'sqrt' || v.f === 'cbrt' ? 'power rule' : `standard derivative of ${FN_NAME[v.f] || v.f}`;
      return leaf(n, ctx, d, rule, why, p);
    }
    if (isImp(v.arg, ctx)) return impChain(n, ctx);
    return chainRule(n, ctx);
  }
  // g(y) with y a function of x: one-line chain rule
  function impChain(n, ctx) {
    const d = C.diff(cas(n), ctx.x);
    const dy = Object.values(ctx.dsym)[0];
    const yv = Object.keys(ctx.dsym)[0];
    const D2 = mul(C.diff(cas(n), yv), dy);
    void d;
    return { d: D2, trivial: true, why: `chain rule, since $${yv}$ depends on $${ctx.xv}$`, rule: 'Chain rule', step: { rule: 'Chain rule', items: [
      { p: `$${yv}$ is a function of $${ctx.xv}$, so differentiate with respect to $${yv}$ and multiply by $\\frac{d${yv}}{d${ctx.xv}}$.` },
      { m: `${dOf(T(n), ctx)} = ${T2(D2, ctx)}` }] } };
  }

  // split "outer(inner)" for the chain rule; null when not composite
  function splitOuter(n, ctx, L) {
    const v = view(n);
    if (v.t === 'fn') {
      if (!dep(cas(v.arg), ctx)) return null;
      if (v.f === 'ln' && strip(v.arg).k === 'abs') return { outer: { k: 'fn', f: 'ln', arg: { k: 'abs', a: V(L) }, pw: null }, inner: strip(v.arg).a };
      if (v.f === 'abs') return { outer: { k: 'abs', a: V(L) }, inner: v.arg };
      return { outer: { k: 'fn', f: v.f, arg: V(L), pw: null }, inner: v.arg };
    }
    if (v.t === 'pow') {
      const depA = dep(cas(v.a), ctx), depB = dep(cas(v.b), ctx);
      if (depA && !depB) return { outer: { k: 'bin', op: '^', a: V(L), b: v.b }, inner: v.a };
      if (!depA && depB) return { outer: { k: 'bin', op: '^', a: v.a, b: V(L) }, inner: v.b };
    }
    return null;
  }
  function chainRule(n, ctx) {
    const layers = [];
    let cur = n;
    const pool = ctx.pool.slice();
    for (let guard = 0; guard < 6; guard++) {
      const L = pool[layers.length];
      const sp = splitOuter(cur, ctx, L);
      if (!sp) break;
      if (layers.length && (isX(sp.inner, ctx) || isImp(sp.inner, ctx))) break;
      layers.push({ L, outer: sp.outer, inner: sp.inner });
      cur = sp.inner;
      if (isX(cur, ctx) || isImp(cur, ctx)) break;
    }
    const inner = D(cur, ctx);
    const gs = layers.map((ly) => C.diff(cas(ly.outer), ly.L));
    let d = inner.d;
    for (let i = layers.length - 1; i >= 0; i--) d = mul(C.subsVar(gs[i], layers[i].L, cas(layers[i].inner)), d);
    const y = ctx.yName;
    const xv = ctx.xv;
    const items = [];
    const Ls = layers.map((l) => l.L);
    if (layers.length === 1) {
      items.push({ p: `This is a function of a function, so use the chain rule. Let $${Ls[0]} = ${T(layers[0].inner)}$, so $${y} = ${T(layers[0].outer)}$.` });
    } else {
      const defs = layers.map((l, i) => `$${i === 0 ? y : layers[i - 1].L} = ${T(l.outer)}$`);
      defs.push(`$${Ls[Ls.length - 1]} = ${T(cur)}$`);
      items.push({ p: `This is a chain of ${layers.length + 1} functions, so use the chain rule, working from the outside in: ${listJoin(defs)}.` });
    }
    const lastL = Ls[Ls.length - 1];
    if (!inner.trivial) { items.push({ p: `First find $${dFrac(lastL, xv, ctx, true)}$:` }); items.push({ s: inner.step }); }
    const chainF = [dFrac(y, Ls[0], ctx), ...Ls.slice(1).map((l, i) => dFrac(Ls[i], l, ctx)), dFrac(lastL, xv, ctx, true)];
    const lhs = ctx.partial ? `\\frac{\\partial ${y}}{\\partial ${xv}}` : `\\frac{d${y}}{d${xv}}`;
    const factors = [...gs.map((g, i) => C.tex(g, layers[i].L)), T2(inner.d, ctx)];
    items.push({ m: `${lhs} = ${chainF.join(' \\cdot ')} = ${factors.map((f, i) => wrapF(f, i === 0)).join(' \\cdot ')}` });
    items.push({ m: `= ${T2(d, ctx)}` });
    if (inner.trivial && inner.why && !isX(cur, ctx) && layers.length >= 1) {
      items.splice(1, 0, { p: `$${dFrac(lastL, xv, ctx, true)} = ${T2(inner.d, ctx)}$ (${inner.why}).` });
    }
    const trivial = layers.length === 1 && inner.trivial && linearIn(cas(cur), ctx);
    return { d, trivial, why: `chain rule with $${Ls[0]} = ${T(layers[0].inner)}$`, rule: 'Chain rule', step: { rule: 'Chain rule', items } };
  }

  function derive(ast, x, opts = {}) {
    const ctx = makeCtx(x, opts);
    return D(ast, ctx);
  }

  G.DERIVE = { derive, view, makeCtx, D, cas, T, juxt, topSum, wrapF, paren };
})(typeof window !== 'undefined' ? window : globalThis);
