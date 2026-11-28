/* simplify.js — tidies a derivative the way a textbook would.
 * Works on a factored form  c · Π bᵉ  (sums kept as bracketed factors), so results such as
 * 3(x² − 1), x^x(ln x + 1) and 2/(x² + 4) survive the CAS's habit of multiplying numbers out.
 * Also converts CAS expressions back into parse trees (for differentiating again). */
(function (G) {
  'use strict';
  const C = G.CAS;
  const { N, S, ZERO, ONE, NEG1, HALF, isNum, isRat, isInt, val, isZero, isOne, add, mul, pow, fn, key, has, expand, size, tex, txt, nmul, nneg, gcd } = C;

  let notes = null; // collects what was done, for the Simplify step

  // ---------- factored form ----------
  const fr1 = (c = ONE) => ({ c, f: new Map() });
  function put(fr, b, e) {
    if (isZero(e)) return;
    const k = key(b);
    const m = fr.f.get(k);
    if (m) {
      if (notes && isNum(m.e) && isNum(e) && val(m.e) * val(e) < 0 && !isNum(b)) notes.cancel.push(b);
      m.e = add(m.e, e);
      if (isZero(m.e)) fr.f.delete(k);
      else if (isNum(b) && isInt(m.e)) { fr.f.delete(k); fr.c = nmul(fr.c, C.numPow(b, m.e)); }
    } else if (isNum(b) && isInt(e)) fr.c = nmul(fr.c, C.numPow(b, e));
    else fr.f.set(k, { b, e });
  }
  function absorbNum(fr, p) {
    if (isNum(p)) { fr.c = nmul(fr.c, p); return; }
    if (p.t === 'mul') { for (const q of p.a) absorbNum(fr, q); return; }
    if (p.t === 'pow' && isNum(p.b)) { put(fr, p.b, p.e); return; }
    put(fr, p, ONE);
  }
  // content and sign of a sum: b = k · prim, prim with coprime integer coefficients
  function normSum(b, allowSign) {
    const cs = b.a.map((t) => C.splitCoef(t)[0]);
    if (!cs.every(isRat)) return [ONE, b];
    let g = 0, l = 1;
    for (const c of cs) { g = gcd(g, Math.abs(c.n)); l = l * c.d / gcd(l, c.d); }
    let k = N(g, l);
    if (allowSign && cs.every((c) => c.n < 0)) k = nneg(k);
    if (isOne(k)) return [ONE, b];
    const ik = C.ninv(k);
    return [k, add(...b.a.map((t) => mul(ik, t)))];
  }
  function frMul(fr, b, e) { // fr ← fr · b^e
    if (isZero(e)) return;
    if (isNum(b)) { if (isNum(e)) absorbNum(fr, C.numPow(b, e)); else put(fr, b, e); return; }
    if (b.t === 'mul' && isInt(e)) { for (const f of b.a) mulInto(fr, f, e); return; }
    if (b.t === 'mul' && isRat(e) && (e.d % 2 === 1 || b.a.every((f) => C.isPos(f) || (f.t === 'pow' && C.isPos(f.b))))) { for (const f of b.a) mulInto(fr, f, e); return; }
    if (b.t === 'pow' && isNum(b.e) && isInt(e)) { frMul(fr, b.b, mul(b.e, e)); return; }
    if (b.t === 'add') {
      const [k, prim] = normSum(b, isInt(e));
      if (!isOne(k)) {
        if (notes && !isInt(k)) notes.cleared.push(b);
        absorbNum(fr, C.numPow(k, e));
      }
      put(fr, prim, e);
      return;
    }
    put(fr, b, e);
  }
  function mulInto(fr, e, p = ONE) {
    if (isNum(e)) { absorbNum(fr, C.numPow(e, p)); return; }
    if (e.t === 'mul') { for (const f of e.a) mulInto(fr, f, p); return; }
    if (e.t === 'pow' && (isNum(e.e) || isNum(e.b) || (e.b.t === 'sym' && e.b.s === 'e'))) { frMul(fr, e.b, mul(e.e, p)); return; }
    frMul(fr, e, p);
  }
  function frTimes(a, b, p = 1) { // a ← a · b^p (p integer)
    a.c = nmul(a.c, C.numPow(b.c, N(p)));
    for (const { b: bb, e } of b.f.values()) put(a, bb, mul(e, N(p)));
    return a;
  }
  const frClone = (a) => { const r = fr1(a.c); for (const [k, v] of a.f) r.f.set(k, { b: v.b, e: v.e }); return r; };
  function frToCAS(fr) { return mul(fr.c, ...[...fr.f.values()].map(({ b, e }) => pow(b, e))); }
  const frIsOne = (fr) => isOne(fr.c) && fr.f.size === 0;

  // ---------- identities ----------
  const isFnPow = (t, f) => t.t === 'pow' && isInt(t.e) && t.e.n >= 2 && t.b.t === 'fn' && t.b.f === f;
  function factorsOf(t) { return t.t === 'mul' ? t.a : [t]; }
  function pythag(terms) {
    const PAIRS = [['sin', 'cos', 1], ['cos', 'sin', 1], ['cosh', 'sinh', -1]];
    let changed = true, guard = 0;
    terms = terms.slice();
    while (changed && guard++ < 10) {
      changed = false;
      outer: for (let i = 0; i < terms.length; i++) {
        for (const f of factorsOf(terms[i])) {
          for (const [a, b, sg] of PAIRS) {
            if (!isFnPow(f, a)) continue;
            const u = f.b.x;
            const R = mul(terms[i], pow(fn(a, u), N(-2)));
            // R·a² + R·b² = R   (or cosh² − sinh² = 1)
            const partner = mul(N(sg), R, pow(fn(b, u), N(2)));
            let j = terms.findIndex((t, q) => q !== i && key(t) === key(partner));
            if (j >= 0) {
              if (notes) notes.pythag.push(a === 'cosh' ? '\\cosh^2 u - \\sinh^2 u = 1' : '\\sin^2 u + \\cos^2 u = 1');
              const keep = terms.filter((_, q) => q !== i && q !== j);
              terms = [...keep, R]; changed = true; break outer;
            }
            // p·R·sin² + q·R·cos² (p, q the same sign) = m·R + (p − m)·R·sin² + (q − m)·R·cos², m the smaller
            if (a !== 'cosh') {
              const [cR, rR] = C.splitCoef(R);
              const [cb, rb] = C.splitCoef(mul(rR, pow(fn(b, u), N(2))));
              const jj = terms.findIndex((t, q) => q !== i && key(C.splitCoef(t)[1]) === key(rb));
              if (jj >= 0 && isRat(cR) && isRat(cb)) {
                const k = C.ndiv(C.splitCoef(terms[jj])[0], cb);
                if (isRat(k) && val(k) * val(cR) > 0) {
                  const m = Math.abs(val(k)) < Math.abs(val(cR)) ? k : cR;
                  if (notes) notes.pythag.push('\\sin^2 u + \\cos^2 u = 1');
                  const keep = terms.filter((_, q) => q !== i && q !== jj);
                  terms = [...keep, mul(m, rR), mul(C.nadd(cR, nneg(m)), rR, pow(fn(a, u), N(2))), mul(C.nadd(k, nneg(m)), rR, pow(fn(b, u), N(2)))].filter((t) => !isZero(t));
                  changed = true; break outer;
                }
              }
            }
            // R·sin² − R = −R·cos²
            if (a !== 'cosh') {
              j = terms.findIndex((t, q) => q !== i && key(t) === key(mul(NEG1, R)));
              if (j >= 0) {
                if (notes) notes.pythag.push('\\sin^2 u + \\cos^2 u = 1');
                const keep = terms.filter((_, q) => q !== i && q !== j);
                terms = [...keep, mul(NEG1, R, pow(fn(b, u), N(2)))]; changed = true; break outer;
              }
            }
          }
        }
      }
    }
    return terms;
  }

  // ---------- simplify a sum into factored form ----------
  function sumFR(Sx, x, depth) {
    let terms = pythag(Sx.a);
    if (terms.length === 1) return exprFR(terms[0], x, depth);
    const S2 = add(...terms);
    if (S2.t !== 'add') return exprFR(S2, x, depth);
    terms = S2.a;
    const saved = notes; notes = null;
    const frs = terms.map((t) => { if (t.t === "mul" && depth < 2 && t.a.some((f) => f.t === "pow" && f.b.t === "add" && isInt(f.e) && f.e.n < 0)) return exprFR(t, x, depth + 1); const r = fr1(); mulInto(r, t); return r; });
    notes = saved;
    // common factor (including common denominators: missing factors count as power 0)
    const g = fr1();
    const cs = frs.map((r) => r.c);
    if (cs.every(isRat)) {
      let gn = 0, ld = 1;
      for (const c of cs) { gn = gcd(gn, Math.abs(c.n)); ld = ld * c.d / gcd(ld, c.d); }
      g.c = N(gn || 1, ld);
    }
    const keys = new Set();
    frs.forEach((r) => r.f.forEach((_, k) => keys.add(k)));
    for (const k of keys) {
      const ms = frs.map((r) => r.f.get(k));
      const base = ms.find(Boolean).b;
      if (ms.every((m) => !m || isNum(m.e))) {
        let mn = Infinity, mnE = null;
        for (const m of ms) { const v = m ? val(m.e) : 0; if (v < mn) { mn = v; mnE = m ? m.e : ZERO; } }
        if (mn !== 0 && mnE) put(g, base, mnE);
      } else if (ms.every((m) => m && key(m.e) === key(ms[0].e))) put(g, base, ms[0].e);
    }
    const negs = frs.filter((r) => val(r.c) < 0).length;
    if (negs > frs.length - negs) g.c = nneg(g.c);
    const trivialG = frIsOne(g);
    let rest;
    if (trivialG) rest = S2;
    else {
      const ig = fr1(); frTimes(ig, g, -1);
      const saved2 = notes; notes = null;
      rest = add(...frs.map((r) => frToCAS(frTimes(frClone(r), ig))));
      notes = saved2;
    }
    // expand the bracket if that makes it simpler
    if (rest.t === 'add' && size(rest) < 600) {
      const E = expand(rest);
      if (key(E) !== key(rest) && (size(E) < size(rest) || (isPolyIn(E, [x]) && size(E) <= size(rest) * 1.3))) { rest = E; if (notes && depth <= 2) notes.expanded = true; }
      else {
        // expanding may let sin² + cos² = 1 collapse
        const P = E.t === 'add' ? add(...pythag(E.a)) : E;
        if (key(P) !== key(E) && size(P) < size(rest)) rest = P;
      }
    }
    if (rest.t === 'add' && depth < 4 && key(rest) !== key(Sx)) {
      const sub = sumFR(rest, x, depth + 1);
      if (sub.f.size > 1 || [...sub.f.values()].some((m) => m.b.t !== 'add') || !isOne(sub.c)) {
        const out0 = frClone(g);
        frTimes(out0, sub);
        return out0;
      }
    }
    if (rest.t === 'add') { const P = pythag(rest.a); if (P.length !== rest.a.length) rest = add(...P); }
    if (notes && depth > 0 && [...g.f.values()].some((m) => isNum(m.e) && val(m.e) < 0)) notes.nested = true;
    if (notes && depth > 0 && isRat(g.c) && g.c.d > 1) notes.cleared.push(Sx);
    if (notes && !trivialG && depth <= 1 && frs.length > 1) {
      const den = fr1(), top = fr1(isRat(g.c) ? N(Math.abs(g.c.n)) : ONE);
      if (isRat(g.c) && g.c.d > 1) den.c = N(g.c.d);
      for (const { b, e } of g.f.values()) { if (isNum(e) && val(e) < 0) put(den, b, mul(NEG1, e)); else put(top, b, e); }
      if (den.f.size) notes.commonDen.push(frTex(den, x));
      if (!frIsOne(top)) notes.common.push(frTex(top, x));
    }
    const out = frClone(g);
    if (rest.t === 'add') frMul(out, rest, ONE); else mulInto(out, rest);
    return out;
  }
  function exprFR(e, x, depth) {
    if (e.t === 'add') return sumFR(e, x, depth);
    const fr = fr1();
    for (const f of factorsOf(e)) {
      if (isNum(f)) { absorbNum(fr, f); continue; }
      const [b, p] = f.t === 'pow' && isNum(f.e) ? [f.b, f.e] : [f, ONE];
      if (b.t === 'add' && isInt(p) && depth < 3 && size(b) < 400) {
        const sub = sumFR(b, x, depth + 1);
        frTimes(fr, sub, p.n);
      } else mulInto(fr, f);
    }
    return fr;
  }

  // factor polynomial brackets when a factor would cancel
  function cancelPolys(fr, x) {
    for (const m of [...fr.f.values()]) {
      if (m.b.t !== 'add' || !isInt(m.e) || !fr.f.has(key(m.b))) continue;
      const p = C.toPoly(m.b, x);
      if (!p || p.length < 3 || !p.every(isRat)) continue;
      const { roots, rest } = C.rationalRoots(p);
      if (!roots.length) continue;
      const lin = roots.map(({ r, m: mult }) => ({ b: add(mul(N(r.d), S(x)), N(-r.n)), r, mult }));
      const hits = lin.some((l) => {
        for (const o of fr.f.values()) {
          if (!isNum(o.e) || val(o.e) * val(m.e) >= 0) continue;
          if (key(o.b) === key(l.b) || isZero(add(o.b, l.b))) return true;
        }
        return false;
      });
      if (!hits) continue;
      fr.f.delete(key(m.b));
      const e = m.e;
      frMul(fr, C.fromPoly(rest, x), e);
      for (const l of lin) {
        absorbNum(fr, C.numPow(N(1, l.r.d), mul(N(l.mult), e)));
        frMul(fr, l.b, mul(N(l.mult), e));
      }
    }
    negPairs(fr);
  }
  // divide a bracket by another that is linear in some atom (cos x, eˣ, x…), when it goes exactly
  function atomsOf(e) {
    const out = new Map();
    for (const t of e.t === 'add' ? e.a : [e]) for (const f of factorsOf(t)) {
      const b = f.t === 'pow' && isInt(f.e) ? f.b : f;
      if (!isNum(b) && b.t !== 'add') out.set(key(b), b);
    }
    return [...out.values()];
  }
  function polyInAtom(e, atom) {
    const ak = key(atom), cs = [];
    for (const t of e.t === 'add' ? e.a : [e]) {
      let k = 0;
      const rest = [];
      for (const f of factorsOf(t)) {
        if (key(f) === ak) k += 1;
        else if (f.t === 'pow' && key(f.b) === ak && isInt(f.e) && f.e.n > 0) k += f.e.n;
        else rest.push(f);
      }
      const c = mul(...rest);
      if (key(c).includes(ak) || k > 8) return null;
      cs[k] = cs[k] ? add(cs[k], c) : c;
    }
    for (let i = 0; i < cs.length; i++) if (!cs[i]) cs[i] = ZERO;
    return cs;
  }
  function divideLinear(Nx, Dx) {
    for (const atom of atomsOf(Dx)) {
      const dc = polyInAtom(Dx, atom);
      if (!dc || dc.length !== 2) continue;
      const nc = polyInAtom(Nx, atom);
      if (!nc || nc.length < 2) continue;
      const [b, a] = dc, ia = pow(a, NEG1), n = nc.length - 1, q = new Array(n);
      let r = nc[n];
      for (let k = n - 1; k >= 0; k--) { q[k] = mul(r, ia); r = sub(nc[k], mul(b, q[k])); }
      if (!isZero(r) && !isZero(expand(r))) continue;
      return add(...q.map((c, k) => mul(c, pow(atom, N(k)))));
    }
    return null;
  }
  const sub = (a, b) => add(a, mul(NEG1, b));
  function cancelSums(fr) {
    for (let guard = 0; guard < 4; guard++) {
      let changed = false;
      const nums = [...fr.f.values()].filter((m) => m.b.t === 'add' && isInt(m.e) && m.e.n > 0);
      const dens = [...fr.f.values()].filter((m) => m.b.t === 'add' && isInt(m.e) && m.e.n < 0);
      outer: for (const nm of nums) for (const dm of dens) {
        if (size(nm.b) > 300) continue;
        const E = expand(nm.b);
        const cands = [nm.b, E.t === 'add' ? add(...pythag(E.a)) : E];
        for (const Nx of cands) {
          const Q = divideLinear(Nx, dm.b);
          if (!Q) continue;
          const Nb = nm.b, Db = dm.b;
          put(fr, Nb, NEG1);
          put(fr, Db, ONE);
          if (notes) notes.cancel.push(Db);
          mulInto(fr, Q);
          changed = true;
          break outer;
        }
      }
      if (!changed) break;
    }
  }

  // (1 − x) and (x − 1) are the same bracket up to sign
  function negPairs(fr) {
    const ent = [...fr.f.values()].filter((m) => m.b.t === 'add' && isInt(m.e));
    for (let i = 0; i < ent.length; i++) for (let j = i + 1; j < ent.length; j++) {
      const a = ent[i], b = ent[j];
      if (!fr.f.has(key(a.b)) || !fr.f.has(key(b.b))) continue;
      if (!isZero(add(a.b, b.b))) continue;
      fr.f.delete(key(b.b));
      if (notes) notes.negPair = [b.b, a.b];
      if (b.e.n % 2) fr.c = nneg(fr.c);
      put(fr, a.b, b.e);
    }
  }
  // x²/|x| = |x|: an even power of u is the same power of |u|, so it can cancel with |u| below
  function absPairs(fr) {
    for (const m of [...fr.f.values()]) {
      if (m.b.t !== 'fn' || m.b.f !== 'abs' || !isRat(m.e) || val(m.e) >= 0 || !fr.f.has(key(m.b))) continue;
      const o = fr.f.get(key(m.b.x));
      if (!o || !isInt(o.e) || o.e.n < 2) continue;
      const k = 2 * Math.min(Math.floor(o.e.n / 2), Math.ceil(-val(m.e) / 2));
      put(fr, m.b.x, N(-k)); put(fr, m.b, N(k));
    }
  }
  // 8/√2 = 4√2: no surds left in the denominator
  function rationalise(fr) {
    for (const m of [...fr.f.values()]) {
      if (!isRat(m.b) || m.b.d !== 1 || m.b.n < 2 || !isRat(m.e) || isInt(m.e) || val(m.e) > 0) continue;
      const k = Math.ceil(-val(m.e));
      fr.f.delete(key(m.b));
      fr.c = nmul(fr.c, N(1, Math.pow(m.b.n, k)));
      put(fr, m.b, add(m.e, N(k)));
    }
  }
  // 2ˣ·3ˣ = 6ˣ and ln 2 + ln 3 = ln 6
  // …and 2ˣ·3²ˣ = 18ˣ, 2ˣ·3⁻ˣ = (2/3)ˣ, 2 ln 3 + ln 2 = ln 18: exponents that are whole multiples of one expression
  function mergeBases(fr) {
    const groups = new Map();
    for (const m of fr.f.values()) {
      if (!isInt(m.b) || m.b.n < 2 || isNum(m.e)) continue;
      const [c, u] = C.splitCoef(m.e);
      if (!isInt(c)) continue;
      const k = key(u);
      if (!groups.has(k)) groups.set(k, []);
      groups.get(k).push({ m, c: c.n, u });
    }
    for (const ms of groups.values()) {
      if (ms.length < 2) continue;
      let num = 1, den = 1;
      for (const { m, c } of ms) { const p = Math.pow(m.b.n, Math.abs(c)); if (c > 0) num *= p; else den *= p; }
      if (num > 1e6 || den > 1e6) continue;
      ms.forEach(({ m }) => fr.f.delete(key(m.b)));
      put(fr, N(num, den), ms[0].u);
    }
    for (const m of [...fr.f.values()]) {
      const b = m.b;
      if (b.t !== 'add') continue;
      // c·ln n terms with whole c and whole n > 1
      const ts = b.a.map((t) => { const [c, r] = C.splitCoef(t); return isInt(c) && r.t === 'fn' && r.f === 'ln' && isInt(r.x) && r.x.n > 1 ? { c: c.n, n: r.x.n } : null; });
      if (ts.some((t) => !t)) continue;
      let num = 1, den = 1;
      for (const { c, n } of ts) { const p = Math.pow(n, Math.abs(c)); if (c > 0) num *= p; else den *= p; }
      // ln(2/3) would split straight back into ln 2 − ln 3, so only a whole number merges
      if (den !== 1 || num > 1e6) continue;
      fr.f.delete(key(b));
      put(fr, fn('ln', N(num)), m.e);
    }
  }
  // tan, sec, csc, cot (and hyperbolic ones) → sin and cos, so everything cancels properly
  const TO_SC = {
    tan: (u) => mul(fn('sin', u), pow(fn('cos', u), NEG1)), cot: (u) => mul(fn('cos', u), pow(fn('sin', u), NEG1)),
    sec: (u) => pow(fn('cos', u), NEG1), csc: (u) => pow(fn('sin', u), NEG1),
    tanh: (u) => mul(fn('sinh', u), pow(fn('cosh', u), NEG1)), coth: (u) => mul(fn('cosh', u), pow(fn('sinh', u), NEG1)),
    sech: (u) => pow(fn('cosh', u), NEG1), csch: (u) => pow(fn('sinh', u), NEG1),
  };
  function normTrig(e) {
    switch (e.t) {
      case 'fn': { const x = normTrig(e.x); return TO_SC[e.f] ? TO_SC[e.f](x) : fn(e.f, x); }
      case 'add': return add(...e.a.map(normTrig));
      case 'mul': return mul(...e.a.map(normTrig));
      case 'pow': return pow(normTrig(e.b), normTrig(e.e));
    }
    return e;
  }
  // sinⁿ/cosᵐ → tanⁿ secᵐ⁻ⁿ and friends (display form; the value is unchanged)
  const PAIRS = [['sin', 'cos', 'tan', 'sec'], ['cos', 'sin', 'cot', 'csc'], ['sinh', 'cosh', 'tanh', 'sech'], ['cosh', 'sinh', 'coth', 'csch']];
  function trigTidy(fr) {
    const saved = notes; notes = null;
    try { trigTidy0(fr); } finally { notes = saved; }
  }
  function trigTidy0(fr) {
    const get = (f, u) => fr.f.get(key(fn(f, u)));
    for (const m of [...fr.f.values()]) {
      if (m.b.t !== 'fn' || !isInt(m.e) || m.e.n <= 0 || !fr.f.has(key(m.b))) continue;
      const u = m.b.x;
      for (const [a, b, r] of PAIRS) {
        if (m.b.f !== a) continue;
        const o = get(b, u);
        if (!o || !isInt(o.e) || o.e.n >= 0) continue;
        const k = Math.min(m.e.n, -o.e.n);
        put(fr, m.b, N(-k)); put(fr, o.b, N(k)); put(fr, fn(r, u), N(k));
        break;
      }
    }
    // a lone cos⁻ᵏ (or sin, cosh, sinh) in the denominator → secᵏ
    for (const [, b, , rec] of PAIRS) {
      const den = [...fr.f.values()].filter((m) => isNum(m.e) && val(m.e) < 0);
      const hit = den.filter((m) => m.b.t === 'fn' && m.b.f === b && isInt(m.e));
      const others = () => [...fr.f.values()].filter((m) => m !== hit[0]).map((m) => key(m.b) + key(m.e)).join('|');
      if (hit.length === 1 && den.length === 1 && !others().includes(key(fn(b, hit[0].b.x))) && !others().includes(key(fn(b === 'cos' ? 'sin' : b === 'sin' ? 'cos' : b === 'cosh' ? 'sinh' : 'cosh', hit[0].b.x)))) {
        const d = hit[0], k = mul(NEG1, d.e), b0 = d.b;
        put(fr, b0, k); put(fr, fn(rec, b0.x), k);
      }
    }
  }
  const uTex = (u) => (u.t === 'sym' ? tex(u) : '\\left(' + tex(u) + '\\right)');
  const fnArgTex = (u) => (u.t === 'sym' ? ' ' + tex(u) : '\\left(' + tex(u) + '\\right)');

  // ---------- printing ----------
  function rankOf(b, x) {
    if (isNum(b)) return 0;
    if (b.t === 'sym') return b.s === x ? 2 : 1;
    if (b.t === 'add') return 6;
    if (b.t === 'pow' && b.b.t === 'sym' && b.b.s === 'e') return 3;
    if (b.t === 'fn') return 4;
    return 5;
  }
  function parts(fr, x) {
    const nu = [], de = [];
    for (const { b, e } of fr.f.values()) {
      if (isNum(e) && val(e) < 0) de.push({ b, e: nneg(e) });
      else nu.push({ b, e });
    }
    const ord = (a) => { const fs = a.map((m) => pow(m.b, m.e)); return C.orderFactors(fs, x).map((f) => a[fs.indexOf(f)]); };
    return [ord(nu), ord(de)];
  }
  function startsDigit(s) { return /^[\d.]/.test(s) || /^\\frac/.test(s); }
  function joinTex(coef, items) {
    let s = coef;
    for (const t of items) {
      if (s && (startsDigit(t) && /[\d}]$/.test(s))) s += ' \\cdot ' + t;
      else s += (s ? ' ' : '') + t;
    }
    return s;
  }
  function factorTex(b, e, x, alone) {
    if (isOne(e)) {
      const t = tex(b, x);
      return b.t === 'add' && !alone ? '\\left(' + t + '\\right)' : t;
    }
    return tex(pow(b, e), x);
  }
  function frTex(fr, x = 'x') {
    const [nu, de] = parts(fr, x);
    let c = fr.c, sign = '';
    if (val(c) < 0) { sign = '-'; c = nneg(c); }
    const rat = isRat(c);
    const cn = rat ? c.n : null, cd = rat ? c.d : 1;
    const coef = rat ? (cn === 1 && nu.length ? '' : String(cn)) : C.tex(c);
    const top = joinTex(coef, nu.map((m) => factorTex(m.b, m.e, x, nu.length === 1 && !coef && !(sign && !de.length && cd === 1)))) || '1';
    if (!de.length && cd === 1) return sign + top;
    const bot = joinTex(cd === 1 ? '' : String(cd), de.map((m) => factorTex(m.b, m.e, x, de.length === 1 && cd === 1)));
    return sign + '\\frac{' + top + '}{' + bot + '}';
  }
  function factorTxt(b, e, x, alone) {
    if (isOne(e)) { const t = txt(b, x); return b.t === 'add' && !alone ? '(' + t + ')' : t; }
    return txt(pow(b, e), x);
  }
  const bare = (q) => { let o = '', d = 0; for (const ch of q) { if (ch === '(') d++; else if (ch === ')') d--; else if (!d) o += ch; } return o; };
  function frTxt(fr, x = 'x') {
    const [nu, de] = parts(fr, x);
    let c = fr.c, sign = '';
    if (val(c) < 0) { sign = '-'; c = nneg(c); }
    const rat = isRat(c);
    const cn = rat ? c.n : null, cd = rat ? c.d : 1;
    const ps = [];
    if (!rat) ps.push(txt(c));
    else if (cn !== 1 || !nu.length) ps.push(String(cn));
    nu.forEach((m) => ps.push(factorTxt(m.b, m.e, x, nu.length === 1 && ps.length === 0)));
    const j = (a) => a.reduce((s, p, i) => (i === 0 ? p : s + (/^\d/.test(p) ? '*' : (/^\d+$/.test(s) && /^[a-zα-ω(|]/i.test(p)) || /^\(/.test(p) ? '' : ' ') + p), '');
    const top = j(ps) || '1';
    if (!de.length && cd === 1) return sign + top;
    const ds = [];
    if (cd !== 1) ds.push(String(cd));
    de.forEach((m) => ds.push(factorTxt(m.b, m.e, x, de.length === 1 && cd === 1)));
    let bot = j(ds);
    if (ds.length > 1 || /[ +\-*/]/.test(bare(bot))) bot = '(' + bot + ')';
    const t = ps.length === 1 && nu.length === 1 && nu[0].b.t === 'add' && isOne(nu[0].e) ? '(' + top + ')' : top;
    return sign + t + '/' + bot;
  }

  // sin/cos → tan inside every product of a CAS expression (for showing the unsimplified form)
  function casTrigTidy(e) {
    switch (e.t) {
      case 'add': return add(...e.a.map(casTrigTidy));
      case 'pow': return pow(casTrigTidy(e.b), casTrigTidy(e.e));
      case 'fn': return fn(e.f, casTrigTidy(e.x));
      case 'mul': {
        const fs = e.a.map(casTrigTidy);
        const fr = fr1();
        let simple = true;
        for (const f of fs) {
          if (isNum(f)) fr.c = nmul(fr.c, f);
          else if (f.t === 'pow' && isInt(f.e)) put(fr, f.b, f.e);
          else if (f.t === 'pow' || f.t === 'add') { put(fr, f, ONE); }
          else put(fr, f, ONE);
        }
        if (!simple) return mul(...fs);
        const saved = notes; notes = null;
        trigTidy(fr);
        notes = saved;
        return frToCAS(fr);
      }
    }
    return e;
  }
  // how long a formula looks on the page
  function vis(t) {
    return t.replace(/\\left|\\right|\\cdot|\\,|\\!/g, '').replace(/\\operatorname\{[a-z]+\}/g, 'f').replace(/\\frac/g, '/').replace(/\\[a-zA-Z]+/g, 'f').replace(/[{}\s]/g, '').length;
  }
  // a minus at the very front reads best; one opening a numerator, denominator or bracket costs more
  const score = (t) => vis(t) + 3 * (t.match(/^-/g) || []).length + 5 * (t.match(/(\{|\()-/g) || []).length;
  // −(x² − 2y)/… → (2y − x²)/…
  function absorbSign(fr) {
    if (val(fr.c) >= 0) return;
    const mixed = (b) => b.t === 'add' && b.a.some(C.isNeg) && b.a.some((t) => !C.isNeg(t));
    const ms = [...fr.f.values()];
    const m = ms.find((q) => isInt(q.e) && q.e.n === 1 && mixed(q.b)) || ms.find((q) => isInt(q.e) && q.e.n > 0 && q.e.n % 2 !== 0 && mixed(q.b));
    if (!m) return;
    fr.f.delete(key(m.b));
    fr.f.set(key(C.neg(m.b)), { b: C.neg(m.b), e: m.e });
    fr.c = nneg(fr.c);
  }

  // ---------- main entry ----------
  function samePts(a, b, vars) {
    const pts = [0.37, 1.23, -0.81, 2.29, -1.71, 0.58, 3.1];
    let n = 0;
    for (let i = 0; i < pts.length; i++) {
      const env = {};
      vars.forEach((v, j) => { env[v] = pts[(i + j * 3) % pts.length] * (j ? 0.83 : 1); });
      const p = C.evalN(a, env), q = C.evalN(b, env);
      if (!Number.isFinite(p) || !Number.isFinite(q)) continue;
      if (Math.abs(p - q) > 1e-7 * (1 + Math.abs(p))) return false;
      n++;
    }
    return true;
  }
  function isPolyIn(e, vars) {
    // polynomial in every variable (after expansion): no negative or fractional powers, no functions
    const ok = (t) => {
      if (isNum(t)) return isRat(t);
      if (t.t === 'sym') return true;
      if (t.t === 'add' || t.t === 'mul') return t.a.every(ok);
      if (t.t === 'pow') return isInt(t.e) && t.e.n > 0 && ok(t.b);
      return false;
    };
    return ok(e) && vars.some((v) => has(e, v));
  }

  /* simplify(R, x, vars) → { e (CAS), tex, txt, changed, notes, fr } */
  function simplify(R, x, vars = [x]) {
    notes = { common: [], commonDen: [], cancel: [], pythag: [], trig: [], cleared: [], expanded: false, poly: false };
    const done = (fr, e, t, tx, changed) => { const n = notes; notes = null; return { fr, e, tex: t, txt: tx, changed, notes: n }; };
    try {
      if (isNum(R)) return done(null, R, tex(R, x), txt(R, x), false);
      if (R.t === 'add' && isPolyIn(R, vars)) {
        const E = size(R) < 800 ? expand(R) : R;
        notes.poly = key(E) !== key(R);
        return done(null, E, tex(E, x), txt(E, x), notes.poly);
      }
      const R0 = R;
      R = normTrig(R);
      const fr = exprFR(R, x, 0);
      cancelPolys(fr, x);
      cancelSums(fr);
      negPairs(fr);
      absPairs(fr);
      rationalise(fr);
      mergeBases(fr);
      if (isZero(fr.c)) { notes.zero = true; return done(null, ZERO, '0', '0', true); }
      const eSC = frToCAS(fr); // sin/cos form, for further work
      trigTidy(fr);
      absorbSign(fr);
      if (!samePts(eSC, R0, vars)) return done(null, R0, tex(R0, x), txt(R0, x), false);
      const R1 = casTrigTidy(R0);
      const t = frTex(fr, x), rt = tex(R1, x);
      const forced = notes.cancel.length || notes.pythag.length || notes.cleared.length || notes.nested || notes.negPair;
      const better = t !== rt && (forced || score(t) < score(rt) || (score(t) === score(rt) && notes.common.length));
      if (!better) return done(null, R1, rt, txt(R1, x), key(R1) !== key(R0));
      return done(fr, frToCAS(fr), t, frTxt(fr, x), true);
    } catch (err) {
      notes = null;
      return { fr: null, e: R, tex: tex(R, x), txt: txt(R, x), changed: false, notes: null, error: err };
    }
  }

  // ---------- CAS expression → parse tree (so a result can be differentiated again) ----------
  const numAst = (v) => ({ k: 'num', v: String(v) });
  function ratAst(c) {
    if (!isRat(c)) return G.PARSE.numNode(c);
    if (c.d === 1) return numAst(c.n);
    return { k: 'bin', op: '/', a: numAst(c.n), b: numAst(c.d) };
  }
  const prodAst = (fs) => fs.reduce((a, b) => (a ? { k: 'bin', op: '*', a, b, implicit: true } : b), null);
  function A(e, x) {
    switch (e.t) {
      case 'num': return val(e) < 0 ? { k: 'neg', a: ratAst(nneg(e)) } : ratAst(e);
      case 'sym': return e.s === 'pi' || e.s === 'e' ? { k: 'const', v: e.s } : { k: 'var', v: e.s };
      case 'add': {
        const ts = C.orderTerms(e.a, x);
        let acc = A(ts[0], x);
        for (const t of ts.slice(1)) acc = C.isNeg(t) ? { k: 'bin', op: '-', a: acc, b: A(C.neg(t), x) } : { k: 'bin', op: '+', a: acc, b: A(t, x) };
        return acc;
      }
      case 'mul': return mulAst(e.a, x);
      case 'pow': {
        if (isNum(e.e) && val(e.e) < 0) return mulAst([e], x);
        if (isRat(e.e) && e.e.n === 1 && e.e.d === 2) return { k: 'fn', f: 'sqrt', arg: A(e.b, x), pw: null };
        if (isRat(e.e) && e.e.n === 1 && e.e.d === 3) return { k: 'fn', f: 'cbrt', arg: A(e.b, x), pw: null };
        if (e.b.t === 'fn' && e.b.f !== 'abs' && isInt(e.e) && e.e.n > 0 && !(e.b.f === 'ln' && e.b.x.t === 'fn')) return { k: 'fn', f: e.b.f, arg: A(e.b.x, x), pw: ratAst(e.e) };
        const b = A(e.b, x);
        return { k: 'bin', op: '^', a: e.b.t === 'add' || e.b.t === 'mul' || (isNum(e.b) && !isInt(e.b)) ? { k: 'paren', a: b } : b, b: A(e.e, x) };
      }
      case 'fn': {
        if (e.f === 'abs') return { k: 'abs', a: A(e.x, x) };
        return { k: 'fn', f: e.f, arg: A(e.x, x), pw: null };
      }
    }
    return numAst(0);
  }
  function mulAst(fs, x) {
    let c = ONE;
    const nu = [], de = [];
    for (const f of fs) {
      if (isNum(f)) { c = nmul(c, f); continue; }
      if (f.t === 'pow' && isNum(f.e) && val(f.e) < 0) de.push(pow(f.b, nneg(f.e)));
      else nu.push(f);
    }
    const neg = val(c) < 0;
    if (neg) c = nneg(c);
    const cn = isRat(c) ? N(c.n) : c, cd = isRat(c) ? c.d : 1;
    const wrap = (f) => { const a = A(f, x); return f.t === 'add' ? { k: 'paren', a } : a; };
    const top = prodAst([...(isOne(cn) && nu.length ? [] : [ratAst(cn)]), ...nu.map(wrap)]);
    let r = top;
    if (de.length || cd !== 1) {
      const bot = prodAst([...(cd !== 1 ? [numAst(cd)] : []), ...de.map(wrap)]);
      r = { k: 'bin', op: '/', a: top, b: bot };
    }
    return neg ? { k: 'neg', a: r } : r;
  }
  function frAst(fr, x) {
    if (!fr) return null;
    const [nu, de] = parts(fr, x);
    let c = fr.c;
    const neg = val(c) < 0;
    if (neg) c = nneg(c);
    const wrap = (m) => { const a = A(pow(m.b, m.e), x); return m.b.t === 'add' && isOne(m.e) ? { k: 'paren', a } : a; };
    const cn = isRat(c) ? N(c.n) : c, cd = isRat(c) ? c.d : 1;
    const top = prodAst([...(isOne(cn) && nu.length ? [] : [ratAst(cn)]), ...nu.map(wrap)]);
    let r = top;
    if (de.length || cd !== 1) r = { k: 'bin', op: '/', a: top, b: prodAst([...(cd !== 1 ? [numAst(cd)] : []), ...de.map(wrap)]) };
    return neg ? { k: 'neg', a: r } : r;
  }
  const toAst = (e, x) => A(e, x);

  G.SIMPLIFY = { simplify, frTex, frTxt, toAst, frAst, frToCAS, exprFR, isPolyIn };
})(typeof window !== 'undefined' ? window : globalThis);
