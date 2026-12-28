#!/usr/bin/env python3
"""
Standalone Zero-Float Exact Rational Verifier (Python 3 stdlib only, pure fractions.Fraction)
for Erdős Problem #644 Transversal Upper Bounds:

  Theorem 1: f(k, 7) <= floor(173*k / 200) + 10   for all k >= 1
             (both at-most-7-edges and strictly-7-distinct-edges conventions)

  Theorem 2: f(k, 8) <= floor(21*k / 25) + 2      for all k >= 1
             (at-most-8-edges convention; max(7, floor(21*k / 25) + 2) under
              strictly-8-distinct-edges convention, hence <= floor(21*k / 25) + 2 for all k >= 6)

Verification guarantees:
  - ZERO floating-point arithmetic anywhere in the script (strictly pure fractions.Fraction / int).
  - ZERO `assert`-only checks: every validation uses `require(...)` raising `ValueError`, so
    `python3 -I verify_all.py` and `python3 -I -O verify_all.py` execute identical checks.
  - ZERO external dependencies (runs cleanly via `python3 -I verify_all.py`).
  - Combinatorial bitmask validation of all templates from scratch.
  - Exact rational verification of every iteration, interval cover, polytope prune/tightening,
    single-mask B-bin Hall static leaf (all 8 corners), multi-mask 4-bin direct primal static leaf
    (all 8 corners, explicit nonnegative rational primal weights — zero reliance on LP duality),
    Adaptive Move 1 2D r-tree leaf (3-bin Hall dropping pair i ONLY when r_i == Fraction(0)),
    symbolic all-k >= 1 Case 4a/4b (Theorem 1) and Direct Closure (Theorem 2) rational inequalities
    (supplemented by an explicit integer spot-check for k = 1..500; universal all-k soundness is
    established by the symbolic rational inequalities and the pure Lean 4 kernel proofs).
"""
import base64
import json
import time
import zlib
from fractions import Fraction

F0 = Fraction(0)
F1 = Fraction(1)
F2 = Fraction(2)

CERT_ZLIB_B64 = (
    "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"
)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def require_int(val, label: str) -> int:
    require(type(val) is int, f"{label} must be an exact int, got {type(val).__name__}")
    return val


def has_bit(m: int, j: int) -> bool:
    return ((m >> j) & 1) == 1


def load_certificates() -> dict:
    raw = zlib.decompress(base64.b64decode(CERT_ZLIB_B64))
    certs = json.loads(raw.decode("utf-8"))
    require(isinstance(certs, dict) and set(certs.keys()) == {"r7", "r8"},
            f"Unexpected certificate keys: {sorted(certs.keys()) if isinstance(certs, dict) else type(certs).__name__}")
    return certs


# ==============================================================================
# 1. COMBINATORIAL TEMPLATE VALIDATORS & EXACT RATIONAL CHECKERS
# ==============================================================================

def validate_single_mask_template(ms, B: int) -> None:
    require(isinstance(ms, (list, tuple)) and len(ms) == 3,
            f"Single-mask template must have length 3, got {ms!r}")
    m0, m1, m2 = (require_int(m, "single mask") for m in ms)
    for m in (m0, m1, m2):
        require(1 <= m < (1 << B), f"Invalid mask {m} for B={B}")
    require((m0 & m1) != 0 and (m0 & m2) != 0 and (m1 & m2) != 0,
            f"Non-intersecting masks {ms}")


def validate_multi_mask_template(Ms) -> int:
    require(isinstance(Ms, (list, tuple)) and len(Ms) == 6,
            f"Multi-mask template must have 6 atom lists, got {Ms!r}")
    for a in range(6):
        require(isinstance(Ms[a], (list, tuple)) and len(Ms[a]) >= 1,
                f"Multi-mask atom {a} must be a nonempty list")
        for m in Ms[a]:
            mi = require_int(m, f"multi mask atom {a}")
            require(1 <= mi < 16, f"Invalid 4-bin mask {mi} in atom {a}")
    for i in range(3):
        for j in range(i + 1, 3):
            for m1 in Ms[i]:
                for m2 in Ms[j]:
                    require((m1 & m2) != 0, f"Disjoint P-masks {m1}, {m2} in atoms {i}, {j}")
        for m1 in Ms[i]:
            for m2 in Ms[3 + i]:
                require((m1 & m2) != 0, f"Disjoint P/Q-masks {m1}, {m2} in atoms {i}, {3 + i}")
    max_bin_cnt = 0
    for b in range(4):
        cnt = sum(1 for a in range(6) for m in Ms[a] if has_bit(m, b))
        require(cnt <= 9, f"Bin {b} has {cnt} > 9 masks")
        if cnt > max_bin_cnt:
            max_bin_cnt = cnt
    return max_bin_cnt


def verify_single_mask_hall_exact(ms, B: int, p, q, alpha: Fraction) -> None:
    """Exact Fraction verification of 3-supply-to-B-bin Hall conditions."""
    f = [sum((p[i] for i in range(3) if has_bit(ms[i], j)), F0) for j in range(B)]
    for j in range(B):
        require(f[j] <= alpha, f"Fixed bin {j} load {f[j]} > {alpha}")
    cap = [alpha - f[j] for j in range(B)]
    for mask_S in range(1, 8):
        need = sum((q[i] for i in range(3) if has_bit(mask_S, i)), F0)
        U = 0
        for i in range(3):
            if has_bit(mask_S, i):
                U |= ms[i]
        avail = sum((cap[j] for j in range(B) if has_bit(U, j)), F0)
        require(need <= avail, f"Hall condition failed on S={mask_S}: {need} > {avail}")


def verify_single_mask_box_exact(ms, B: int, x0: Fraction, x1: Fraction,
                                 b0: Fraction, b1: Fraction, c0: Fraction, c1: Fraction,
                                 alpha: Fraction) -> int:
    """Verify all 8 corners of a single-mask B-bin static box in pure Fraction."""
    corners_checked = 0
    for xv in (x0, x1):
        for bv in (b0, b1):
            for cv in (c0, c1):
                p = (xv, bv, cv)
                q = (max(F0, F1 - bv - cv), max(F0, F1 - xv - cv), max(F0, F1 - xv - bv))
                verify_single_mask_hall_exact(ms, B, p, q, alpha)
                corners_checked += 1
    return corners_checked


def verify_multi_mask_primal_box_exact(Ms, w8_int, S: int, x0: Fraction, x1: Fraction,
                                       b0: Fraction, b1: Fraction, c0: Fraction, c1: Fraction,
                                       alpha: Fraction) -> int:
    """Direct exact rational PRIMAL verification of all 8 corners (zero LP duality trust!)."""
    require(isinstance(w8_int, (list, tuple)) and len(w8_int) == 8,
            f"Multi-mask primal leaf must specify 8 corner weight vectors, got {len(w8_int) if isinstance(w8_int, (list, tuple)) else type(w8_int).__name__}")
    flat = [(a, mu) for a in range(6) for mu in Ms[a]]
    idx = 0
    for xv in (x0, x1):
        for bv in (b0, b1):
            for cv in (c0, c1):
                w_int = w8_int[idx]
                idx += 1
                require(isinstance(w_int, (list, tuple)) and len(w_int) == len(flat),
                        f"Corner {idx - 1} weight length mismatch: expected {len(flat)}")
                w = [Fraction(require_int(v, f"primal weight corner {idx - 1}"), S) for v in w_int]
                for v in w:
                    require(v >= F0, f"Negative primal weight {v} at corner {idx - 1}")
                masses = (xv, bv, cv, max(F0, F1 - bv - cv), max(F0, F1 - xv - cv), max(F0, F1 - xv - bv))
                pos = 0
                for a in range(6):
                    ln = len(Ms[a])
                    atom_sum = sum(w[pos:pos + ln], F0)
                    require(atom_sum >= masses[a], f"Atom {a} primal sum {atom_sum} < {masses[a]}")
                    pos += ln
                for b in range(4):
                    load = sum((w[j] for j, (_, mu) in enumerate(flat) if has_bit(mu, b)), F0)
                    require(load <= alpha, f"Bin {b} primal load {load} > {alpha}")
    return 8


def verify_hall_3_exact(p, r, masks, alpha: Fraction) -> None:
    """Exact Fraction verification of 3-bin Hall condition; drops pair i ONLY when r[i] == 0."""
    require(isinstance(masks, (list, tuple)) and len(masks) == 3,
            f"3-bin Hall masks must have length 3, got {masks!r}")
    masks_i = [require_int(m, "3-bin mask") for m in masks]
    a = [F0 if r[i] == F0 else min(p[i], r[i]) for i in range(3)]
    b = [F0 if r[i] == F0 else max(p[i], r[i]) for i in range(3)]
    km = [0 if r[i] == F0 else masks_i[i] for i in range(3)]
    for i in range(3):
        if r[i] != F0:
            require(1 <= km[i] <= 7, f"Invalid active 3-bin mask {km[i]}")
    verify_single_mask_hall_exact(km, 3, a, b, alpha)


# ==============================================================================
# 2. EXACT POLYTOPE TIGHTENING & INTERVAL COVERAGE VERIFICATION
# ==============================================================================

def div_ceil_nat(a: int, b: int) -> int:
    require(b > 0, f"Denominator must be positive, got {b}")
    return (a + b - 1) // b


def tighten_box_exact(x0: Fraction, x1: Fraction, b0: Fraction, b1: Fraction,
                      c0: Fraction, c1: Fraction, gamma: Fraction, alpha: Fraction, S: int):
    """Sound exact rational tightening matching Lean's `tightenBox` (uses ceiling for upper bounds)."""
    if x0 + b0 > F1 or x0 + c0 > F1 or b0 + c0 > F1:
        return None
    if (F1 - gamma) * x0 + b0 > F1 - gamma * alpha:
        return None
    if gamma * x0 + c0 > F1 - (F1 - gamma) * alpha:
        return None
    if x0 + b0 + c0 > F2 - alpha:
        return None
    # Match exact ceiling grid tightening (always an outer over-approximation of the true polytope!)
    gn, gd = gamma.numerator, gamma.denominator
    A = int(alpha * S)
    x0n = int(x0 * S)
    require(alpha * S == A and x0 * S == x0n,
            f"Grid alignment failure for alpha={alpha}, x0={x0}, S={S}")
    b1_g = Fraction(div_ceil_nat(gd * S - gn * A - (gd - gn) * x0n, gd), S)
    c1_g = Fraction(div_ceil_nat(gd * S - (gd - gn) * A - gn * x0n, gd), S)
    require(b1_g >= F1 - gamma * alpha - (F1 - gamma) * x0,
            f"Ceiling upper bound b1_g={b1_g} is not an outer bound")
    require(c1_g >= F1 - (F1 - gamma) * alpha - gamma * x0,
            f"Ceiling upper bound c1_g={c1_g} is not an outer bound")
    b1_t = min(b1, F1 - x0, F1 - c0, b1_g, F2 - alpha - x0 - c0)
    c1_t = min(c1, F1 - x0, F1 - b0, c1_g, F2 - alpha - x0 - b0)
    x1_t = min(x1, F1 - b0, F1 - c0, F2 - alpha - b0 - c0)
    if b1_t < b0 or c1_t < c0 or x1_t < x0:
        return None
    return (x0, x1_t, b0, b1_t, c0, c1_t)


def verify_runs_split(runs, next_runs, killed_runs) -> None:
    """Verify every [a, b] in runs is completely covered by next_runs U killed_runs."""
    for label, group in (("runs", runs), ("next_runs", next_runs), ("killed_runs", killed_runs)):
        for a, b in group:
            require(F0 <= a <= b <= F1, f"Invalid interval [{a}, {b}] in {label}")
    pieces = sorted(list(next_runs) + list(killed_runs), key=lambda r: (r[0], r[1]))
    for a, b in runs:
        require(any(u <= a <= v for u, v in pieces), f"Left endpoint {a} uncovered")
        cur = a
        for u, v in pieces:
            if u <= cur and v > cur:
                cur = v
        require(cur >= b, f"Interval [{a}, {b}] only covered up to {cur}")


def clip_runs_exact(runs, u: Fraction):
    out = []
    for lo, hi in runs:
        if lo <= u:
            out.append((lo, min(hi, u)))
    return out


def max_in_runs_le_exact(runs, bound: Fraction):
    best = None
    for lo, hi in runs:
        if lo <= bound:
            cand = min(hi, bound)
            if best is None or cand > best:
                best = cand
    return best


# ==============================================================================
# 3. THEOREM 2 VERIFIER: f(k, 8) <= floor(21*k / 25) + 2 (ALL k >= 1)
# ==============================================================================

def verify_theorem2_r8(data: dict) -> dict:
    t0 = time.monotonic_ns()
    require(isinstance(data, dict), "r8 certificate data must be a dict")
    S = require_int(data["S"], "r8 S")
    A = require_int(data["A"], "r8 A")
    require(S > 0 and 0 < A < S, f"Invalid r8 scale S={S}, A={A}")
    alpha = Fraction(A, S)
    require(alpha == Fraction(21, 25), f"Unexpected alpha {alpha}")

    tmpls = data["templates"]
    require(isinstance(tmpls, (list, tuple)) and len(tmpls) >= 1, "r8 templates must be nonempty")
    for ms in tmpls:
        validate_single_mask_template(ms, B=5)

    stats = {"iters": 0, "static_leaves": 0, "static_corners": 0, "pruned_leaves": 0, "templates": len(tmpls)}

    def check_tree(tr, x0, x1, b0, b1, c0, c1, gamma):
        require(isinstance(tr, (list, tuple)) and len(tr) >= 1, f"Invalid r8 tree node {tr!r}")
        kind = tr[0]
        require(kind in ("p", "s", "sp"), f"Unknown r8 tree node kind {kind!r}")
        tb = tighten_box_exact(x0, x1, b0, b1, c0, c1, gamma, alpha, S)
        if kind == "p":
            require(len(tr) == 1, f"Invalid prune node {tr!r}")
            require(tb is None, f"Invalid prune on {(x0,x1,b0,b1,c0,c1)}")
            stats["pruned_leaves"] += 1
            return
        if tb is None:
            stats["pruned_leaves"] += 1
            return
        x0, x1, b0, b1, c0, c1 = tb
        if kind == "s":
            require(len(tr) == 2, f"Invalid r8 static leaf node {tr!r}")
            tid = require_int(tr[1], "r8 template id")
            require(0 <= tid < len(tmpls), f"r8 template id out of range: {tid}")
            c_cnt = verify_single_mask_box_exact(tmpls[tid], 5, x0, x1, b0, b1, c0, c1, alpha)
            stats["static_leaves"] += 1
            stats["static_corners"] += c_cnt
            return
        require(kind == "sp" and len(tr) == 5, f"Invalid r8 split node {tr!r}")
        axis = require_int(tr[1], "r8 split axis")
        mid_int = require_int(tr[2], "r8 split mid")
        L, R = tr[3], tr[4]
        mid = Fraction(mid_int, S)
        if axis == 0:
            require(x0 < mid < x1, f"Invalid axis-0 split {mid} not in ({x0}, {x1})")
            check_tree(L, x0, mid, b0, b1, c0, c1, gamma)
            check_tree(R, mid, x1, b0, b1, c0, c1, gamma)
        elif axis == 1:
            require(b0 < mid < b1, f"Invalid axis-1 split {mid} not in ({b0}, {b1})")
            check_tree(L, x0, x1, b0, mid, c0, c1, gamma)
            check_tree(R, x0, x1, mid, b1, c0, c1, gamma)
        else:
            require(axis == 2 and c0 < mid < c1, f"Invalid axis-{axis} split {mid} not in ({c0}, {c1})")
            check_tree(L, x0, x1, b0, b1, c0, mid, gamma)
            check_tree(R, x0, x1, b0, b1, mid, c1, gamma)

    cur_runs = [(F0, F1)]
    iters = data["iters"]
    require(isinstance(iters, (list, tuple)) and len(iters) >= 1, "r8 iters must be nonempty")
    for it_idx, it in enumerate(iters, 1):
        runs = [(Fraction(require_int(a, "r8 run lo"), S), Fraction(require_int(b, "r8 run hi"), S))
                for a, b in it["runs"]]
        next_runs = [(Fraction(require_int(a, "r8 nextRun lo"), S), Fraction(require_int(b, "r8 nextRun hi"), S))
                     for a, b in it["nextRuns"]]
        require(runs == cur_runs, f"r=8 Iter {it_idx} run chain mismatch")
        killed_runs = []
        for kill in it["kills"]:
            require(isinstance(kill, (list, tuple)) and len(kill) == 5, f"Invalid r8 kill entry {kill!r}")
            x0_i, x1_i, gn, gd, bts = kill
            x0 = Fraction(require_int(x0_i, "r8 kill x0"), S)
            x1 = Fraction(require_int(x1_i, "r8 kill x1"), S)
            gn_i = require_int(gn, "r8 kill gn")
            gd_i = require_int(gd, "r8 kill gd")
            require(gd_i > 0, f"Non-positive gamma denominator {gd_i}")
            gamma = Fraction(gn_i, gd_i)
            require(F0 <= gamma <= F1 and F0 <= x0 <= x1 <= alpha,
                    f"Invalid r8 kill bounds x=[{x0}, {x1}], gamma={gamma}")
            killed_runs.append((x0, x1))
            pairs = [(rb, rc) for rb in runs for rc in runs]
            require(isinstance(bts, (list, tuple)) and len(bts) == len(pairs),
                    f"r=8 Iter {it_idx} box-tree count mismatch: expected {len(pairs)}")
            for (rb, rc), tr in zip(pairs, bts, strict=True):
                check_tree(tr, x0, x1, rb[0], rb[1], rc[0], rc[1], gamma)
        verify_runs_split(runs, next_runs, killed_runs)
        cur_runs = next_runs
        stats["iters"] += 1

    # Direct closure check: cur_runs == [(17/30, 1)]
    y_min = Fraction(17, 30)
    require(cur_runs == [(y_min, F1)], f"Unexpected final r=8 runs: {cur_runs}")
    require(F0 < y_min < F1, f"Invalid y_min={y_min}")
    # Symbolic all-k >= 1 algebraic closure (also kernel-proved in Lean 4):
    #   k - ceil(17*k/30) + 1 = floor(13*k/30) + 1 <= floor(21*k/25) + 2
    # holds for ALL k >= 1 because 13/30 < 21/25 implies floor(13*k/30) <= floor(21*k/25).
    # Likewise k -> floor(21*k/25) + 2 is monotone nondecreasing and equals 7 at k = 6,
    # so max(7, floor(21*k/25) + 2) == floor(21*k/25) + 2 for ALL k >= 6.
    require(F1 - y_min == Fraction(13, 30) and Fraction(13, 30) < alpha,
            f"Direct closure margin failed: 1 - {y_min} >= {alpha}")
    require((21 * 6) // 25 + 2 == 7, "Unexpected r=8 distinct-edges threshold at k=6")
    # Explicit finite integer spot-check for k = 1..500 (inclusive) supplementing the symbolic proof:
    spot_checked = 0
    for k in range(1, 501):
        req = div_ceil_nat(17 * k, 30)
        require(1 <= req <= k, f"Invalid req={req} at k={k}")
        require(k - req + 1 <= (21 * k) // 25 + 2, f"Direct closure failed at k={k}")
        if k >= 6:
            require((21 * k) // 25 + 2 >= 7, f"r=8 distinct-edges threshold failed at k={k}")
        spot_checked += 1
    require(spot_checked == 500, f"Expected 500 finite spot-checks, got {spot_checked}")
    stats["spot_check_max_k"] = 500
    stats["elapsed_ms"] = (time.monotonic_ns() - t0) // 1_000_000
    return stats


# ==============================================================================
# 4. THEOREM 1 VERIFIER: f(k, 7) <= floor(173*k / 200) + 10 (ALL k >= 1)
# ==============================================================================

def verify_theorem1_r7(data: dict) -> dict:
    t0 = time.monotonic_ns()
    require(isinstance(data, dict), "r7 certificate data must be a dict")
    S = require_int(data["S"], "r7 S")
    A = require_int(data["A"], "r7 A")
    require(S > 0 and 0 < A < S, f"Invalid r7 scale S={S}, A={A}")
    alpha = Fraction(A, S)
    require(alpha == Fraction(173, 200), f"Unexpected alpha {alpha}")

    s1_tmpls = data["s1_templates"]
    sm_tmpls = data["sm_templates"]
    require(isinstance(s1_tmpls, (list, tuple)) and len(s1_tmpls) >= 1, "r7 s1_templates must be nonempty")
    require(isinstance(sm_tmpls, (list, tuple)) and len(sm_tmpls) >= 1, "r7 sm_templates must be nonempty")
    for ms in s1_tmpls:
        validate_single_mask_template(ms, B=4)
    max_bin_cnt = 0
    for Ms in sm_tmpls:
        c = validate_multi_mask_template(Ms)
        if c > max_bin_cnt:
            max_bin_cnt = c
    require(max_bin_cnt <= 9, f"Max multi-mask slots/bin {max_bin_cnt} > 9")

    stats = {
        "iters": 0,
        "s1_leaves": 0,
        "s1_corners": 0,
        "sm_leaves": 0,
        "sm_primal_corners": 0,
        "adapt_leaves": 0,
        "rtree_leaves": 0,
        "rtree_prunes": 0,
        "pruned_leaves": 0,
        "s1_templates": len(s1_tmpls),
        "sm_templates": len(sm_tmpls),
        "max_bin_masks": max_bin_cnt,
    }

    def check_rtree(rt, p_hi, r0_lo, r0_hi, r1_lo, r1_hi, runs2):
        require(isinstance(rt, (list, tuple)) and len(rt) >= 1, f"Invalid rtree node {rt!r}")
        kind = rt[0]
        require(kind in ("rp", "rl", "rsp"), f"Unknown rtree node kind {kind!r}")
        if kind == "rp":
            require(len(rt) == 1, f"Invalid rtree prune node {rt!r}")
            require(r0_lo + r1_lo > F1 or max_in_runs_le_exact(runs2, F1 - r0_lo - r1_lo) is None,
                    f"Invalid rtree prune on [{r0_lo}, {r0_hi}] x [{r1_lo}, {r1_hi}]")
            stats["rtree_prunes"] += 1
            return
        if r0_lo + r1_lo > F1:
            stats["rtree_prunes"] += 1
            return
        r2_hi = max_in_runs_le_exact(runs2, F1 - r0_lo - r1_lo)
        if r2_hi is None:
            stats["rtree_prunes"] += 1
            return
        if kind == "rl":
            require(len(rt) == 2, f"Invalid rtree leaf node {rt!r}")
            masks = rt[1]
            verify_hall_3_exact(p_hi, (r0_hi, r1_hi, r2_hi), masks, alpha)
            stats["rtree_leaves"] += 1
            return
        require(kind == "rsp" and len(rt) == 5, f"Invalid rtree split node {rt!r}")
        axis = require_int(rt[1], "rtree split axis")
        mid_int = require_int(rt[2], "rtree split mid")
        L, R = rt[3], rt[4]
        mid = Fraction(mid_int, S)
        if axis == 0:
            require(r0_lo <= mid <= r0_hi, f"Invalid rtree axis-0 split {mid} not in [{r0_lo}, {r0_hi}]")
            check_rtree(L, p_hi, r0_lo, mid, r1_lo, r1_hi, runs2)
            check_rtree(R, p_hi, mid, r0_hi, r1_lo, r1_hi, runs2)
        else:
            require(axis == 1 and r1_lo <= mid <= r1_hi,
                    f"Invalid rtree axis-{axis} split {mid} not in [{r1_lo}, {r1_hi}]")
            check_rtree(L, p_hi, r0_lo, r0_hi, r1_lo, mid, runs2)
            check_rtree(R, p_hi, r0_lo, r0_hi, mid, r1_hi, runs2)

    def check_tree(tr, x0, x1, b0, b1, c0, c1, runs, gamma):
        require(isinstance(tr, (list, tuple)) and len(tr) >= 1, f"Invalid r7 tree node {tr!r}")
        kind = tr[0]
        require(kind in ("p", "s1", "sm", "a", "sp"), f"Unknown r7 tree node kind {kind!r}")
        tb = tighten_box_exact(x0, x1, b0, b1, c0, c1, gamma, alpha, S)
        if kind == "p":
            require(len(tr) == 1, f"Invalid r7 prune node {tr!r}")
            require(tb is None, f"Invalid prune on {(x0,x1,b0,b1,c0,c1)}")
            stats["pruned_leaves"] += 1
            return
        if tb is None:
            stats["pruned_leaves"] += 1
            return
        x0, x1, b0, b1, c0, c1 = tb
        if kind == "s1":
            require(len(tr) == 2, f"Invalid r7 s1 node {tr!r}")
            tid = require_int(tr[1], "r7 s1 template id")
            require(0 <= tid < len(s1_tmpls), f"r7 s1 template id out of range: {tid}")
            c_cnt = verify_single_mask_box_exact(s1_tmpls[tid], 4, x0, x1, b0, b1, c0, c1, alpha)
            stats["s1_leaves"] += 1
            stats["s1_corners"] += c_cnt
            return
        if kind == "sm":
            require(len(tr) == 3, f"Invalid r7 sm node {tr!r}")
            tid = require_int(tr[1], "r7 sm template id")
            require(0 <= tid < len(sm_tmpls), f"r7 sm template id out of range: {tid}")
            w8_int = tr[2]
            c_cnt = verify_multi_mask_primal_box_exact(sm_tmpls[tid], w8_int, S, x0, x1, b0, b1, c0, c1, alpha)
            stats["sm_leaves"] += 1
            stats["sm_primal_corners"] += c_cnt
            return
        if kind == "a":
            require(len(tr) == 3, f"Invalid r7 adaptive node {tr!r}")
            u_int, rts = tr[1], tr[2]
            require(isinstance(u_int, (list, tuple)) and len(u_int) == 3,
                    f"Adaptive u_int must have length 3, got {u_int!r}")
            u = tuple(Fraction(require_int(v, "adaptive u"), S) for v in u_int)
            s_max = x1 + b1 + c1
            require(s_max <= alpha, f"Adaptive s_max={s_max} > {alpha}")
            slack = alpha - s_max
            q_max = (max(F0, F1 - b0 - c0), max(F0, F1 - x0 - c0), max(F0, F1 - x0 - b0))
            for t in range(3):
                require(F0 <= u[t] <= q_max[t], f"Adaptive u[{t}]={u[t]} outside [0, {q_max[t]}]")
            require(sum((q_max[t] - u[t] for t in range(3)), F0) <= slack,
                    f"Adaptive trim exceeds slack {slack}")
            cr = [clip_runs_exact(runs, u[t]) for t in range(3)]
            if any(len(c) == 0 for c in cr):
                stats["adapt_leaves"] += 1
                return
            pairs = [(r0, r1) for r0 in cr[0] for r1 in cr[1]]
            require(isinstance(rts, (list, tuple)) and len(rts) == len(pairs),
                    f"Adaptive rtree count mismatch: expected {len(pairs)}")
            p_hi = (x1, b1, c1)
            for (r0, r1), rt in zip(pairs, rts, strict=True):
                check_rtree(rt, p_hi, r0[0], r0[1], r1[0], r1[1], cr[2])
            stats["adapt_leaves"] += 1
            return
        require(kind == "sp" and len(tr) == 5, f"Invalid r7 split node {tr!r}")
        axis = require_int(tr[1], "r7 split axis")
        mid_int = require_int(tr[2], "r7 split mid")
        L, R = tr[3], tr[4]
        mid = Fraction(mid_int, S)
        if axis == 0:
            require(x0 < mid < x1, f"Invalid axis-0 split {mid} not in ({x0}, {x1})")
            check_tree(L, x0, mid, b0, b1, c0, c1, runs, gamma)
            check_tree(R, mid, x1, b0, b1, c0, c1, runs, gamma)
        elif axis == 1:
            require(b0 < mid < b1, f"Invalid axis-1 split {mid} not in ({b0}, {b1})")
            check_tree(L, x0, x1, b0, mid, c0, c1, runs, gamma)
            check_tree(R, x0, x1, mid, b1, c0, c1, runs, gamma)
        else:
            require(axis == 2 and c0 < mid < c1, f"Invalid axis-{axis} split {mid} not in ({c0}, {c1})")
            check_tree(L, x0, x1, b0, b1, c0, mid, runs, gamma)
            check_tree(R, x0, x1, b0, b1, mid, c1, runs, gamma)

    cur_runs = [(F0, F1)]
    iters = data["iters"]
    require(isinstance(iters, (list, tuple)) and len(iters) >= 1, "r7 iters must be nonempty")
    for it_idx, it in enumerate(iters, 1):
        runs = [(Fraction(require_int(a, "r7 run lo"), S), Fraction(require_int(b, "r7 run hi"), S))
                for a, b in it["runs"]]
        next_runs = [(Fraction(require_int(a, "r7 nextRun lo"), S), Fraction(require_int(b, "r7 nextRun hi"), S))
                     for a, b in it["nextRuns"]]
        require(runs == cur_runs, f"r=7 Iter {it_idx} run chain mismatch")
        killed_runs = []
        for kill in it["kills"]:
            require(isinstance(kill, (list, tuple)) and len(kill) == 5, f"Invalid r7 kill entry {kill!r}")
            x0_i, x1_i, gn, gd, bts = kill
            x0 = Fraction(require_int(x0_i, "r7 kill x0"), S)
            x1 = Fraction(require_int(x1_i, "r7 kill x1"), S)
            gn_i = require_int(gn, "r7 kill gn")
            gd_i = require_int(gd, "r7 kill gd")
            require(gd_i > 0, f"Non-positive gamma denominator {gd_i}")
            gamma = Fraction(gn_i, gd_i)
            require(F0 <= gamma <= F1 and F0 <= x0 <= x1 <= alpha,
                    f"Invalid r7 kill bounds x=[{x0}, {x1}], gamma={gamma}")
            killed_runs.append((x0, x1))
            pairs = [(rb, rc) for rb in runs for rc in runs]
            require(isinstance(bts, (list, tuple)) and len(bts) == len(pairs),
                    f"r=7 Iter {it_idx} box-tree count mismatch: expected {len(pairs)}")
            for (rb, rc), tr in zip(pairs, bts, strict=True):
                check_tree(tr, x0, x1, rb[0], rb[1], rc[0], rc[1], runs, gamma)
        verify_runs_split(runs, next_runs, killed_runs)
        cur_runs = next_runs
        stats["iters"] += 1

    # Case 4a & Case 4b closure check on cur_runs == [(0, 7/80), (21/40, 1)]
    x_max = Fraction(7, 80)
    y_min = Fraction(21, 40)
    require(cur_runs == [(F0, x_max), (y_min, F1)], f"Unexpected final r=7 runs: {cur_runs}")

    # Symbolic all-k >= 1 algebraic closure inequalities (also kernel-proved in Lean 4):
    # 1. Direct small-pair existence: 1 - y_min = 19/40 < alpha = 173/200
    require(F1 - y_min < alpha, "Case 4 small-pair existence margin failed")
    # 2. Subcase 4a (all three pairwise intersections <= x_max):
    #    |B1'| <= 3 * x_max <= alpha; 2 * y_min > 1; |B2'|,|B3'| <= x_max + 1/2 <= alpha; |B4'| <= 4*x_max <= alpha
    require(3 * x_max <= alpha, "Subcase 4a B1' bound failed")
    require(2 * y_min > F1, "Subcase 4a disjoint-large-pair bound failed")
    require(x_max + Fraction(1, 2) <= alpha, "Subcase 4a B2'/B3' bound failed")
    require(4 * x_max <= alpha, "Subcase 4a B4' bound failed")
    # 3. Subcase 4b (a12 >= y_min, a13 = X <= x_max, a23 <= X):
    #    - |A12| + |A13| + |A23| <= 1 - alpha/2 + 3/2 * x_max = 559/800 < alpha
    require(F1 - alpha / 2 + Fraction(3, 2) * x_max < alpha, "Subcase 4b B1' bound failed")
    #    - |C1|, |C2| <= 1 - y_min < y_min => |C1|, |C2| <= X
    require(F1 - y_min < y_min, "Subcase 4b C1/C2 bound failed")
    #    - 3-bin exact integer partition of C3: 4|A12| + k + 4X <= (5 - 2*alpha + 2*x_max)*k = (689/200)*k < (692/200)*k = 4*alpha*k < 4*M!
    lhs_4b = 5 - 2 * alpha + 2 * x_max
    rhs_4b = 4 * alpha
    require(lhs_4b == Fraction(689, 200), f"Unexpected lhs_4b={lhs_4b}")
    require(rhs_4b == Fraction(692, 200), f"Unexpected rhs_4b={rhs_4b}")
    require(lhs_4b < rhs_4b, "Subcase 4b 3-bin partition margin failed")
    # 4. Explicit finite integer spot-check for k = 1..500 (inclusive) supplementing the symbolic proof:
    spot_checked = 0
    for k in range(1, 501):
        M = (173 * k) // 200 + 1
        require(173 * k < 200 * M, f"Integer M margin failed at k={k}")
        require((173 * k) // 200 + 10 >= 10, f"Distinct-edges margin failed at k={k}")
        require(k - div_ceil_nat(21 * k, 40) + 1 <= (173 * k) // 200 + 10, f"Small-pair bound failed at k={k}")
        require((689 * k) // 200 < 4 * M, f"Subcase 4b integer margin failed at k={k}")
        spot_checked += 1
    require(spot_checked == 500, f"Expected 500 finite spot-checks, got {spot_checked}")
    stats["spot_check_max_k"] = 500
    stats["elapsed_ms"] = (time.monotonic_ns() - t0) // 1_000_000
    return stats


def main() -> None:
    t_all = time.monotonic_ns()
    certs = load_certificates()

    print("=== Zero-Float Exact Rational Verification (pure fractions.Fraction) ===")
    s1 = verify_theorem1_r7(certs["r7"])
    print(
        f"[PASS] Theorem 1: f(k, 7) <= floor(173k/200) + 10 for all k >= 1 "
        f"({s1['elapsed_ms']} ms)"
    )
    print(
        f"       iters={s1['iters']}, templates={s1['s1_templates']} single-mask + "
        f"{s1['sm_templates']} multi-mask (max {s1['max_bin_masks']} masks/bin), "
        f"s1_leaves={s1['s1_leaves']} ({s1['s1_corners']} corners), "
        f"sm_leaves={s1['sm_leaves']} ({s1['sm_primal_corners']} primal corners), "
        f"adapt_leaves={s1['adapt_leaves']} ({s1['rtree_leaves']} Hall leaves, "
        f"{s1['rtree_prunes']} r-prunes), pruned={s1['pruned_leaves']}"
    )
    print("       Case 4a & 4b closure: [0, 7/80] U [21/40, 1], 4b bound 689/200 < 692/200 = 4*(173/200)")

    s2 = verify_theorem2_r8(certs["r8"])
    print(
        f"[PASS] Theorem 2: f(k, 8) <= floor(21k/25) + 2 for all k >= 1 "
        f"({s2['elapsed_ms']} ms)"
    )
    print(
        f"       iters={s2['iters']}, templates={s2['templates']} single-mask 5-bin, "
        f"static_leaves={s2['static_leaves']} ({s2['static_corners']} corners), "
        f"pruned={s2['pruned_leaves']}, adaptive_leaves=0, Case4=not_needed"
    )
    print("       Direct closure: [17/30, 1], 1 - 17/30 = 13/30 < 21/25")

    tot_ms = (time.monotonic_ns() - t_all) // 1_000_000
    print(f"ALL ZERO-FLOAT EXACT VERIFICATIONS PASSED (total: {tot_ms} ms)")


if __name__ == "__main__":
    main()
