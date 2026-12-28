# Kernel-Verified Transversal Upper Bounds for Uniform Hypergraphs with Properties $(7,2)$ and $(8,2)$

Standalone preprint, zero-dependency pure Lean 4 formalization, and self-contained zero-float Python exact rational verifier establishing two unconditional all-$k$ upper bounds for Erdős Problem #644:

- **Theorem 1 ($r = 7$):** For every integer $k \ge 1$ and every (finite or infinite) $k$-uniform hypergraph $\mathcal{H}$ with property $(7,2)$ (or strictly-$7$-distinct-edges property $(7,2)_{\mathrm{dist}}$),
  $$\tau(\mathcal{H}) \le \left\lfloor \frac{173k}{200} \right\rfloor + 10 \qquad \Longrightarrow \qquad \limsup_{k \to \infty} \frac{f(k,7)}{k} \le \frac{173}{200} = 0.865 < \frac{7}{8}.$$
- **Theorem 2 ($r = 8$):** For every integer $k \ge 1$ and every (finite or infinite) $k$-uniform hypergraph $\mathcal{H}$ with property $(8,2)$,
  $$\tau(\mathcal{H}) \le \left\lfloor \frac{21k}{25} \right\rfloor + 2 \qquad \Longrightarrow \qquad \limsup_{k \to \infty} \frac{f(k,8)}{k} \le \frac{21}{25} = 0.840.$$
  Under the strictly-$8$-distinct-edges convention $(8,2)_{\mathrm{dist}}$, $\tau(\mathcal{H}) \le \max\!\bigl(7,\, \lfloor 21k/25 \rfloor + 2\bigr)$ for all $k \ge 1$ (hence $\lfloor 21k/25 \rfloor + 2$ for all $k \ge 6$).

## Positioning

- **Theorem 1** holds unconditionally for all $k \ge 1$ with an explicit additive constant $+10$ and is the first complete, zero-gap, kernel-verified Lean 4 asymptotic improvement over the $7/8$ coefficient of Fon-Der-Flaass, Kostochka, and Woodall (*Discrete Mathematics* 207, 1999, 277–284) (strictly improving $\lceil 7k/8 \rceil$ for all $k \ge 1001$). A concurrent unformalized outline by Jiang et al. (`arXiv:2610.02945v2`, `uclanlp/continual-graph-memory`) claims $\lceil (6k+3)/7 \rceil + 1$ for $k \ge 150$, with covering case trees in Section 4 outlined verbally rather than expanded leaf by leaf (and Section 4.2's proof sketch of Lemma 3.2 omitting minimality of $s \in (u, U]$).
- **Theorem 2** provides a kernel-verified fixed-$r$ upper bound for $r = 8$ with leading coefficient $21/25 = 0.840 < 6/7$ (strictly improving $\lceil 7k/8 \rceil$ for all $k \ge 57$) using only 7 single-mask 5-bin static templates (zero multi-mask templates, zero adaptive steps, zero Case 4 closure).

## Repository Layout

- `paper/main.tex` and `paper/main.pdf`: Standalone manuscript formatted for *Electronic Journal of Combinatorics* / *Discrete Mathematics* (13 pages, zero warnings, zero overfull boxes).
- `lean/`: Pure Lean 4.16.0 core formalization (zero external dependencies, zero Mathlib, zero `sorry`, zero `native_decide`, `#print axioms` depends strictly on `propext`, `Classical.choice`, `Quot.sound`):
  - `lean/Erdos644/Basic.lean`: Finite $k$-sets, transversals, $P_r$/$P_r^{\mathrm{dist}}$ equivalence, constructive 3-supply integer Hall flow, exact polytope avoidance, 8-corner trilinear convexity.
  - `lean/Erdos644/StaticTemplates.lean`: Single-mask $B$-bin static covering ($+1$ rounding) and multi-mask 4-bin direct primal covering ($\le 9$ slots/bin, zero LP duality).
  - `lean/Erdos644/AdaptiveAndCase4.lean`: Adaptive Move 1 (2D `RTree` 3-bin Hall), complete Case 4a & 4b closure ($r=7$), and Direct Closure ($r=8$).
  - `lean/Erdos644/Checker.lean`: Pure-`Nat` outer-ceiling polytope tightening, interval coverage, and reflection soundness theorems.
  - `lean/Erdos644/CertR7Base.lean`, `CertR7Iter1..7.lean`: 7-iteration exact certificate for Theorem 1 ($S_7 = 4{,}096{,}000$), verified by kernel `decide`.
  - `lean/Erdos644/CertR8.lean`: 4-iteration exact certificate for Theorem 2 ($S_8 = 24{,}000$), verified by kernel `decide`.
  - `lean/Erdos644/Main.lean` & `lean/Erdos644.lean`: Exported theorems `erdos644_r7`, `erdos644_r7_distinct`, `erdos644_r8`, `erdos644_r8_distinct`.
- `verify_all.py`: Self-contained zero-float Python 3 standard-library verifier (`fractions.Fraction` only, zero `assert`-only checks, runs identically under `-I` and `-I -O` in $<1$ second).
- `tests/test_regression.py`: Positive and negative tamper-rejection regression suite (tested under both `-I` and `-I -O`).
- `SHA256SUMS.txt`: SHA-256 checksums for all release files.
- `CITATION.cff`, `.zenodo.json`, `LICENSE`, `RELEASE-GUIDE.md`, `.github/workflows/ci.yml`: Archival metadata, MIT license, release checklist, and continuous integration workflow.

## Reproducing All Verifications

### 1. Zero-Float Exact Rational Python Verifier & Regression Tests (< 1 s)

```bash
python3 -I verify_all.py
python3 -I -O verify_all.py
python3 -I tests/test_regression.py
python3 -I -O tests/test_regression.py
```

Expected output:
```text
=== Zero-Float Exact Rational Verification (pure fractions.Fraction) ===
[PASS] Theorem 1: f(k, 7) <= floor(173k/200) + 10 for all k >= 1
[PASS] Theorem 2: f(k, 8) <= floor(21k/25) + 2 for all k >= 1
ALL ZERO-FLOAT EXACT VERIFICATIONS PASSED
```

### 2. Pure Lean 4 Core Formalization & Axiom Audit

Requires Lean 4 (`elan`, toolchain pinned in `lean/lean-toolchain` to `leanprover/lean4:v4.16.0`; zero Mathlib download required):

```bash
cd lean
lake build
lake env lean --stdin <<'EOF'
import Erdos644
#print axioms Erdos644.erdos644_r7
#print axioms Erdos644.erdos644_r7_distinct
#print axioms Erdos644.erdos644_r8
#print axioms Erdos644.erdos644_r8_distinct
EOF
```

Expected axiom output (identical for all four theorems):
```text
'Erdos644.erdos644_r7' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos644.erdos644_r7_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos644.erdos644_r8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos644.erdos644_r8_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 3. Checksum Verification

```bash
sha256sum -c SHA256SUMS.txt
```

## Author & License

- **Author:** Chucheng Xiang (`xcc2020@mail.ustc.edu.cn`, ORCID [0009-0000-3310-5528](https://orcid.org/0009-0000-3310-5528))
- **License:** MIT (`LICENSE`)
