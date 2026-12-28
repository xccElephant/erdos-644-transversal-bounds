# Release Guide: `erdos-644-transversal-bounds`

This guide documents the complete, reproducible steps to publish this local release package to GitHub, Zenodo, arXiv (`math.CO`), and a peer-reviewed combinatorics journal (*Electronic Journal of Combinatorics* or *Discrete Mathematics*).

## 1. Package Inventory & Pre-Release Verification

Before uploading externally, confirm all local checks pass cleanly:

```bash
# 1. Verify all file checksums
sha256sum -c SHA256SUMS.txt

# 2. Run the standalone zero-float Python exact rational verifier and regression suite (< 1 s)
python3 -I verify_all.py
python3 -I -O verify_all.py
python3 -I tests/test_regression.py
python3 -I -O tests/test_regression.py

# 3. Build the zero-dependency Lean 4 core formalization and audit axioms
(
  cd lean
  lake build
  lake env lean --stdin <<'EOF'
import Erdos644
#print axioms Erdos644.erdos644_r7
#print axioms Erdos644.erdos644_r7_distinct
#print axioms Erdos644.erdos644_r8
#print axioms Erdos644.erdos644_r8_distinct
EOF
  rm -rf .lake
)
```

## 2. GitHub Repository & Release Tag (`v1.1.0`)

1. Create a public GitHub repository named `erdos-644-transversal-bounds` under `xccElephant`.
2. Initialize a clean git repository inside this release folder (with no `.lake` or `__pycache__` directories), commit all files with author `Chucheng Xiang <xcc2020@mail.ustc.edu.cn>`, push `main`, and verify the GitHub Actions workflow `.github/workflows/ci.yml` turns green on both `verify-python-and-checksums` and `verify-lean4`.
3. Create and push annotated tag `v1.1.0` (`git tag -a v1.1.0 -m "v1.1.0: Kernel-verified f(k,7) <= floor(173k/200)+10 and f(k,8) <= floor(21k/25)+2"`), then publish the GitHub Release attaching `paper/main.pdf` and `SHA256SUMS.txt`.

## 3. Zenodo Archival Deposit

1. Connect `xccElephant/erdos-644-transversal-bounds` in Zenodo (or upload the release tarball directly using `.zenodo.json` metadata).
2. Confirm metadata fields:
   - **Title:** *Kernel-Verified Transversal Upper Bounds for Uniform Hypergraphs with Properties (7,2) and (8,2)*
   - **Creator:** `Xiang, Chucheng` (ORCID `0009-0000-3310-5528`, no institutional affiliation)
   - **License:** MIT
   - **Upload Type:** Publication / Preprint
3. Record the minted Zenodo DOI for citation in the arXiv comments and journal cover letter.

## 4. arXiv Submission (`math.CO`)

- **Primary category:** `math.CO` (Combinatorics)
- **Cross-list (optional):** `cs.LO` (Logic in Computer Science)
- **Source upload:** `paper/main.tex` (single-file LaTeX, standard TeX Live packages only: `geometry`, `amsmath`, `amssymb`, `amsthm`, `booktabs`, `microtype`, `hyperref`; compiles cleanly with `pdflatex` with 0 warnings and 0 overfull boxes).
- **Suggested Comments field:** `13 pages, 4 tables. Pure Lean 4 core formalization (zero external dependencies, zero sorry, standard axioms only) and standalone zero-float Python verifier available at https://github.com/xccElephant/erdos-644-transversal-bounds`
- **MSC 2020 classes:** `05C65, 05D05, 68V20`

## 5. Journal Submission (*Electronic Journal of Combinatorics* / *Discrete Mathematics*)

- **Target Tier-B venues:** *Electronic Journal of Combinatorics* (*EJC*) or *Discrete Mathematics* (where Fon-Der-Flaass, Kostochka, and Woodall 1999 appeared).
- **Key referee-facing framing points:**
  1. Theorem 1 holds unconditionally for all $k \ge 1$ and is the first complete, zero-gap, machine-verified asymptotic improvement over the $7/8$ coefficient of Fon-Der-Flaass–Kostochka–Woodall (1999) (strictly improving $\lceil 7k/8 \rceil$ for all $k \ge 1001$, while citing `arXiv:2610.02945v2` fairly as a concurrent unformalized outline claiming $6/7$ for $k \ge 150$).
  2. Theorem 2 establishes a new certified fixed-$r$ upper bound $f(k,8) \le \lfloor 21k/25 \rfloor + 2$ for all $k \ge 1$ with leading coefficient $21/25 = 0.840 < 6/7$ (strictly improving $\lceil 7k/8 \rceil$ for all $k \ge 57$), using only 7 single-mask 5-bin templates.
  3. Every combinatorial step and every certificate leaf is kernel-verified in pure Lean 4 core (no Mathlib, no `native_decide`) and independently re-verified in `< 1 s` by a zero-float Python verifier with zero `assert`-only checks and a negative regression suite.
