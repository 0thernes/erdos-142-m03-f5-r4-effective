# Replication & Clean-Machine Verification Guide

## Prerequisites
- **Lean 4.36.0** via `elan` (automatically selected by `lean-toolchain`: `leanprover/lean4:v4.36.0`). Zero Mathlib download or cache required!
- **Python 3.9+** (standard library only; zero third-party packages).
- Optional (to recompile PDF from LaTeX source): **Tectonic** (`0.17.0+`) or TeX Live (`pdflatex` + `bibtex`).

## Complete One-Line Clean Verification

### Linux / macOS
```bash
lake build M03Effective Solution VerifyAxioms && \
lake env lean -DwarningAsError=true VerifyAxioms.lean && \
lake env leanchecker --fresh M03Effective && \
lake env leanchecker --fresh Solution && \
python3 -I -B scripts/verify_m03.py && \
sha256sum --strict -c CHECKSUMS.sha256
```

### Windows (PowerShell)
```powershell
lake build M03Effective Solution VerifyAxioms
lake env lean -DwarningAsError=true VerifyAxioms.lean
lake env leanchecker --fresh M03Effective
lake env leanchecker --fresh Solution
python scripts/verify_m03.py
```

## Expected Output
- `lake build M03Effective Solution VerifyAxioms`: exits `0` with `0` warnings (`warningAsError = true`, `autoImplicit = false`).
- `VerifyAxioms.lean`: prints all 42 exported theorems strictly within `[propext, Classical.choice, Quot.sound]`, matching `audit_artifacts/verify_axioms_output.txt` byte-for-byte.
- `leanchecker --fresh M03Effective` and `leanchecker --fresh Solution`: exit `0` silently.
- `scripts/verify_m03.py`: prints `[PASS]` for all 7 checks (AST zero-float audit, static Lean hygiene, axiom dump check, Pillars 1–4 exact arithmetic oracles, and live Lean kernel `sorry` tamper rejection) and exits `0`.

## Recompiling the AMS-LaTeX White Paper
```bash
cd paper
tectonic -X compile main.tex --outdir build --keep-intermediates
```

## Affine Fourier-tail and polynomial inverse development (analytic; no new Lean)

- [Affine-spread Fourier-tail gate](reconstruction/affine-spread-u2-tail-development/README.md): with additional top-s affine probes and rank hypotheses, sufficient inverse argument changes from inverse-density exponent 24 to 20 (44/144 tolerances).
- [Polynomial inverse budget](reconstruction/pfr-polynomial-inverse-budget-development/README.md): adapts the existing source graph/BSG/twirl chain using bounded-torsion PFR (Gowers--Green--Manners--Tao, arXiv:2404.02244v2). Squared loss 2^(30+870c) M^(21+600c), c existential; sufficient polynomial inverse-density complexity at fixed baseline depth, exponential baseline-depth dependence.
- [Separate telescope refinement](reconstruction/affine-u2-telescope-refinement-development/README.md): 42/111 sufficient constants, same inverse exponent and all other hypotheses; not substituted into the previous PFR proof.

All are independently mathematically reviewed with portable finite controls. No new Lean theorem, polylogarithmic density iteration, integer transfer, asymptotic r4 improvement, or global Erdős #142 closure. Frozen v1.0.0 release unchanged.


## Three-space incidence and uniform flat terminal (analytic development)

- [F5³ finite incidence and convex supersaturation](reconstruction/f5-three-space-incidence-development/README.md): independently reviewed 42 ≤ r4(F5³) ≤ 48, exact 42-point witness, 17 exact rational lower-bound duals for occupancies49–65. Convex all-dimensional 3-flat minorant and mixed triangle deficit179/412580 at p=1/5, zero proper diagonal, n≥3. Not exact three-space minima, no global asymptotic or priority.
- [Uniform finite-flat terminal bridge](reconstruction/uniform-flat-terminal-bridge-development/README.md): arbitrary flat dimension and certified convex occupancy minorants under joint polar bias for EVERY nonzero same-degree coefficient vector. Exact Gaussian multiplicity and relative covariance. The independently reviewed finite caps F5³≤48 and F7³≤144 give relative thresholds193/500 and211/500 under their larger explicit rank/dimension budgets. The public paper includes the independent quantifier clarification; earlier plane results remain valid at their own budgets. No sparse-data inverse, polylogarithmic iteration, integer transfer, global or new Lean claim.

The new packets are separately independently reviewed; optional complete zeta, recursion and independent Gray enumeration uses C++20 and no solver or protected source. Exact integer dual checks and fixed witness verification are portable. Previous development packets and frozen v1.0.0 unchanged.
