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
