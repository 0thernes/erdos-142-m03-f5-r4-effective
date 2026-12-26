# Changelog

## Unreleased development - 2026-12-26

- Added independently reviewed synthetic sparse near-clique diagonal counterfamily; no actual M03 counterexample, new global bound, Lean or release.

## Unreleased development - 2026-12-26

- Added independently reviewed arrowhead rank-sensitive Fourier reserve and tunable high-rank flat terminal. No sparse iteration, new global bound, Lean or release.

## Additional finite 3-space and uniform-flat analytical development - 2026-12-26

- Added independently reviewed scoped F5³ incidence, convex supersaturation and uniform relative flat terminal bridge. No new Lean declarations or release.

## Unreleased development - 2026-12-26

- Added independently reviewed relative high-rank quadratic affine-plane terminal at density 221/500, exact portable arithmetic and incidence controls; not a sparse increment or new global bound/Lean.

## Unreleased development - 2026-12-26

- Added independently reviewed F5 affine-plane supersaturation and conditional finite-density mixed-triangle deficit floor, with two complete census sources and exact portable replays. No new Lean/global asymptotic claim.

## Unreleased development - 2026-12-26

- Added independently reviewed mixed-triangle saturation and pair-fiber stability criterion, with exact portable tests. No inference of premise from spread, no new Lean or global bound.

## Unreleased development - 2026-12-26

- Added independently reviewed diagonal Kelley--Meka synthetic pair-family integrability obstruction. No new Lean, actual M03 mixing counterexample, global bound or release.

## Additional analytic development - 2026-12-26

- Added independently reviewed affine Fourier-tail, PFR polynomial inverse budget and separate 42/111 constants. No new formal theorem or release.

## Unreleased development — 2026-12-26

- Added separate all-rank constant-spread direct-residual obstruction and adaptive finite-field half-count at 10% spread with large explicit probe budget. Independently mathematically reviewed; exact portable controls. No change to frozen Lean proofs, release, or global asymptotic status.

## [1.0.0] - 2026-12-23

### Added
- **Pillar 1 (Targets M03 & F03):** Complete zero-Mathlib Lean 4.36.0 quantitative Gowers $U^3(\mathbb{F}_5^n)$ inverse theorem (`u3_inverse_f5_unconditional`) via exact $\mathbb{Z}[\phi]$/$\mathbb{Z}[\zeta_5]$ cyclotomic arithmetic, Witt/Chevalley–Warning maximal isotropic subspaces (`exists_isotropic_subspace_f5`), Balog–Szemerédi–Gowers + 5-line Ruzsa–Freiman in $\mathbb{F}_5^{2n}$, exact Darboux symplectic decomposition + 5-line Darboux–Parseval–Cauchy–Schwarz symplectic twirl bound, and full density-increment iteration yielding the unconditional effective sublinear upper bound `r4_F5_effective_sublinear` (`∀ D ≥ 1, ∀ n ≥ N0 D, ∀ A, FourAPFree n A → D * card5 n A < 5^n`).
- **Pillar 2 (Target M03 Structural Barriers):** Quadric 3-implies-4 closure, rank-2 shear interpolation, orthogonality codimension barrier, exact cyclotomic bilinear Schur operator norm `bilinear_schur_operator_norm_f5` (`|∑ a(x)b(y)ω(x·My)|^2 ≤ 5^n · |ker M| · ‖a‖_2^2 ‖b‖_2^2`), and 0-axiom `isotropic_linearization_ceiling`.
- **Pillar 3 (Target M03 / B18):** 3-line zero-Fourier physical-space identity `diffConv_pow_sum_eq_sum_sq` proving `∑_x (g ∘ g)(x)^j ≥ 0` for all finite abelian groups and all exponents `j ≥ 1` (including odd `j`), Leng–Milićević $U^{2,r}$ dyadic bridge (`u2r_one_eq_U2Sum`, `u2_le_u2r_dyadic`), and B18 Trap-10 refutation (`b18_trap10_f5_degeneracy` proving `(0,1,2,4)`-free `↔` `FourAPFree` over $\mathbb{F}_5^n$, contrasted with genuine affine inequivalence and `|AffAut| = 2 vs 3` over $\mathbb{F}_7$).
- **Pillar 4 (Target M18 — $(\mathbb{Z}/4\mathbb{Z})^n$ Sharp Threshold):** Exact all-$n$ fiber-difference characterization, universal half-density ceiling `|A| ≤ 2^(2n-1) + 2^(n-1)`, half-density missing-difference hyperplane lemma, exact attainment at $n \in \{1, 2, 3\}$ (`3, 10, 36`), strict breakdown `< 2^(2n-1) + 2^(n-1)` for ALL $n \ge 4$ via Skew-Tournament Even-Weight Kernel Injection (`2^n - 2 ≤ 2n ⇒ n ≤ 3`), universal quadratic cap `(n+1)^2 + 1` on half-density fibers for ALL $n \ge 1$ via Biorthogonal Rank-1 Matrix Trace Injection (+ strict sub-half-density for ALL $n \ge 8$), exact half-density 128-point witness in $(\mathbb{Z}/4\mathbb{Z})^4$ (`128 ≤ r_4((Z/4Z)^4) ≤ 135`, beating $36^{4/3}$ since $128^3 > 36^4$), and supermultiplicativity `r_4((Z/4Z)^(4k)) ≥ 128^k`.
- **Verification & Publication Suite:** Palomar `Challenge.lean`/`Solution.lean`/`comparator.json`, `VerifyAxioms.lean` (42/42 strictly in `[propext, Classical.choice, Quot.sound]`), `leanchecker --fresh`, AST-audited zero-float Python oracle `scripts/verify_m03.py` with live `sorry` tamper rejection, Ubuntu GitHub Actions CI, and AMS-LaTeX white paper + frozen PDF + clean-room arXiv tarball.
