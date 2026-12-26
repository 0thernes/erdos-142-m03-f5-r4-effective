# `erdos-142-m03-f5-r4-effective` (v1.0.0)

**Effective Quantitative Sublinear Upper Bound for 4-AP-Free Subsets of $\mathbb{F}_5^n$, Exact Bilinear Schur Operator Norm, All-Group Zero-Fourier Spectral Positivity, and Sharp $(\mathbb{Z}/4\mathbb{Z})^n$ Torsion Threshold in Zero-Mathlib Lean 4**

- **Author:** Alexander Stephen Donahue (`0thernes`)
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)
- **Affiliation:** Independent Researcher, Spokane, WA, USA
- **Repository:** <https://github.com/0thernes/erdos-142-m03-f5-r4-effective>
- **License:** Code `Apache-2.0` ([LICENSE](LICENSE)); Manuscript & Docs `CC-BY-4.0` ([LICENSE-DOCS](LICENSE-DOCS))
- **Status:** Research preprint (**not peer reviewed**; AI-assisted under human mathematical direction and audit)

> **Honest Epistemic Boundary:** This repository does **not** solve Erdős Problem #142 (\$10,000), does **not** surpass Green–Tao's (2017) polylogarithmic bound for integer $r_4(N)$ or Green–Tao's (2009/2012) power-type decay for $r_4(\mathbb{F}_5^n)$, and does **not** prove quasipolynomial decay for $r_4(\mathbb{F}_5^n)$. Those grand problems remain explicitly **OPEN**. See [CLAIMS.md](CLAIMS.md) and [LIMITATIONS.md](LIMITATIONS.md).

---

## Executive Summary (4 Crown-Jewel Pillars — Zero Mathlib, Lean 4.36.0)

| Pillar | Target(s) | Core Kernel-Verified Results (`13` proof files, `12,504` lines, `581` theorems/lemmas) |
|---|---|---|
| **Pillar 1** | **M03 / F03** | **Unconditional Effective Quantitative $r_4(\mathbb{F}_5^n)$ & Gowers $U^3(\mathbb{F}_5^n)$ Inverse Theorem:** Exact ordered cyclotomic arithmetic $\mathbb{Z}[\phi]$ & $\mathbb{Z}[\zeta_5]$; Witt / Chevalley–Warning maximal isotropic subspace theorem (`exists_isotropic_subspace_f5` for $2m+1 \le n$); unconditional BSG + 5-line Ruzsa–Freiman in $\mathbb{F}_5^{2n}$; exact Darboux symplectic decomposition + 5-line Darboux–Parseval–Cauchy–Schwarz twirl bound; unconditional quantitative $U^3(\mathbb{F}_5^n)$ inverse theorem (`u3_inverse_f5_unconditional`); full Witt-isotropic density-increment iteration proving `r4_F5_effective_sublinear`: $\forall D \ge 1,\; \forall n \ge N_0(D),\; \forall A \subseteq \mathbb{F}_5^n,\; \mathrm{FourAPFree}(n, A) \implies D \cdot |A| < 5^n$ with closed-form threshold $N_0(D) = (3D+8)\cdot 2^{J(D)+1}-3$. |
| **Pillar 2** | **M03 Barriers** | **Quadric Decoupling, Codimension Barriers & Exact Bilinear Schur Norm:** Exact 3-implies-4 quadric closure (`quadric_3_implies_4_closure`), rank-2 shear interpolation, orthogonality codimension barrier, exact cyclotomic bilinear Schur operator norm (`bilinear_schur_operator_norm_f5`: $\|\sum a(x)b(y)\zeta_5^{x\cdot My}\|^2 \le 5^n |\ker M| \|a\|_2^2 \|b\|_2^2$), and 0-axiom `isotropic_linearization_ceiling`. |
| **Pillar 3** | **M03 / B18** | **Zero-Fourier All-Group All-Degree Spectral Positivity, $U^{2,r}$ Bridge & B18 Trap-10 Catch:** 3-line physical-space identity `diffConv_pow_sum_eq_sum_sq` proving $\sum_{x \in G} (g \circ g)(x)^j \ge 0$ for EVERY finite abelian group $G$, every integer function $g : G \to \mathbb{Z}$, and EVERY exponent $j \ge 1$ (including all odd $j$); exact Leng–Milićević $U^{2,r}$ bridge (`u2r_one_eq_U2Sum`) & dyadic monotonicity (`u2_le_u2r_dyadic`); forensic refutation of Atlas v66 Trap 10 (`b18_trap10_f5_degeneracy`: `(0,1,2,4)`-free $\iff$ 4-AP-free over $\mathbb{F}_5^n$) contrasted with true affine inequivalence in $\mathbb{F}_7$ (`|AffAut| = 2` vs `3`). |
| **Pillar 4** | **M18 Torsion** | **Sharp $(\mathbb{Z}/4\mathbb{Z})^n$ Threshold & Universal Quadratic Half-Density Cap:** Exact all-$n$ fiber-difference characterization (`z4_proper4APFree_iff_fiber_disjoint`); universal half-density ceiling $|A| \le 2^{2n-1}+2^{n-1}$ (`r4_z4_universal_upper_bound`) attained at $n = 1, 2, 3$ ($3, 10, 36$) and **strictly impossible for EVERY $n \ge 4$** (`r4_z4_ceiling_sharp_breakdown_ge4`, proved via Skew-Tournament Even-Weight Kernel Injection $2^n - 2 \le 2n \Rightarrow n \le 3$); universal quadratic cap $|\{u : |A_u| \ge 2^{n-1}\}| \le (n+1)^2 + 1$ for **ALL $n \ge 1$** (`r4_z4_half_density_fibers_quadratic_cap`, via Biorthogonal Rank-1 Matrix Trace Injection), forcing strict sub-half-density $|A| < 2^{2n-1}$ for all $n \ge 8$; exact half-density 128-point witness in $(\mathbb{Z}/4\mathbb{Z})^4$ (`128 ≤ r_4((Z/4Z)^4) ≤ 135`, strictly beating $36^{4/3}$ since $128^3 = 2{,}097{,}152 > 1{,}679{,}616 = 36^4$) + supermultiplicativity $r_4((\mathbb{Z}/4\mathbb{Z})^{4k}) \ge 128^k$. |

---

## Module Architecture (`13` Sorry-Free Lean 4.36.0 Proof Files + `Challenge.lean`)

| File | Lines | Theorems | Role |
|---|---:|---:|---|
| `M03Effective/ZPhiZeta5.lean` | 1,332 | 166 | Exact $\mathbb{Z}[\phi]$ & $\mathbb{Z}[\zeta_5]$, Cauchy–Schwarz, Hölder-4 |
| `M03Effective/F5Vec.lean` | 1,715 | 139 | $\mathbb{F}_5^n$ DFT, Parseval, Fourier inversion, Witt isotropic subspaces |
| `M03Effective/AdditiveCore.lean` | 1,882 | 76 | Unconditional Ruzsa triangle/covering, Petridis, Plünnecke–Ruzsa, BSG |
| `M03Effective/GowersU3F5.lean` | 1,751 | 43 | Gowers $U^2, U^3$, 3-AP/4-AP gvN, weighted $\mathbb{Z}[\zeta_5]$ C–S, phase-graph energy |
| `M03Effective/BSGAndRuzsaFreiman.lean` | 838 | 18 | 5-line Ruzsa–Freiman in $\mathbb{F}_5^{2n}$, subspace section, affine map |
| `M03Effective/DarbouxSymplecticTwirl.lean` | 1,454 | 17 | Exact Darboux decomposition, 5-line symplectic twirl, $U^3(\mathbb{F}_5^n)$ inverse theorem |
| `M03Effective/R4F5Effective.lean` | 471 | 11 | Witt density increment & `r4_F5_effective_sublinear` (`N0_closed_form`) |
| `M03Effective/QuadricDecouplingAndBarriers.lean` | 438 | 11 | Quadric closure, shear, codimension barrier, exact Bilinear Schur norm |
| `M03Effective/KelleyMekaU2rAndB18.lean` | 339 | 12 | Zero-Fourier all-group positivity, $U^{2,r}$ dyadic bridge, B18 $\mathbb{F}_5$/$\mathbb{F}_7$ |
| `M03Effective/Z4TorsionSharpThreshold.lean` | 2,059 | 75 | $(\mathbb{Z}/4\mathbb{Z})^n$ sharp threshold, $(n+1)^2+1$ cap, exact $3,10,36$, $128$-pt $n=4$ |
| `M03Effective.lean` | 103 | 8 | Root aggregator, 4 `NonVacuity` witnesses & 4 `AdversarialTests` |
| `Solution.lean` | 58 | 5 | Zero-sorry Palomar discharge matching `Challenge.lean` |
| `VerifyAxioms.lean` | 64 | — | `#print axioms` audit across 42 exported crown declarations |
| **Total (proof files)** | **12,504** | **581** | **527 public theorems; 0 `sorry`; 0 `native_decide`; 0 Mathlib** |

---

## Independent Verification & Verbatim Axiom Output

Reproduce everything from scratch on any machine with Lean 4.36.0 and Python 3.9+ (see [REPLICATION.md](REPLICATION.md)):

```bash
lake build M03Effective Solution VerifyAxioms
lake env lean -DwarningAsError=true VerifyAxioms.lean
lake env leanchecker --fresh M03Effective
lake env leanchecker --fresh Solution
python3 -I -B scripts/verify_m03.py
```

Verbatim output of `lake env lean -DwarningAsError=true VerifyAxioms.lean` ([audit_artifacts/verify_axioms_output.txt](audit_artifacts/verify_axioms_output.txt)):

```text
'M03Effective.exists_isotropic_subspace_f5' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.fourAPFree_large_U3' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.u3_to_phase_graph_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.phase_graph_to_affine_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.darboux_decomposition_f5' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.symplectic_twirl_bound_f5' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.u3_inverse_f5_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.quadratic_correlation_to_affine_increment' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.r4_F5_effective_sublinear' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.r4_F5_sublinear_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.QuadPoly.quadric_3_implies_4_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.QuadPoly.rank2_shear_interpolation_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.QuadPoly.quadric_grid_single_vector_factorization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'M03Effective.QuadPoly.orthogonality_codimension_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.bilinear_schur_operator_norm_f5' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.isotropic_linearization_ceiling' does not depend on any axioms
'M03Effective.diffConv_pow_sum_eq_sum_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.spectral_positivity_all_groups_all_j' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.u2r_one_eq_U2Sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.u2_le_u2r_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.b18_trap10_f5_degeneracy' depends on axioms: [propext, Quot.sound]
'M03Effective.b18_f7_affine_inequivalent' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.b18_f7_automorphism_orders' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.Z4Threshold.z4_proper4APFree_iff_fiber_disjoint' depends on axioms: [propext, Quot.sound]
'M03Effective.Z4Threshold.r4_z4_universal_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.Z4Threshold.half_density_missing_diff_hyperplane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'M03Effective.Z4Threshold.r4_z4_ceiling_sharp_breakdown_ge4' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.Z4Threshold.r4_z4_half_density_fibers_quadratic_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'M03Effective.Z4Threshold.r4_z4_strict_subhalf_ge8' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.Z4Threshold.r4_z4_1_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.Z4Threshold.r4_z4_2_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.Z4Threshold.r4_z4_3_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.Z4Threshold.r4_z4_4_ge_128' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.Z4Threshold.z4_supermultiplicative' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.Z4Threshold.r4_z4_4k_ge_128_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Challenge.challenge_r4_F5_effective_sublinear' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Challenge.challenge_bilinear_schur_operator_norm_f5' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Challenge.challenge_spectral_positivity_all_groups_all_j' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Challenge.challenge_b18_f5_degeneracy_and_f7_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Challenge.challenge_z4_sharp_threshold_and_quadratic_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.nonvacuity_f5_4ap_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'M03Effective.adversarial_z4_dim4_cannot_hit_136' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Rank-adaptive residual development (analytic; no new Lean)

The [combined independently reviewed proof packet](reconstruction/rank-adaptive-residual-development/README.md) gives an exact hidden-cubic counterexample to fixed-high-rank-only quadratic-spread residual control, and a support-sensitive finite-field repair under strengthened rank-adaptive probes and a very small explicit spread tolerance. This is not a constant-ten-percent spread theorem, a quasipolynomial density iteration, or an integer transfer. OP-13 and S4 remain open. Existing formal results and archived release remain unchanged.

The new development packet uses Python 3.10+ (the original v1.0.0 oracle remains Python 3.9+). Optional exact source-object verification needs the pinned historical commit; CI runs the offline portable replay so shallow checkouts do not require extra history.

## Constant-spread direct obstruction and adaptive finite-field mixing (analytic; no new Lean)

Two separately independently reviewed developments refine the preceding small-tolerance criterion:
- [Constant all-rank spread versus direct residual](reconstruction/constant-spread-direct-residual-development/README.md) proves an all-rank constant-spread counterexample to a direct/fixed-factor U³ residual implication. The actual half-relative count simultaneously holds, and an adaptive factor may record the modulation.
- [Constant-spread adaptive mixing](reconstruction/constant-spread-adaptive-mixing-development/README.md) proves an actual relative half-count at one-sided 10% spread over F5 with an explicit very large quadratic/affine probe budget, using the pinned existing inverse theorem. The nonempty high-rank baseline factor is 90757/180000 > 1/2. This does not yield useful polylogarithmic complexity, a new asymptotic r4 bound, integer transfer, or OP-13/S4 closure.

These are additive analytic developments, not a new release or a change to the frozen formalization. Portable exact checks and optional public dependency-byte validation are in the packets; no new Lean declarations or kernel receipt are claimed.

## Affine Fourier-tail and polynomial inverse development (analytic; no new Lean)

- [Affine-spread Fourier-tail gate](reconstruction/affine-spread-u2-tail-development/README.md): with additional top-s affine probes and rank hypotheses, sufficient inverse argument changes from inverse-density exponent 24 to 20 (44/144 tolerances).
- [Polynomial inverse budget](reconstruction/pfr-polynomial-inverse-budget-development/README.md): adapts the existing source graph/BSG/twirl chain using bounded-torsion PFR (Gowers--Green--Manners--Tao, arXiv:2404.02244v2). Squared loss 2^(30+870c) M^(21+600c), c existential; sufficient polynomial inverse-density complexity at fixed baseline depth, exponential baseline-depth dependence.
- [Separate telescope refinement](reconstruction/affine-u2-telescope-refinement-development/README.md): 42/111 sufficient constants, same inverse exponent and all other hypotheses; not substituted into the previous PFR proof.

All are independently mathematically reviewed with portable finite controls. No new Lean theorem, polylogarithmic density iteration, integer transfer, asymptotic r4 improvement, or global Erdős #142 closure. Frozen v1.0.0 release unchanged.

## Diagonal Kelley–Meka pair-fiber integrability barrier (analytic)

The [independently reviewed proof and replay](reconstruction/diagonal-kelley-integrability-barrier-development/README.md) isolate a synthetic pair-family obstruction: even perfect diagonal exclusion, reversal, all bounded-complexity affine/quadratic cell spread and arbitrarily small ordinary higher moments at any predetermined finite budget do not encode actual pair intersections. A mixed-direction cubic density identity proves the family cannot integrate into a single set. This refutes the stated fiberwise inference only, not actual M03 mixing; no 4AP-free construction, polylogarithmic density iteration, new asymptotic bound, Lean theorem or release.

## Mixed-triangle saturation and pair-fiber stability (analytic)

The [independently reviewed stability theorem](reconstruction/mixed-triangle-stability-development/README.md) gives a sufficient quantitative repair of a symmetric binary pair kernel to a single clique from near-maximal closed mixed triangle density (edit <=28 delta p, proper four-progression diagonal transfer <=56 delta p). Near-maximal mixed wedge with small failed-transitivity incidence suffices; wedge alone does not. No derivation of that premise from quadratic spread, progression exclusion or an inverse theorem is given, and no AP-free guarantee at positive deficit, global bound, Lean theorem or release is claimed.

## F5 affine-plane supersaturation (analytic and exact finite census)

The [independently reviewed plane proof and replay](reconstruction/f5-plane-supersaturation-development/README.md) certify r4(F5²)=11, an explicit 11-point witness, and all 26 occupancy minima and optimizer counts by two complete 2^25 census algorithms. A convex interpolation φ transfers via uniformly random affine 2-planes to the proper ambient density lower bound (1−5^−n)φ(25α)/150, n≥2. Combined with the separate mixed-triangle stability theorem, the exact p=1/5 and zero proper diagonal kernel premise yields δ>=1/11788. These are finite-density results, not arbitrary low-density, relative high-rank or asymptotic M03 bounds. No new Lean, integer transfer, release or priority claim.

## High-rank quadratic-plane relative terminal (analytic)

The [independently reviewed proof and portable replay](reconstruction/quadratic-plane-terminal-development/README.md) establish a general relative convex plane occupancy bound on an actual F5 quadratic atom. For d=d1+d2, s=2d1+5d2, independent leading linears, nonzero quadratic combinations of polar rank >=2(d+2s+8), and n>=s+6, relative density >=221/500 gives a strict proper 4AP count > (17624727886766/447035980224609375) 5^(-d-s). Shared-origin two-plane variance, dependent direction correction and upper ambient line multiplicity are explicit. A terminal criterion only, not a sparse density increment, polylogarithmic iteration, global bound, integer transfer or new Lean/release. Earlier plane source packets unchanged; M04 prior manifests metadata only.


## Three-space incidence and uniform flat terminal (analytic development)

- [F5³ finite incidence and convex supersaturation](reconstruction/f5-three-space-incidence-development/README.md): independently reviewed 42 ≤ r4(F5³) ≤ 48, exact 42-point witness, 17 exact rational lower-bound duals for occupancies49–65. Convex all-dimensional 3-flat minorant and mixed triangle deficit179/412580 at p=1/5, zero proper diagonal, n≥3. Not exact three-space minima, no global asymptotic or priority.
- [Uniform finite-flat terminal bridge](reconstruction/uniform-flat-terminal-bridge-development/README.md): arbitrary flat dimension and certified convex occupancy minorants under joint polar bias for EVERY nonzero same-degree coefficient vector. Exact Gaussian multiplicity and relative covariance. The independently reviewed finite caps F5³≤48 and F7³≤144 give relative thresholds193/500 and211/500 under their larger explicit rank/dimension budgets. The public paper includes the independent quantifier clarification; earlier plane results remain valid at their own budgets. No sparse-data inverse, polylogarithmic iteration, integer transfer, global or new Lean claim.

The new packets are separately independently reviewed; optional complete zeta, recursion and independent Gray enumeration uses C++20 and no solver or protected source. Exact integer dual checks and fixed witness verification are portable. Previous development packets and frozen v1.0.0 unchanged.

## Arrowhead quadratic flat-star rank reserve (analytic)

The [independently reviewed arrowhead proof and tunable terminal](reconstruction/arrowhead-quadratic-flat-rank-development/README.md) replaces the coarse joint-rank error budget for two shared-origin q-flat stars. Write u=q(q+3)/2 and s=q d1+u d2. For d2>=1, R>=2((1+2q)d1+(1+u)d2+k)+1 gives simultaneous coefficient-array errors <5^(-k), from exact rank-R exception counts and rank>=2R for all other quadratic characters. At k=8 this saves 2u d2−1 relative to the old naive reserve. Pure linear case exact. General relative convex counts and a verified finite cap b yield positive proper AP mean >eta 5^(-d-s)/(5^q−1) at relative density >=b/5^q+eta with stated dimension slack. These are actual conditional terminals after rank is supplied, not a sparse increment, arbitrary inverse-output rank, global bound, integer transfer or new Lean/release. Previous plane and three-space proof packets unchanged.

## Sparse near-clique diagonal barrier (synthetic counterfamily)

The [independently reviewed sparse near-clique proof](reconstruction/sparse-near-clique-diagonal-barrier-development/README.md) constructs nonintegrable symmetric binary pair kernels with exact proper diagonal avoidance, bounded-complexity all-rank spread and small ordinary directional autocorrelation discrepancy. For pair density p, the mixed triangle deficit is between p and 17p while the unique nearest clique requires between 2p^2 and 7p^2 edits, and that actual clique has proper progression mean at least 2p^2/3. Thus deficit of order p does not imply o(p^2) repair even with the stated tests. This is a synthetic kernel obstruction, not an actual integrable pair-family or M03 mixing counterexample, sparse density increment, unconditional global bound, or new Lean result.
