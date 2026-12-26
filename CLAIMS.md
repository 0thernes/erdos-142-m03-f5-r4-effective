# Claims & Verification Ledger (`erdos-142-m03-f5-r4-effective` v1.0.0)

Author: Alexander Stephen Donahue (ORCID: `0009-0006-8168-9648`, Independent Researcher, Spokane, WA, USA)  
Status: Research preprint — **not peer reviewed**; AI-assisted under human direction.

## Epistemic Classification Summary

- **Grand Mega-Atlas / Erdős Prize Problems Retired:** **0 / 1** — Erdős Problem #142 (\$10,000 prize), the integer $r_4(N)$ polylog/quasipolynomial wall (Green–Tao 2017), and quasipolynomial $r_4(\mathbb{F}_5^n)$ remain explicitly **OPEN**.
- **Trust Base:** Pure **zero-Mathlib Lean 4.36.0** (`13` sorry-free proof files, `12,504` lines, `581` theorems/lemmas, `527` public theorems, `42` audited crown declarations strictly within `[propext, Classical.choice, Quot.sound]`, `autoImplicit = false`, `warningAsError = true`, `lake env leanchecker --fresh M03Effective` and `Solution` exit 0, AST-audited zero-float Python oracle `scripts/verify_m03.py` with live `sorry` tamper rejection).

## Ledger of Audited Claims

| ID | Epistemic Class | Lean Declaration(s) | Exact Mathematical Scope | Axioms |
|----|-----------------|---------------------|--------------------------|--------|
| **C1** | **E** (Known theorem formalized constructively, zero-Mathlib) | `M03Effective.u3_inverse_f5_unconditional`, `darboux_decomposition_f5`, `symplectic_twirl_bound_f5`, `phase_graph_to_affine_map`, `u3_to_phase_graph_energy` | Quantitative Gowers $U^3(\mathbb{F}_5^n)$ inverse theorem over exact $\mathbb{Z}[\phi]$/$\mathbb{Z}[\zeta_5]$ rings via BSG, 5-line Ruzsa–Freiman in $\mathbb{F}_5^{2n}$, exact Darboux decomposition, and 5-line Darboux–Parseval–Cauchy–Schwarz twirl bound (formalizes Green–Tao 2008 / Samorodnitsky 2007 finite-field framework with explicit polynomial-tower constants, zero Mathlib). | `[propext, Classical.choice, Quot.sound]` |
| **C2** | **E** (Known theorem formalized constructively with explicit closed-form threshold) | `M03Effective.r4_F5_effective_sublinear`, `r4_F5_sublinear_explicit`, `N0_closed_form`, `quadratic_correlation_to_affine_increment`, `exists_isotropic_subspace_f5` | Unconditional effective sublinear upper bound: $\forall D \ge 1,\; \forall n \ge N_0(D),\; \forall A \subseteq \mathbb{F}_5^n,\; \mathrm{FourAPFree}(A) \implies D \cdot |A| < 5^n$, with closed-form double-exponential threshold $N_0(D) = (3D + 8)\cdot 2^{J(D)+1} - 3$. Does NOT claim polylog or quasipolynomial decay (Green–Tao 2012/2017 remains sharper asymptotically). | `[propext, Classical.choice, Quot.sound]` |
| **C3** | **B / E** (Exact algebraic barriers & operator norm) | `QuadPoly.quadric_3_implies_4_closure`, `rank2_shear_interpolation_int`, `quadric_grid_single_vector_factorization`, `orthogonality_codimension_barrier`, `bilinear_schur_operator_norm_f5`, `isotropic_linearization_ceiling` | Exact 3-implies-4 quadric closure, rank-2 shear interpolation, orthogonality codimension barrier, exact cyclotomic bilinear Schur operator norm $|\sum a(x)b(y)\omega(x\cdot My)|^2 \le 5^n |\ker M| \|a\|_2^2 \|b\|_2^2$, and 0-axiom isotropic linearization ceiling. | `[propext, Classical.choice, Quot.sound]` (`isotropic_linearization_ceiling`: `[]`) |
| **C4** | **B / E** (Elementary zero-Fourier identity & $U^{2,r}$ dyadic bridge) | `diffConv_pow_sum_eq_sum_sq`, `spectral_positivity_all_groups_all_j`, `u2r_one_eq_U2Sum`, `u2_le_u2r_dyadic` | 3-line zero-Fourier physical-space sum-of-squares identity proving $\sum_{x \in G} (g \circ g)(x)^j \ge 0$ for every finite abelian group $G$, every integer function $g : G \to \mathbb{Z}$, and every $j \ge 1$ (including all odd $j$), plus exact Leng–Milićević $U^{2,r}$ ($r=1 \leftrightarrow U^2$) and dyadic monotonicity bridge. | `[propext, Classical.choice, Quot.sound]` |
| **C5** | **D** (Forensic refutation of Atlas v66 Trap 10 + true separation) | `b18_trap10_f5_degeneracy`, `b18_f7_affine_inequivalent`, `b18_f7_automorphism_orders` | Refutes the claim that $(0,1,2,4)$ is genuinely non-palindromic / distinct from 4-APs in $\mathbb{F}_5^n$ (proves logical identity `Skew0124FreeF5 n A ↔ FourAPFree n A` via shift $y = x - d$), and establishes the first true prime-field separation in $\mathbb{F}_7$ (`|AffAut({0,1,2,3})| = 2` vs `|AffAut({0,1,2,4})| = 3`). | `[propext, Quot.sound]` (F_5); `[propext, Classical.choice, Quot.sound]` (F_7) |
| **C6** | **B** (New sharp threshold & universal quadratic fiber cap in $(\mathbb{Z}/4\mathbb{Z})^n$) | `z4_proper4APFree_iff_fiber_disjoint`, `r4_z4_universal_upper_bound`, `half_density_missing_diff_hyperplane`, `r4_z4_ceiling_sharp_breakdown_ge4`, `r4_z4_half_density_fibers_quadratic_cap`, `r4_z4_strict_subhalf_ge8`, `r4_z4_1_exact`, `r4_z4_2_exact`, `r4_z4_3_exact`, `r4_z4_4_ge_128`, `z4_supermultiplicative`, `r4_z4_4k_ge_128_pow` | Exact all-$n$ fiber-difference characterization of proper 4-APs in $(\mathbb{Z}/4\mathbb{Z})^n$; universal ceiling $|A| \le 2^{2n-1}+2^{n-1}$ attained at $n=1,2,3$ ($3, 10, 36$) and strictly impossible for ALL $n \ge 4$ via Skew-Tournament Even-Weight Kernel Injection ($2^n - 2 \le 2n \Rightarrow n \le 3$); universal quadratic cap $|\{u : |A_u| \ge 2^{n-1}\}| \le (n+1)^2 + 1$ for ALL $n \ge 1$ via Biorthogonal Rank-1 Matrix Trace Injection (forcing $|A| < 2^{2n-1}$ for all $n \ge 8$); exact half-density 128-pt witness in $(\mathbb{Z}/4\mathbb{Z})^4$ ($128 \le r_4((\mathbb{Z}/4\mathbb{Z})^4) \le 135$, strictly beating $36^{4/3}$ since $128^3 > 36^4$) lifted to $r_4((\mathbb{Z}/4\mathbb{Z})^{4k}) \ge 128^k$. | `[propext, Quot.sound]` (iff); `[propext, Classical.choice, Quot.sound]` (rest) |

## C7 development: rank-adaptive residual and counterexample

[Analytic proof, exact portable controls and independent review](reconstruction/rank-adaptive-residual-development/CLAIMS.md). Fixed-rank-only residual inference fails; the repaired support-sensitive criterion is sufficient under explicitly strengthened probe and small spread hypotheses using pinned existing inverse/Witt statements. No new Lean theorem or fresh replay, no new asymptotic bound, no global M03 or Erdős #142 closure.

## C8 development: constant all-rank spread versus direct residual

[Independent analytic proof and exact controls](reconstruction/constant-spread-direct-residual-development/CLAIMS.md). The direct/fixed-factor residual implication is false even with all-rank constant spread, including relative to a high-rank atom; the intended half count is simultaneously true. Adaptive refinement is not refuted. No global asymptotic or new Lean claim.

## C9 development: adaptive constant-spread finite-field count

[Independent analytic proof and exact controls](reconstruction/constant-spread-adaptive-mixing-development/CLAIMS.md). Actual half-count from one-sided 10% spread with huge explicit adaptive probe budget; relative factor 90757/180000 > 1/2. Existing inverse/Witt dependency only. No polylogarithmic complexity, integer transfer, global bound, OP-13/S4 closure, or new Lean claim.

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
