# Limitations & Honest Epistemic Boundaries

1. **Erdős Problem #142 (\$10,000) Remains Open:** Nothing in this repository proves or disproves Erdős Problem #142 ($\sum_{n \in A} 1/n = \infty \implies A$ contains arbitrarily long arithmetic progressions).
2. **Integer $r_4(N)$ and Quasipolynomial $r_4(\mathbb{F}_5^n)$ Remain Open:**
   - The best published upper bound on integer $r_4(N)$ remains Green–Tao (2017), $r_4(N) \ll N / (\log N)^c$.
   - The best published finite-field $r_4(\mathbb{F}_5^n)$ upper bound remains Green–Tao (2009/2012), $r_4(\mathbb{F}_5^n) \ll 5^n / n^c$.
   - Our formalization `r4_F5_effective_sublinear` establishes an unconditional, completely self-contained, zero-Mathlib **effective** sublinear bound with an explicit double-exponential dimension threshold $N_0(D)$ (equivalently inverse density $\gg 1 / (\log \log n)^c$); it is weaker asymptotically than Green–Tao's polynomial/power-type decay in $n$ because we avoid rank-regularization / bogolyubov-quadratic-factor cascades in favor of a direct Witt isotropic subspace density increment (which halves dimension at each step).
   - Quasipolynomial $r_4(\mathbb{F}_5^n) \le 5^n \exp(-c n^{c'})$ (breaking the $U^3$ polynomial-in-$1/\delta$ barrier via Leng–Milićević / Kelley–Meka quadratic extensions) remains **OPEN**.
3. **$(\mathbb{Z}/4\mathbb{Z})^n$ Exact Values for $n \ge 4$:**
   - Our theorems establish exact values $r_4(\mathbb{Z}/4\mathbb{Z}) = 3$, $r_4((\mathbb{Z}/4\mathbb{Z})^2) = 10$, $r_4((\mathbb{Z}/4\mathbb{Z})^3) = 36$, pin $128 \le r_4((\mathbb{Z}/4\mathbb{Z})^4) \le 135$, prove strict ceiling breakdown for all $n \ge 4$, prove the universal quadratic fiber cap $(n+1)^2 + 1$ for all $n \ge 1$, and prove strict sub-half-density ($< 2^{2n-1}$) for all $n \ge 8$.
   - The exact value of $r_4((\mathbb{Z}/4\mathbb{Z})^4) \in [128, 135]$, whether density $1/2$ is achievable at $n \in \{5, 6, 7\}$, and the true asymptotic exponential constant $\lim_{n \to \infty} r_4((\mathbb{Z}/4\mathbb{Z})^n)^{1/n} \in [2^{7/4}, 4)$ (note polynomial-method upper bounds exist in the literature via Croot–Lev–Pach / Ellenberg–Gijswijt / Petrov / Dhar–Dvir for related patterns) are not formalized here.
4. **Axiom Footprint:** Most theorems use Lean's standard three axioms `[propext, Classical.choice, Quot.sound]` (`Classical.choice` enters through classical existence extraction on finite sets / subgroups and `decide`/`omega` internals). Zero custom axioms, zero `sorryAx`, and zero `Lean.ofReduceBool`/`Lean.trustCompiler` (`native_decide`) appear anywhere.
5. **Not Peer Reviewed & AI-Assisted:** This repository and accompanying white paper have not undergone external peer review and were produced with AI assistance under direct human mathematical direction, audit, and verification by Alexander Stephen Donahue.

6. **Rank-adaptive residual development:** the combined development packet disproves only the fixed-high-rank-only residual implication and supplies a stronger sufficient rank-adaptive criterion at a tiny explicit tolerance. It does not establish constant spread, polylogarithmic complexity, an all-density iteration, integer transfer or a stronger global 4-AP bound; no new Lean proof or fresh build is claimed by that packet.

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
