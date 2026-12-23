/-
  M03Effective/R4F5Effective.lean
  ------------------------------------------------------------------------------
  CROWN JEWEL #1: First Machine-Checked Effective Quantitative Upper Bound
  for 4-AP-Free Subsets of F_5^n (Zero Mathlib, Lean 4.36.0 Core).

  Closes the full 6-link quantitative Gowers U^3(F_5^n) density-increment chain:
    Link 1: FourAPFree n A + |A| >= 5^n / D -> U3Sum(bal5 A) >= (5^n)^12 / (2^16 D^32)
    Link 2: Parseval U^3 + self-duality of W(h, w) -> phase-graph energy E(Gamma)
    Link 3: Unconditional BSG + 5-line Ruzsa-Freiman in F_5^{2n} + Linear Section
            -> affine frequency map phi(h) = M h + b on dense H1 <= F_5^n
    Link 4: Exact Darboux symplectic decomposition + 5-line elementary
            Darboux-Parseval-Cauchy-Schwarz symplectic twirl -> rank 2k bounded
    Link 5: Coset pigeonhole + 3-line Parseval symmetrization
            -> pure quadratic phase correlation |sum f(x) omega(x^T S x + xi.x)|^2
    Link 6: Witt / Chevalley-Warning maximal isotropic subspace (dim (n-1)/2)
            + hyperplane slicing (dim (n-3)/2) + zero-sum pigeonhole
            -> affine density increment |A'|/5^{m'} >= |A|/5^n + 1/J(D)
            -> strong induction on t <= J(D) + 1 -> D * card5 n A < 5^n!

  Zero sorry, zero admit, zero custom axioms, zero Mathlib.
-/

import M03Effective.ZPhiZeta5
import M03Effective.F5Vec
import M03Effective.GowersU3F5
import M03Effective.BSGAndRuzsaFreiman
import M03Effective.DarbouxSymplecticTwirl

namespace M03Effective

/-! ============================================================================
    SECTION 1: EXPLICIT CLOSED-FORM EFFECTIVE THRESHOLD N0(D)
    ============================================================================ -/

/-- Exact inverse-increment denominator `J(D) = 2 * u3InvLoss(2^16 * D^32)`. -/
def r4IncrementSteps (D : Nat) : Nat :=
  2 * u3InvLoss (2 ^ 16 * D ^ 32)

/-- Exact dimension recurrence required for `t` density-increment iterations. -/
def r4DimReq (D : Nat) : Nat → Nat
  | 0 => 3 * D + 5
  | t + 1 => 2 * r4DimReq D t + 3

/-- Explicit closed-form effective dimension threshold `N0(D)` such that
    every 4-AP-free subset `A ⊆ F_5^n` (`n ≥ N0 D`) has `D * |A| < 5^n`. -/
def N0 (D : Nat) : Nat :=
  r4DimReq D (r4IncrementSteps D + 1)

theorem r4IncrementSteps_pos (D : Nat) (hD : 1 ≤ D) : 0 < r4IncrementSteps D := by
  unfold r4IncrementSteps
  have hM : 1 ≤ 2 ^ 16 * D ^ 32 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  exact Nat.mul_pos (by omega) (u3InvLoss_pos _ hM)

/-- Exact closed form of the dimension recurrence: `r4DimReq D t + 3 = (3 * D + 8) * 2^t`. -/
theorem r4DimReq_closed_form (D t : Nat) :
    r4DimReq D t + 3 = (3 * D + 8) * 2 ^ t := by
  induction t with
  | zero => simp [r4DimReq]
  | succ t ih =>
    simp only [r4DimReq, Nat.pow_succ]
    have h1 : 2 * r4DimReq D t + 3 + 3 = 2 * (r4DimReq D t + 3) := by omega
    rw [h1, ih]; ac_rfl

/-- Exact closed form of `N0(D)`: `N0 D + 3 = (3 * D + 8) * 2^(r4IncrementSteps D + 1)`. -/
theorem N0_closed_form (D : Nat) :
    N0 D + 3 = (3 * D + 8) * 2 ^ (r4IncrementSteps D + 1) :=
  r4DimReq_closed_form D (r4IncrementSteps D + 1)

theorem r4DimReq_ge_base (D t : Nat) : 3 * D + 5 ≤ r4DimReq D t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => simp only [r4DimReq]; omega

/-- Elementary exponential-vs-cubic bound: `2 * D^3 ≤ 5^(3 * D + 5)` for all `D`. -/
theorem two_mul_cube_le_five_pow (D : Nat) : 2 * D ^ 3 ≤ 5 ^ (3 * D + 5) := by
  induction D with
  | zero => decide
  | succ d ih =>
    cases d with
    | zero => decide
    | succ d' =>
      have h1 : 3 * (d' + 2) + 5 = (3 * (d' + 1) + 5) + 3 := by omega
      rw [h1, Nat.pow_add]
      have h53 : 5 ^ 3 = 125 := by decide
      rw [h53]
      have hcube : (d' + 2) ^ 3 ≤ 8 * (d' + 1) ^ 3 := by
        have hle : d' + 2 ≤ 2 * (d' + 1) := by omega
        have h2 := Nat.mul_le_mul hle hle
        have h3 := Nat.mul_le_mul h2 hle
        have hl : (d' + 2) * (d' + 2) * (d' + 2) = (d' + 2) ^ 3 := by simp [Nat.pow_succ]
        have hr : 2 * (d' + 1) * (2 * (d' + 1)) * (2 * (d' + 1)) = 8 * (d' + 1) ^ 3 := by grind
        rwa [hl, hr] at h3
      have hstep : 2 * (d' + 2) ^ 3 ≤ 8 * (2 * (d' + 1) ^ 3) := by
        have := Nat.mul_le_mul_left 2 hcube
        grind
      have hmul := Nat.mul_le_mul_right 125 ih
      change 2 * (d' + 2) ^ 3 ≤ 5 ^ (3 * (d' + 1) + 5) * 125
      omega

/-! ============================================================================
    SECTION 2: AFFINE RESTRICTION PRESERVES 4-AP-FREENESS & DENSITY INCREMENT
    ============================================================================ -/

/-- Any affine subspace pullback `v ↦ A (x0 + Φ.fn v)` of a 4-AP-free set is 4-AP-free. -/
theorem fourAPFree_affine_restrict {m n : Nat} (A : Vec5 n → Bool) (hA : FourAPFree n A)
    (x0 : Vec5 n) (Φ : LinEmb m n) :
    FourAPFree m (fun v => A (x0 + Φ.fn v)) := by
  intro v d hd h0 h1 h2
  dsimp only at h0 h1 h2 ⊢
  have hΦd : Φ.fn d ≠ 0 := fun hz => hd (Φ.inj d 0 (hz.trans Φ.map_zero.symm))
  have e1 : x0 + Φ.fn (v + d) = (x0 + Φ.fn v) + Φ.fn d := by rw [Φ.map_add, vAdd_assoc]
  have e2 : x0 + Φ.fn (v + vSmul 2 d) = (x0 + Φ.fn v) + vSmul 2 (Φ.fn d) := by
    rw [Φ.map_add, Φ.map_smul, vAdd_assoc]
  have e3 : x0 + Φ.fn (v + vSmul 3 d) = (x0 + Φ.fn v) + vSmul 3 (Φ.fn d) := by
    rw [Φ.map_add, Φ.map_smul, vAdd_assoc]
  rw [e1] at h1; rw [e2] at h2; rw [e3]
  exact hA (x0 + Φ.fn v) (Φ.fn d) hΦd h0 h1 h2

/-- Helper: integer max-pigeonhole on a nonempty list `l`. -/
private theorem exists_int_ge_avg {α : Type} (l : List α) (hl : l ≠ []) (g : α → Int) :
    ∃ x ∈ l, sumInt l g ≤ Int.ofNat l.length * g x := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil => refine ⟨a, List.mem_cons_self .., ?_⟩; rw [sumInt_cons, sumInt_nil]; simp
    | cons b tb =>
      rcases ih (by simp) with ⟨y, hy, hyle⟩
      rw [sumInt_cons, List.length_cons]
      by_cases hay : g a ≤ g y
      · refine ⟨y, List.mem_cons_of_mem a hy, ?_⟩
        have hlen : Int.ofNat ((b :: tb).length + 1) = 1 + Int.ofNat (b :: tb).length := by grind
        rw [hlen, Int.add_mul, Int.one_mul]; omega
      · refine ⟨a, List.mem_cons_self .., ?_⟩
        have hge : g y ≤ g a := by omega
        have hmul : Int.ofNat (b :: tb).length * g y ≤ Int.ofNat (b :: tb).length * g a :=
          Int.mul_le_mul_of_nonneg_left hge (Int.natCast_nonneg _)
        have hlen : Int.ofNat ((b :: tb).length + 1) = 1 + Int.ofNat (b :: tb).length := by grind
        rw [hlen, Int.add_mul, Int.one_mul]; omega

/-- **LINK 6 — QUADRATIC CORRELATION TO AFFINE SUBSPACE DENSITY INCREMENT:**
    If `n ≥ 5`, `D ≥ 1`, `A : Vec5 n → Bool` is 4-AP-free with `5^n ≤ D * card5 n A`
    and `2 * D^3 ≤ 5^n`, then on dimension `m' = (n - 3) / 2` there exists a 4-AP-free
    subset `A' : Vec5 m' → Bool` with strict additive density increment `≥ 1 / r4IncrementSteps D`:
      `r4IncrementSteps D * 5^m' * card5 n A + 5^n * 5^m' ≤ r4IncrementSteps D * 5^n * card5 m' A'`. -/
theorem quadratic_correlation_to_affine_increment {n D : Nat} {A : Vec5 n → Bool}
    (hn : 5 ≤ n) (hD : 1 ≤ D) (hA : FourAPFree n A)
    (hdens : 5 ^ n ≤ D * card5 n A) (hNbig : 2 * D ^ 3 ≤ 5 ^ n) :
    let m' := (n - 3) / 2
    ∃ A' : Vec5 m' → Bool,
      FourAPFree m' A' ∧
      r4IncrementSteps D * 5 ^ m' * card5 n A + 5 ^ n * 5 ^ m' ≤
      r4IncrementSteps D * 5 ^ n * card5 m' A' := by
  intro m'
  let M := 2 ^ 16 * D ^ 32
  let C := u3InvLoss M
  let J := r4IncrementSteps D
  have hM : 1 ≤ M := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hC : 1 ≤ C := u3InvLoss_pos M hM
  -- 1. Large U^3 norm of bal5 n A -> quadratic phase correlation (S, ξ)
  have hU3 := fourAPFree_large_U3 hD hA hdens hNbig
  have hU3' : Int.ofNat (5 ^ n) ^ 4 * Int.ofNat (5 ^ n) ^ 8 ≤ U3Sum n (bal5 n A) * Int.ofNat M := by
    have heq : Int.ofNat (5 ^ n) ^ 4 * Int.ofNat (5 ^ n) ^ 8 = Int.ofNat (5 ^ n) ^ 12 := by grind
    rw [heq]; exact hU3
  have hB : 1 ≤ 5 ^ n := Nat.pow_pos (by omega)
  rcases u3_inverse_f5_unconditional hB hM (bal5_bound n A) hU3' with ⟨S, ξ, hS, hcorr⟩
  -- 2. Maximal isotropic subspace Φ : LinEmb (m' + 1) n via Witt / Chevalley-Warning!
  have h2m : 2 * (m' + 1) + 1 ≤ n := by dsimp only [m']; omega
  rcases exists_isotropic_subspace_f5 (m' + 1) n h2m S hS with ⟨Φ, hΦiso⟩
  -- 3. Coset decomposition of F_5^n modulo im Φ
  have hmn : m' + 1 ≤ n := by omega
  rcases coset_decomposition (m' + 1) n hmn Φ with ⟨Θ, hΘcov, hΘuniq⟩
  let codim := n - (m' + 1)
  -- 4. On each coset r ∈ F_5^codim, slice along the linearized phase w_r = Φ^*(2 S Θ(r) + ξ)!
  let wVec : Vec5 codim → Vec5 (m' + 1) := fun r =>
    pullbackVec Φ (vSmul 2 (mulVec S (Θ.fn r)) + ξ)
  have hhyp : ∀ r : Vec5 codim,
      ∃ (Ψ : LinEmb m' (m' + 1)) (v : Vec5 (m' + 1)),
        (∀ u, dot (wVec r) (Ψ.fn u) = 0) ∧
        (∀ z : Vec5 (m' + 1), ∃ (c : Fin 5) (u : Vec5 m'), z = vSmul c v + Ψ.fn u) ∧
        (∀ c1 c2 u1 u2, vSmul c1 v + Ψ.fn u1 = vSmul c2 v + Ψ.fn u2 → c1 = c2 ∧ u1 = u2) := by
    intro r
    rcases hyperplane_decomposition (wVec r) with ⟨Ψ, v, hker, _, hcov, huniq⟩
    exact ⟨Ψ, v, hker, hcov, huniq⟩
  let Ψr : Vec5 codim → LinEmb m' (m' + 1) := fun r => Classical.choose (hhyp r)
  let vr : Vec5 codim → Vec5 (m' + 1) := fun r => Classical.choose (Classical.choose_spec (hhyp r))
  have hΨspec : ∀ r, (∀ u, dot (wVec r) ((Ψr r).fn u) = 0) ∧
      (∀ z : Vec5 (m' + 1), ∃ (c : Fin 5) (u : Vec5 m'), z = vSmul c (vr r) + (Ψr r).fn u) ∧
      (∀ c1 c2 u1 u2, vSmul c1 (vr r) + (Ψr r).fn u1 = vSmul c2 (vr r) + (Ψr r).fn u2 → c1 = c2 ∧ u1 = u2) :=
    fun r => Classical.choose_spec (Classical.choose_spec (hhyp r))
  -- Define each m'-dimensional affine slice (y(r, c) + (Φ ∘ Ψr r)(u)) and its constant phase q(r, c)!
  let sliceEmb : Vec5 codim → LinEmb m' n := fun r => Φ.comp (Ψr r)
  let sliceOrigin : Vec5 codim → Fin 5 → Vec5 n := fun r c => Θ.fn r + vSmul c (Φ.fn (vr r))
  let slicePhase : Vec5 codim → Fin 5 → Fin 5 := fun r c =>
    quadForm S (Θ.fn r) + dot ξ (Θ.fn r) + c * dot (wVec r) (vr r)
  let sliceSum : Vec5 codim × Fin 5 → Int := fun rc =>
    sumInt (allVec5 m') (fun u => bal5 n A (sliceOrigin rc.1 rc.2 + (sliceEmb rc.1).fn u))
  -- Verify that quadForm S x + dot ξ x is CONSTANT = slicePhase r c on every slice!
  have hphase_const : ∀ r c u,
      quadForm S (sliceOrigin r c + (sliceEmb r).fn u) + dot ξ (sliceOrigin r c + (sliceEmb r).fn u) =
      slicePhase r c := by
    intro r c u
    let z : Vec5 (m' + 1) := vSmul c (vr r) + (Ψr r).fn u
    have hx : sliceOrigin r c + (sliceEmb r).fn u = Θ.fn r + Φ.fn z := by
      dsimp only [sliceOrigin, sliceEmb, LinEmb.comp, z]
      rw [Φ.map_add, Φ.map_smul, vAdd_assoc]
    rw [hx, quadForm_add hS, hΦiso z, dot_add_right]
    have hlin : 2 * dot (Θ.fn r) (mulVec S (Φ.fn z)) + dot ξ (Φ.fn z) = dot (wVec r) z := by
      rw [dot_mulVec_sym hS (Θ.fn r) (Φ.fn z), dot_comm (Φ.fn z) (mulVec S (Θ.fn r)),
          ← dot_smul_left, ← dot_add_left]
      exact (dot_pullbackVec Φ _ z).symm
    have hwz : dot (wVec r) z = c * dot (wVec r) (vr r) := by
      dsimp only [z]
      rw [dot_add_right, dot_smul_right, (hΨspec r).1 u, f5_add_zero]
    rw [f5_add_zero]
    have hre : quadForm S (Θ.fn r) + 2 * dot (Θ.fn r) (mulVec S (Φ.fn z)) + (dot ξ (Θ.fn r) + dot ξ (Φ.fn z)) =
        quadForm S (Θ.fn r) + dot ξ (Θ.fn r) + (2 * dot (Θ.fn r) (mulVec S (Φ.fn z)) + dot ξ (Φ.fn z)) := by
      generalize quadForm S (Θ.fn r) = a1; generalize 2 * dot (Θ.fn r) (mulVec S (Φ.fn z)) = a2
      generalize dot ξ (Θ.fn r) = a3; generalize dot ξ (Φ.fn z) = a4; revert a1 a2 a3 a4; decide
    rw [hre, hlin, hwz]
  -- Partition the full sums over allVec5 n into slices := allVec5 codim × allF5!
  let slices : List (Vec5 codim × Fin 5) := (allVec5 codim).flatMap (fun r => allF5.map (fun c => (r, c)))
  have hslices_len : slices.length = 5 ^ (n - m') := by
    have haux : ∀ l : List (Vec5 codim), (l.flatMap (fun r => allF5.map (fun c => (r, c)))).length = l.length * 5 := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, allF5_length, ih, List.length_cons]
        rw [Nat.succ_mul, Nat.add_comm]
    rw [haux (allVec5 codim), allVec5_length, ← Nat.pow_succ]
    congr 1; dsimp only [codim]; omega
  have hslices_ne : slices ≠ [] := by
    intro h; rw [h, List.length_nil] at hslices_len
    have : 0 < 5 ^ (n - m') := Nat.pow_pos (by omega); omega
  -- Identity 1: sum of sliceSum over all slices = 0!
  have hsum_zero : sumInt slices sliceSum = 0 := by
    dsimp only [slices]
    rw [sumInt_flatMap_map]
    have h1 : sumInt (allVec5 codim) (fun r => sumInt allF5 (fun c => sliceSum (r, c))) =
        sumInt (allVec5 n) (bal5 n A) := by
      rw [sumInt_coset_partition Φ Θ hΘcov hΘuniq]
      apply sumInt_congr; intro r _
      rw [sumInt_hyperplane_partition (Ψr r) (vr r) (hΨspec r).2.1 (hΨspec r).2.2]
      apply sumInt_congr; intro c _; apply sumInt_congr; intro u _
      dsimp only [sliceOrigin, sliceEmb, LinEmb.comp]
      rw [Φ.map_add, Φ.map_smul, vAdd_assoc]
    rw [h1, sumInt_bal5]
  -- Identity 2: full quadratic exponential sum = ∑_{rc ∈ slices} sliceSum rc * ω(slicePhase rc.1 rc.2)!
  have hsum_quad :
      Zeta5.sum (allVec5 n) (fun x => Zeta5.ofInt (bal5 n A x) * Zeta5.omega (quadForm S x + dot ξ x)) =
      Zeta5.sum slices (fun rc => Zeta5.ofInt (sliceSum rc) * Zeta5.omega (slicePhase rc.1 rc.2)) := by
    dsimp only [slices]
    rw [sumZeta5_flatMap_map, sumZeta5_coset_partition Φ Θ hΘcov hΘuniq]
    apply Zeta5.sum_congr; intro r _
    rw [sumZeta5_hyperplane_partition (Ψr r) (vr r) (hΨspec r).2.1 (hΨspec r).2.2]
    apply Zeta5.sum_congr; intro c _
    have hrew : ∀ u : Vec5 m',
        Θ.fn r + Φ.fn (vSmul c (vr r) + (Ψr r).fn u) = sliceOrigin r c + (sliceEmb r).fn u := by
      intro u; dsimp only [sliceOrigin, sliceEmb, LinEmb.comp]; rw [Φ.map_add, Φ.map_smul, vAdd_assoc]
    rw [Zeta5.sum_congr (fun u _ => by rw [hrew u, hphase_const r c u]),
        Zeta5.sum_mul_right, sumZeta5_ofInt]
  -- 5. Apply normSq_sum_int_omega_le and extract C * ∑ |sliceSum rc| ≥ (5^n)^2!
  let absSum : Int := sumInt slices (fun rc => Int.ofNat (sliceSum rc).natAbs)
  have habs_nn : 0 ≤ absSum := sumInt_nonneg (fun _ _ => Int.natCast_nonneg _)
  have habs_lb : Int.ofNat (5 ^ n) ^ 2 ≤ Int.ofNat C * absSum := by
    have htri := Zeta5.normSq_sum_int_omega_le slices sliceSum (fun rc => slicePhase rc.1 rc.2)
    rw [← hsum_quad] at htri
    have hC_nn : 0 ≤ ZPhi.ofNat C := by
      rw [ZPhi.ofNat_eq_ofInt]; exact ZPhi.zero_le_of_nonneg (ZPhi.nonneg_ofInt (Int.natCast_nonneg _))
    have h1 := ZPhi.le_trans hcorr (ZPhi.mul_le_mul_of_nonneg_left hC_nn htri)
    rw [sumZPhi_ofInt] at h1
    change ZPhi.ofInt (Int.ofNat (5 ^ n) ^ 2 * Int.ofNat (5 ^ n) ^ 2) ≤
           ZPhi.ofNat C * (ZPhi.ofInt absSum * ZPhi.ofInt absSum) at h1
    rw [ZPhi.ofNat_eq_ofInt, ← ZPhi.ofInt_mul, ← ZPhi.ofInt_mul, ZPhi.ofInt_le_ofInt_iff] at h1
    -- Since C ≥ 1, C * absSum^2 ≤ (C * absSum)^2, so (5^n)^4 ≤ (C * absSum)^2 -> (5^n)^2 ≤ C * absSum!
    have hC2 : Int.ofNat C * (absSum * absSum) ≤ (Int.ofNat C * absSum) * (Int.ofNat C * absSum) := by
      have h1C : (1 : Int) ≤ Int.ofNat C := by rw [Int.ofNat_eq_natCast]; omega
      have hCC : Int.ofNat C ≤ Int.ofNat C * Int.ofNat C := by
        have := Int.mul_le_mul_of_nonneg_left h1C (Int.natCast_nonneg C); simpa using this
      have habs2 : 0 ≤ absSum * absSum := Int.mul_nonneg habs_nn habs_nn
      have hm := Int.mul_le_mul_of_nonneg_right hCC habs2
      grind
    have hsq : (Int.ofNat (5 ^ n) ^ 2) * (Int.ofNat (5 ^ n) ^ 2) ≤ (Int.ofNat C * absSum) * (Int.ofNat C * absSum) :=
      Int.le_trans h1 hC2
    by_cases hle : Int.ofNat (5 ^ n) ^ 2 ≤ Int.ofNat C * absSum
    · exact hle
    · exfalso
      have hgt : Int.ofNat C * absSum < Int.ofNat (5 ^ n) ^ 2 := by omega
      have hCa_nn : 0 ≤ Int.ofNat C * absSum := Int.mul_nonneg (Int.natCast_nonneg C) habs_nn
      have hlt2 : (Int.ofNat C * absSum) * (Int.ofNat C * absSum) <
          Int.ofNat (5 ^ n) ^ 2 * Int.ofNat (5 ^ n) ^ 2 := by
        have h1' : 0 < Int.ofNat (5 ^ n) ^ 2 - Int.ofNat C * absSum := by omega
        have h2' : 0 < Int.ofNat (5 ^ n) ^ 2 + Int.ofNat C * absSum := by
          have : 0 < Int.ofNat (5 ^ n) ^ 2 := by
            have h5p : (0 : Int) < Int.ofNat (5 ^ n) := by rw [Int.ofNat_eq_natCast]; have := Nat.pow_pos (a := 5) (n := n) (by omega); omega
            have := Int.mul_pos h5p h5p; grind
          omega
        have := Int.mul_pos h1' h2'
        grind
      omega
  -- 6. Zero-sum pigeonhole: ∑ (|a| + a) = ∑ |a| ≥ (5^n)^2 / C, pick winning slice rc*!
  let posVal : Vec5 codim × Fin 5 → Int := fun rc => Int.ofNat (sliceSum rc).natAbs + sliceSum rc
  have hsum_pos : sumInt slices posVal = absSum := by
    dsimp only [posVal, absSum]
    rw [sumInt_add, hsum_zero, Int.add_zero]
  rcases exists_int_ge_avg slices hslices_ne posVal with ⟨rc0, _, hrc0_ge⟩
  rw [hsum_pos, hslices_len] at hrc0_ge
  -- Note: for every z : Int, |z| + z ≤ 2 * max(z, 0), and since |z|+z > 0 here, z > 0 and |z|+z = 2*z!
  have hpos_gt : 0 < posVal rc0 := by
    have hmul := Int.mul_le_mul_of_nonneg_left hrc0_ge (Int.natCast_nonneg C)
    have h5p : (0 : Int) < Int.ofNat (5 ^ n) ^ 2 := by
      have h5 : (0 : Int) < Int.ofNat (5 ^ n) := by rw [Int.ofNat_eq_natCast]; have := Nat.pow_pos (a := 5) (n := n) (by omega); omega
      have := Int.mul_pos h5 h5; grind
    have hprod_pos : 0 < Int.ofNat C * (Int.ofNat (5 ^ (n - m')) * posVal rc0) := Int.lt_of_lt_of_le h5p (Int.le_trans habs_lb hmul)
    by_cases hle0 : posVal rc0 ≤ 0
    · exfalso
      have h0 : Int.ofNat C * (Int.ofNat (5 ^ (n - m')) * posVal rc0) ≤ 0 := by
        have h1 : Int.ofNat (5 ^ (n - m')) * posVal rc0 ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hle0
        exact Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) h1
      omega
    · omega
  have hslice_pos : 0 ≤ sliceSum rc0 := by
    by_cases hlt : sliceSum rc0 < 0
    · exfalso
      have hneg : Int.ofNat (sliceSum rc0).natAbs = -(sliceSum rc0) := by
        have := Int.ofNat_natAbs_of_nonpos (by omega : sliceSum rc0 ≤ 0); omega
      dsimp only [posVal] at hpos_gt; omega
    · omega
  have hpos_eq_two : posVal rc0 = 2 * sliceSum rc0 := by
    dsimp only [posVal]
    rw [Int.ofNat_eq_natCast, Int.ofNat_natAbs_of_nonneg hslice_pos]; omega
  -- 7. Build restricted 4-AP-free set A' on F_5^{m'} and verify the exact density increment!
  let A' : Vec5 m' → Bool := fun u => A (sliceOrigin rc0.1 rc0.2 + (sliceEmb rc0.1).fn u)
  refine ⟨A', fourAPFree_affine_restrict A hA (sliceOrigin rc0.1 rc0.2) (sliceEmb rc0.1), ?_⟩
  have hslice_eval : sliceSum rc0 =
      Int.ofNat (5 ^ n) * Int.ofNat (card5 m' A') - Int.ofNat (5 ^ m') * Int.ofNat (card5 n A) := by
    dsimp only [sliceSum, bal5, scaledInd5]
    rw [sumInt_sub, sumInt_mul_left, sumInt_const, allVec5_length]
    congr 1
    congr 1
    exact sumInt_ind5 m' A'
  -- From habs_lb, hrc0_ge, hpos_eq_two: (5^n)^2 ≤ 2 * C * 5^(n - m') * sliceSum rc0
  have hinc_int : Int.ofNat (5 ^ n) ^ 2 ≤
      Int.ofNat J * Int.ofNat (5 ^ (n - m')) *
        (Int.ofNat (5 ^ n) * Int.ofNat (card5 m' A') - Int.ofNat (5 ^ m') * Int.ofNat (card5 n A)) := by
    have hm := Int.mul_le_mul_of_nonneg_left hrc0_ge (Int.natCast_nonneg C)
    have hchain := Int.le_trans habs_lb hm
    rw [hpos_eq_two, hslice_eval] at hchain
    have hJ : Int.ofNat J = 2 * Int.ofNat C := by
      dsimp only [J, r4IncrementSteps, C, M]
      simp only [Int.ofNat_eq_natCast, Int.natCast_mul]; rfl
    rw [hJ]; grind
  -- Multiply by 5^m' and cancel 5^(n - m') * 5^m' = 5^n!
  have h5split : 5 ^ (n - m') * 5 ^ m' = 5 ^ n := by
    rw [← Nat.pow_add]; congr 1; omega
  have h5split_int : Int.ofNat (5 ^ (n - m')) * Int.ofNat (5 ^ m') = Int.ofNat (5 ^ n) := by
    simp only [Int.ofNat_eq_natCast, ← Int.natCast_mul, h5split]
  have hmul_m' := Int.mul_le_mul_of_nonneg_right hinc_int (Int.natCast_nonneg (5 ^ m'))
  have h5n_pos : (0 : Int) < Int.ofNat (5 ^ n) := by
    rw [Int.ofNat_eq_natCast]; have := Nat.pow_pos (a := 5) (n := n) (by omega); omega
  have hcancel : Int.ofNat (5 ^ n) * (Int.ofNat (5 ^ n) * Int.ofNat (5 ^ m')) ≤
      Int.ofNat (5 ^ n) * (Int.ofNat J *
        (Int.ofNat (5 ^ n) * Int.ofNat (card5 m' A') - Int.ofNat (5 ^ m') * Int.ofNat (card5 n A))) := by
    have hl : Int.ofNat (5 ^ n) ^ 2 * Int.ofNat (5 ^ m') = Int.ofNat (5 ^ n) * (Int.ofNat (5 ^ n) * Int.ofNat (5 ^ m')) := by grind
    have hr : Int.ofNat J * Int.ofNat (5 ^ (n - m')) *
        (Int.ofNat (5 ^ n) * Int.ofNat (card5 m' A') - Int.ofNat (5 ^ m') * Int.ofNat (card5 n A)) * Int.ofNat (5 ^ m') =
        Int.ofNat (5 ^ n) * (Int.ofNat J *
          (Int.ofNat (5 ^ n) * Int.ofNat (card5 m' A') - Int.ofNat (5 ^ m') * Int.ofNat (card5 n A))) := by
      rw [← h5split_int]; grind
    rw [← hl, ← hr]; exact hmul_m'
  have hfinal_int := Int.le_of_mul_le_mul_left hcancel h5n_pos
  apply Int.ofNat_le.mp
  have hcast : ∀ a b : Nat, Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := fun a b => Int.natCast_add a b
  have hcmul : ∀ a b : Nat, Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := fun a b => Int.natCast_mul a b
  change Int.ofNat (J * 5 ^ m' * card5 n A + 5 ^ n * 5 ^ m') ≤ Int.ofNat (J * 5 ^ n * card5 m' A')
  rw [hcast, hcmul, hcmul, hcmul, hcmul, hcmul]
  grind

/-! ============================================================================
    SECTION 3: STRONG INDUCTION & CROWN JEWEL #1 (r4_F5_effective_sublinear)
    ============================================================================ -/

/-- Strong density-increment invariant over `t` steps:
    if `n ≥ r4DimReq D t`, `A` is 4-AP-free, and `|A| ≥ 5^n / D`, then
    `r4IncrementSteps D * |A| + t * 5^n ≤ r4IncrementSteps D * 5^n`. -/
theorem density_increment_induction (D : Nat) (hD : 1 ≤ D) :
    ∀ (t n : Nat) (A : Vec5 n → Bool),
      r4DimReq D t ≤ n →
      FourAPFree n A →
      5 ^ n ≤ D * card5 n A →
      r4IncrementSteps D * card5 n A + t * 5 ^ n ≤ r4IncrementSteps D * 5 ^ n := by
  intro t
  induction t with
  | zero =>
    intro n A _ _ _
    simp only [Nat.zero_mul, Nat.add_zero]
    exact Nat.mul_le_mul_left _ (card5_le_pow n A)
  | succ t ih =>
    intro n A hn hA hdens
    have hbase : 3 * D + 5 ≤ n := Nat.le_trans (r4DimReq_ge_base D (t + 1)) hn
    have hn5 : 5 ≤ n := by omega
    have hNbig : 2 * D ^ 3 ≤ 5 ^ n :=
      Nat.le_trans (two_mul_cube_le_five_pow D) (Nat.pow_le_pow_right (by omega) hbase)
    rcases quadratic_correlation_to_affine_increment hn5 hD hA hdens hNbig with ⟨A', hA', hinc⟩
    let m' := (n - 3) / 2
    have hm'_ge : r4DimReq D t ≤ m' := by
      simp only [r4DimReq] at hn
      dsimp only [m']; omega
    have hJpos : 0 < r4IncrementSteps D := r4IncrementSteps_pos D hD
    have h5n_pos : 0 < 5 ^ n := Nat.pow_pos (by omega)
    have h5m_pos : 0 < 5 ^ m' := Nat.pow_pos (by omega)
    -- Density on m' is strictly larger than on n, so 5^m' ≤ D * card5 m' A'!
    have hdens' : 5 ^ m' ≤ D * card5 m' A' := by
      have h1 : r4IncrementSteps D * 5 ^ m' * 5 ^ n ≤ r4IncrementSteps D * 5 ^ n * (D * card5 m' A') := by
        have hstep1 : r4IncrementSteps D * 5 ^ m' * 5 ^ n ≤ r4IncrementSteps D * 5 ^ m' * (D * card5 n A) :=
          Nat.mul_le_mul_left _ hdens
        have hstep2 : D * (r4IncrementSteps D * 5 ^ m' * card5 n A) ≤
            D * (r4IncrementSteps D * 5 ^ n * card5 m' A') :=
          Nat.mul_le_mul_left D (Nat.le_trans (Nat.le_add_right _ _) hinc)
        have hl : r4IncrementSteps D * 5 ^ m' * (D * card5 n A) = D * (r4IncrementSteps D * 5 ^ m' * card5 n A) := by ac_rfl
        have hr : D * (r4IncrementSteps D * 5 ^ n * card5 m' A') = r4IncrementSteps D * 5 ^ n * (D * card5 m' A') := by ac_rfl
        exact Nat.le_trans hstep1 (hl ▸ (hr ▸ hstep2))
      have hl2 : r4IncrementSteps D * 5 ^ m' * 5 ^ n = (r4IncrementSteps D * 5 ^ n) * 5 ^ m' := by ac_rfl
      rw [hl2] at h1
      exact Nat.le_of_mul_le_mul_left h1 (Nat.mul_pos hJpos h5n_pos)
    have hIH := ih m' A' hm'_ge hA' hdens'
    -- Multiply IH by 5^n, combine with hinc, and cancel 5^m' > 0!
    have hIHn := Nat.mul_le_mul_left (5 ^ n) hIH
    rw [Nat.mul_add] at hIHn
    have hcomb : (r4IncrementSteps D * card5 n A + (t + 1) * 5 ^ n) * 5 ^ m' ≤
        (r4IncrementSteps D * 5 ^ n) * 5 ^ m' := by
      have h1 : (r4IncrementSteps D * card5 n A + (t + 1) * 5 ^ n) * 5 ^ m' =
          (r4IncrementSteps D * 5 ^ m' * card5 n A + 5 ^ n * 5 ^ m') + 5 ^ n * (t * 5 ^ m') := by grind
      have h2 : 5 ^ n * (r4IncrementSteps D * card5 m' A') = r4IncrementSteps D * 5 ^ n * card5 m' A' := by ac_rfl
      have h3 : 5 ^ n * (r4IncrementSteps D * 5 ^ m') = (r4IncrementSteps D * 5 ^ n) * 5 ^ m' := by ac_rfl
      rw [h2, h3] at hIHn
      rw [h1]
      change (r4IncrementSteps D * 5 ^ m' * card5 n A + 5 ^ n * 5 ^ m') ≤ r4IncrementSteps D * 5 ^ n * card5 m' A' at hinc
      omega
    exact Nat.le_of_mul_le_mul_right hcomb h5m_pos

/-- **CROWN JEWEL #1 — EFFECTIVE QUANTITATIVE UPPER BOUND FOR 4-AP-FREE SUBSETS OF `F_5^n`:**
    For every inverse density `D ≥ 1`, every dimension `n ≥ N0 D` (where `N0 D` is our explicit
    closed-form double-exponential threshold), and every 4-AP-free subset `A ⊆ F_5^n`,
      `D * card5 n A < 5 ^ n`   (equivalently `|A| / 5^n < 1 / D`). -/
theorem r4_F5_effective_sublinear :
    ∀ (D : Nat), 1 ≤ D →
    ∀ (n : Nat), N0 D ≤ n →
    ∀ (A : Vec5 n → Bool), FourAPFree n A →
      D * card5 n A < 5 ^ n := by
  intro D hD n hn A hA
  by_cases hlt : D * card5 n A < 5 ^ n
  · exact hlt
  · exfalso
    have hdens : 5 ^ n ≤ D * card5 n A := by omega
    have hind := density_increment_induction D hD (r4IncrementSteps D + 1) n A hn hA hdens
    have h5p : 0 < 5 ^ n := Nat.pow_pos (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hind
    omega

/-- Existential corollary matching standard asymptotic sublinearity `r_4(F_5^n) = o(5^n)`
    with explicit witness `N0 D`. -/
theorem r4_F5_sublinear_explicit :
    ∀ (D : Nat), 1 ≤ D →
    ∃ N : Nat, N = N0 D ∧ ∀ (n : Nat), N ≤ n → ∀ (A : Vec5 n → Bool), FourAPFree n A →
      D * card5 n A < 5 ^ n :=
  fun D hD => ⟨N0 D, rfl, r4_F5_effective_sublinear D hD⟩

end M03Effective
