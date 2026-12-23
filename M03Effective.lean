/-
  M03Effective.lean
  ------------------------------------------------------------------------------
  Root aggregator for the Target M03 / M18 Effective Quantitative r_4(F_5^n)
  and (Z/4Z)^n Sharp-Threshold Formalization Suite (Zero-Mathlib Lean 4.36.0).

  Imports all 10 verified modules plus explicit NonVacuity witnesses and
  AdversarialTests proving every hypothesis bundle is satisfiable and every
  weakened/false variant is refuted.
-/

import M03Effective.ZPhiZeta5
import M03Effective.F5Vec
import M03Effective.AdditiveCore
import M03Effective.GowersU3F5
import M03Effective.BSGAndRuzsaFreiman
import M03Effective.DarbouxSymplecticTwirl
import M03Effective.R4F5Effective
import M03Effective.QuadricDecouplingAndBarriers
import M03Effective.KelleyMekaU2rAndB18
import M03Effective.Z4TorsionSharpThreshold

namespace M03Effective

/-! ============================================================================
    NON-VACUITY WITNESSES (EVERY HYPOTHESIS BUNDLE IS SATISFIABLE)
    ============================================================================ -/

/-- Non-vacuity witness 1: Concrete 4-AP-free set in `F_5^1` of size `3` (`{0, 1, 2}` has
    no 4-AP since every 4-AP in `F_5` hits 4 distinct residues!). -/
def f5_dim1_witness : Vec5 1 → Bool := fun v => v 0 == 0 || v 0 == 1 || v 0 == 2

theorem nonvacuity_f5_4ap_free :
    FourAPFree 1 f5_dim1_witness ∧ card5 1 f5_dim1_witness = 3 := by
  constructor
  · intro x d hd h0 h1 h2
    have hd0 : d 0 ≠ 0 := fun hz => hd (by funext i; match i with | ⟨0, _⟩ => exact hz)
    simp only [f5_dim1_witness, vAdd_apply, vSmul_apply] at h0 h1 h2 ⊢
    generalize x 0 = a at h0 h1 h2 ⊢; generalize d 0 = b at hd0 h1 h2 ⊢
    revert a b hd0 h0 h1 h2; decide
  · decide

/-- Non-vacuity witness 2: `N0 D` is strictly positive and finite for all `D ≥ 1`. -/
theorem nonvacuity_N0_pos (D : Nat) (_hD : 1 ≤ D) : 1 ≤ N0 D := by
  have h1 := N0_closed_form D
  have h2 : 1 ≤ 2 ^ (r4IncrementSteps D + 1) := Nat.pow_pos (by omega)
  have h3 : 8 * 1 ≤ (3 * D + 8) * 2 ^ (r4IncrementSteps D + 1) := Nat.mul_le_mul (by omega) h2
  omega

/-- Non-vacuity witness 3: Concrete `(Z/4Z)^n` witnesses at `n = 1, 2, 3, 4` (`3, 10, 36, 128`). -/
theorem nonvacuity_z4_witnesses :
    (Z4Threshold.Proper4APFree4 1 Z4Threshold.witnessZ4_1 ∧ Z4Threshold.card4 Z4Threshold.witnessZ4_1 = 3) ∧
    (Z4Threshold.Proper4APFree4 2 Z4Threshold.witnessZ4_2 ∧ Z4Threshold.card4 Z4Threshold.witnessZ4_2 = 10) ∧
    (Z4Threshold.Proper4APFree4 3 Z4Threshold.witnessZ4_3 ∧ Z4Threshold.card4 Z4Threshold.witnessZ4_3 = 36) ∧
    (Z4Threshold.Proper4APFree4 4 Z4Threshold.witnessZ4_4_128 ∧ Z4Threshold.card4 Z4Threshold.witnessZ4_4_128 = 128) :=
  ⟨⟨Z4Threshold.r4_z4_1_exact.1, Z4Threshold.r4_z4_1_exact.2.1⟩,
   ⟨Z4Threshold.r4_z4_2_exact.1, Z4Threshold.r4_z4_2_exact.2.1⟩,
   ⟨Z4Threshold.r4_z4_3_exact.1, Z4Threshold.r4_z4_3_exact.2.1⟩,
   ⟨Z4Threshold.r4_z4_4_ge_128.1, Z4Threshold.r4_z4_4_ge_128.2.1⟩⟩

/-- Non-vacuity witness 4: `128^3 > 36^4`, proving the `n = 4` half-density witness
    strictly improves the supermultiplicative asymptotic base over `n = 3`. -/
theorem z4_dim4_beats_dim3_base : 36 ^ 4 < 128 ^ 3 := by decide

/-! ============================================================================
    ADVERSARIAL NEGATIVE TESTS (DELIBERATELY FALSE / WEAKENED CLAIMS REFUTED)
    ============================================================================ -/

/-- Adversarial test 1: A 4-element subset `{0, 1, 2, 3} ⊆ F_5^1` IS NOT 4-AP-free! -/
theorem adversarial_f5_size4_not_4ap_free :
    ¬ FourAPFree 1 (fun v => v 0 != 4) := by
  intro h
  have hd : (fun _ : Fin 1 => (1 : Fin 5)) ≠ 0 := by
    intro hz; have := congrFun hz ⟨0, by omega⟩; cases this
  have hfalse := h (fun _ => 0) (fun _ => 1) hd (by decide) (by decide) (by decide)
  cases hfalse

/-- Adversarial test 2: Dropping `d ≠ 0` from `FourAPFree` makes even `{0}` fail! -/
theorem adversarial_zero_step_breaks_singleton :
    ∃ x : Vec5 1, (fun v => v 0 == 0) x = true ∧
      (fun v => v 0 == 0) (x + 0) = true ∧
      (fun v => v 0 == 0) (x + vSmul 2 0) = true ∧
      (fun v => v 0 == 0) (x + vSmul 3 0) = true :=
  ⟨0, by decide, by decide, by decide, by decide⟩

/-- Adversarial test 3: In `(Z/4Z)^4`, achieving the `n ≤ 3` universal ceiling `136` is IMPOSSIBLE! -/
theorem adversarial_z4_dim4_cannot_hit_136 :
    ¬ ∃ A : Z4Threshold.Vec4 4 → Bool, Z4Threshold.Proper4APFree4 4 A ∧ Z4Threshold.card4 A = 136 := by
  rintro ⟨A, hA, hc⟩
  have hlt := Z4Threshold.r4_z4_ceiling_sharp_breakdown_ge4 4 (by omega) A hA
  omega

/-- Adversarial test 4: In `F_7`, claiming `{0,1,2,3}` and `{0,1,2,4}` have equal
    affine automorphism group order is FALSE (`2 ≠ 3`). -/
theorem adversarial_f7_automorphisms_distinct :
    let all7 : List (Fin 7) := [0, 1, 2, 3, 4, 5, 6]
    let pairs := all7.flatMap (fun a => all7.map (fun b => (a, b)))
    let aut4AP := pairs.filter (fun p => p.1 != 0 && all7.all (fun x => in4AP7 x == in4AP7 (p.1 * x + p.2)))
    let aut0124 := pairs.filter (fun p => p.1 != 0 && all7.all (fun x => in0124_7 x == in0124_7 (p.1 * x + p.2)))
    aut4AP.length ≠ aut0124.length := by
  decide

end M03Effective
