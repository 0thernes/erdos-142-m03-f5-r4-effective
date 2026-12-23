/-
  Solution.lean
  ------------------------------------------------------------------------------
  Complete zero-sorry, zero-Mathlib Lean 4.36.0 proofs discharging all five
  Palomar challenge specifications from `Challenge.lean`.
-/

import M03Effective

namespace M03Challenge

open M03Effective
open M03Effective.AdditiveCore
open M03Effective.Z4Threshold

theorem challenge_r4_F5_effective_sublinear :
    ∀ (D : Nat), 1 ≤ D →
    ∀ (n : Nat), N0 D ≤ n →
    ∀ (A : Vec5 n → Bool), FourAPFree n A →
      D * card5 n A < 5 ^ n :=
  r4_F5_effective_sublinear

theorem challenge_bilinear_schur_operator_norm_f5 (n : Nat) (M : Mat5 n)
    (a b : Vec5 n → Zeta5) :
    Zeta5.normSq
      (Zeta5.sum (allVec5 n) (fun x =>
        Zeta5.sum (allVec5 n) (fun y =>
          a x * b y * Zeta5.omega (dot x (mulVec M y))))) ≤
    ZPhi.ofNat (5 ^ n * kerCard M) *
      (ZPhi.sum (allVec5 n) (fun x => Zeta5.normSq (a x)) *
       ZPhi.sum (allVec5 n) (fun y => Zeta5.normSq (b y))) :=
  bilinear_schur_operator_norm_f5 M a b

theorem challenge_spectral_positivity_all_groups_all_j {G : Type} [AbGroup G] (univ : List G)
    (hperm : ∀ s : G, (univ.map (fun x => AbGroup.add x s)).Perm univ)
    (g : G → Int) (j : Nat) (hj : 1 ≤ j) :
    0 ≤ sumInt univ (fun x => (diffConv univ g x) ^ j) :=
  spectral_positivity_all_groups_all_j univ hperm g j hj

theorem challenge_b18_f5_degeneracy_and_f7_separation :
    (∀ (n : Nat) (A : Vec5 n → Bool), Skew0124FreeF5 n A ↔ FourAPFree n A) ∧
    (∀ a b : Fin 7, a ≠ 0 → ¬(∀ x : Fin 7, in4AP7 x = true → in0124_7 (a * x + b) = true)) :=
  ⟨b18_trap10_f5_degeneracy, b18_f7_affine_inequivalent⟩

theorem challenge_z4_sharp_threshold_and_quadratic_cap :
    (∃ A : Vec4 3 → Bool, Proper4APFree4 3 A ∧ card4 A = 36) ∧
    (∀ (n : Nat), 4 ≤ n → ∀ (A : Vec4 n → Bool), Proper4APFree4 n A →
      card4 A < 2 ^ (2 * n - 1) + 2 ^ (n - 1)) ∧
    (∀ (n : Nat), 1 ≤ n → ∀ (A : Vec4 n → Bool), Proper4APFree4 n A →
      ((allVec2 n).filter (fun u => decide (2 ^ (n - 1) ≤ card2 (fiber4 A u)))).length ≤
      (n + 1) * (n + 1) + 1) ∧
    (∃ A : Vec4 4 → Bool, Proper4APFree4 4 A ∧ card4 A = 128) :=
  ⟨⟨witnessZ4_3, r4_z4_3_exact.1, r4_z4_3_exact.2.1⟩,
   r4_z4_ceiling_sharp_breakdown_ge4,
   r4_z4_half_density_fibers_quadratic_cap,
   ⟨witnessZ4_4_128, r4_z4_4_ge_128.1, r4_z4_4_ge_128.2.1⟩⟩

end M03Challenge
