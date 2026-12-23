/-
  Challenge.lean
  ------------------------------------------------------------------------------
  Palomar Comparator Challenge Specification for Target M03 / M18:
    1. Effective Quantitative Sublinear Upper Bound for 4-AP-Free Subsets of F_5^n
    2. Exact Bilinear Schur Operator Norm over F_5^n
    3. Zero-Fourier All-Group All-Degree Spectral Positivity
    4. Exact Sharp Threshold of the Universal Half-Density Ceiling in (Z/4Z)^n
       (attained at n = 1, 2, 3 as 3, 10, 36; strictly impossible for all n ≥ 4)
       + Universal Quadratic Cap on Half-Density Fibers for all n ≥ 1.

  NOTE: This file holds intentional `sorry` challenge specifications ONLY and is
  excluded from default `lake build` targets; `Solution.lean` discharges every
  challenge theorem cleanly with zero `sorry` and standard axioms only.
-/

import M03Effective.R4F5Effective
import M03Effective.QuadricDecouplingAndBarriers
import M03Effective.KelleyMekaU2rAndB18
import M03Effective.Z4TorsionSharpThreshold

namespace M03Challenge

open M03Effective
open M03Effective.AdditiveCore
open M03Effective.Z4Threshold

/-- Challenge 1 (Target M03 Crown Jewel #1): Effective quantitative sublinear upper bound
    for 4-AP-free subsets of `F_5^n` with explicit closed-form dimension threshold `N0 D`. -/
theorem challenge_r4_F5_effective_sublinear :
    ∀ (D : Nat), 1 ≤ D →
    ∀ (n : Nat), N0 D ≤ n →
    ∀ (A : Vec5 n → Bool), FourAPFree n A →
      D * card5 n A < 5 ^ n := by
  sorry

/-- Challenge 2 (Target M03 Crown Jewel #2): Exact bilinear exponential-sum Schur
    operator norm over `F_5^n`. -/
theorem challenge_bilinear_schur_operator_norm_f5 (n : Nat) (M : Mat5 n)
    (a b : Vec5 n → Zeta5) :
    Zeta5.normSq
      (Zeta5.sum (allVec5 n) (fun x =>
        Zeta5.sum (allVec5 n) (fun y =>
          a x * b y * Zeta5.omega (dot x (mulVec M y))))) ≤
    ZPhi.ofNat (5 ^ n * kerCard M) *
      (ZPhi.sum (allVec5 n) (fun x => Zeta5.normSq (a x)) *
       ZPhi.sum (allVec5 n) (fun y => Zeta5.normSq (b y))) := by
  sorry

/-- Challenge 3 (Target M03 Crown Jewel #3): Zero-Fourier physical-space spectral
    positivity for EVERY finite abelian group and EVERY integer exponent `j ≥ 1`. -/
theorem challenge_spectral_positivity_all_groups_all_j {G : Type} [AbGroup G] (univ : List G)
    (hperm : ∀ s : G, (univ.map (fun x => AbGroup.add x s)).Perm univ)
    (g : G → Int) (j : Nat) (hj : 1 ≤ j) :
    0 ≤ sumInt univ (fun x => (diffConv univ g x) ^ j) := by
  sorry

/-- Challenge 4 (Target M03 Crown Jewel #3 — B18 Trap 10): Exact logical identity
    of `(0,1,2,4)`-freeness and 4-AP-freeness in `F_5^n`, contrasted with genuine
    affine inequivalence in `F_7`. -/
theorem challenge_b18_f5_degeneracy_and_f7_separation :
    (∀ (n : Nat) (A : Vec5 n → Bool), Skew0124FreeF5 n A ↔ FourAPFree n A) ∧
    (∀ a b : Fin 7, a ≠ 0 → ¬(∀ x : Fin 7, in4AP7 x = true → in0124_7 (a * x + b) = true)) := by
  sorry

/-- Challenge 5 (Target M18 Crown Jewel #4): Exact sharp threshold of the universal
    `(Z/4Z)^n` half-density ceiling `2^(2n-1) + 2^(n-1)` — attained at `n = 1, 2, 3`
    (`3, 10, 36`) and strictly failing for EVERY `n ≥ 4`, plus universal quadratic
    cap `(n+1)^2 + 1` on half-density fibers for ALL `n ≥ 1`, and `128 ≤ r_4((Z/4Z)^4) ≤ 135`. -/
theorem challenge_z4_sharp_threshold_and_quadratic_cap :
    (∃ A : Vec4 3 → Bool, Proper4APFree4 3 A ∧ card4 A = 36) ∧
    (∀ (n : Nat), 4 ≤ n → ∀ (A : Vec4 n → Bool), Proper4APFree4 n A →
      card4 A < 2 ^ (2 * n - 1) + 2 ^ (n - 1)) ∧
    (∀ (n : Nat), 1 ≤ n → ∀ (A : Vec4 n → Bool), Proper4APFree4 n A →
      ((allVec2 n).filter (fun u => decide (2 ^ (n - 1) ≤ card2 (fiber4 A u)))).length ≤
      (n + 1) * (n + 1) + 1) ∧
    (∃ A : Vec4 4 → Bool, Proper4APFree4 4 A ∧ card4 A = 128) := by
  sorry

end M03Challenge
