/-
  M03Effective/GowersU3F5.lean
  ------------------------------------------------------------------------------
  Zero-Mathlib exact Gowers U^3 analysis over F_5^n:
    1. 4-AP-free indicator and balanced function on F_5^n
    2. Exact 3-AP and 4-AP Generalized von Neumann theorems (pure Int CS)
    3. Exact U^2 <= U^3 monotonicity and FourAPFree -> large U^3(bal5 A)
    4. Exact derivative-Fourier identity: 5^n * U3Sum f = sum_{h, w} W(h, w)^2
    5. Exact self-duality of the spectral weight W(h, w) = |dft (deriv f h) w|^2
    6. Zero-square-root weighted complex Cauchy-Schwarz & phase-graph energy
       extraction (E(Gamma) >= |H|^3 / (32 M^5), |H| >= 5^n / (2 M)).
  Zero sorry, zero admit, zero custom axioms, zero Mathlib.
-/

import M03Effective.ZPhiZeta5
import M03Effective.F5Vec

namespace M03Effective

/-- A subset `A : Vec5 n → Bool` is 4-AP-free if it contains no nontrivial
    4-term arithmetic progression `x, x + d, x + 2d, x + 3d` (`d ≠ 0`). -/
def FourAPFree (n : Nat) (A : Vec5 n → Bool) : Prop :=
  ∀ x d : Vec5 n, d ≠ 0 →
    A x = true → A (x + d) = true → A (x + vSmul 2 d) = true → A (x + vSmul 3 d) = false

/-- Exact cardinality of `A ⊆ F_5^n`. -/
def card5 (n : Nat) (A : Vec5 n → Bool) : Nat :=
  ((allVec5 n).filter A).length

/-- Integer indicator of `A`. -/
def ind5 {n : Nat} (A : Vec5 n → Bool) (x : Vec5 n) : Int :=
  if A x then 1 else 0

/-- Scaled indicator `5^n * 1_A(x)` (integer-valued, avoids rationals). -/
def scaledInd5 (n : Nat) (A : Vec5 n → Bool) (x : Vec5 n) : Int :=
  Int.ofNat (5 ^ n) * ind5 A x

/-- Balanced function `f_A(x) = 5^n * 1_A(x) - |A|` with zero mean and `|f_A(x)| ≤ 5^n`. -/
def bal5 (n : Nat) (A : Vec5 n → Bool) (x : Vec5 n) : Int :=
  scaledInd5 n A x - Int.ofNat (card5 n A)

theorem sumInt_ind_eq_filter_length {α : Type} (l : List α) (p : α → Bool) :
    sumInt l (fun x => if p x then (1 : Int) else 0) = Int.ofNat (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [sumInt_cons, List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ite_false, Int.zero_add]; exact ih
    · simp only [ite_true, List.length_cons, ih]; grind

theorem sumInt_ind5 (n : Nat) (A : Vec5 n → Bool) :
    sumInt (allVec5 n) (ind5 A) = Int.ofNat (card5 n A) :=
  sumInt_ind_eq_filter_length (allVec5 n) A

theorem card5_le_pow (n : Nat) (A : Vec5 n → Bool) : card5 n A ≤ 5 ^ n := by
  unfold card5
  have h1 := List.length_filter_le A (allVec5 n)
  rw [allVec5_length] at h1
  exact h1

theorem sumInt_bal5 (n : Nat) (A : Vec5 n → Bool) :
    sumInt (allVec5 n) (bal5 n A) = 0 := by
  unfold bal5 scaledInd5
  rw [sumInt_sub, sumInt_mul_left, sumInt_ind5, sumInt_const, allVec5_length]
  grind

theorem bal5_bound (n : Nat) (A : Vec5 n → Bool) (x : Vec5 n) :
    -Int.ofNat (5 ^ n) ≤ bal5 n A x ∧ bal5 n A x ≤ Int.ofNat (5 ^ n) := by
  have hc : card5 n A ≤ 5 ^ n := card5_le_pow n A
  unfold bal5 scaledInd5 ind5
  cases A x <;> simp only [ite_true, Bool.false_eq_true, ite_false, Int.ofNat_eq_natCast] <;> omega

theorem scaledInd5_bound (n : Nat) (A : Vec5 n → Bool) (x : Vec5 n) :
    -Int.ofNat (5 ^ n) ≤ scaledInd5 n A x ∧ scaledInd5 n A x ≤ Int.ofNat (5 ^ n) := by
  have h5 : (0 : Int) ≤ Int.ofNat (5 ^ n) := Int.natCast_nonneg _
  unfold scaledInd5 ind5
  cases A x
  · simp only [Bool.false_eq_true, ite_false, Int.mul_zero]; omega
  · simp only [ite_true, Int.mul_one]; omega

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem nat_pos_int {k : Nat} (hk : 0 < k) : (0 : Int) < Int.ofNat k := by
  rw [Int.ofNat_eq_natCast]; omega

instance : Trans (· ≤ · : ZPhi → ZPhi → Prop) (· ≤ ·) (· ≤ ·) where
  trans := ZPhi.le_trans

/-- Multiplicative discrete derivative `Δ_h f(x) = f(x) * f(x + h)`. -/
def deriv {n : Nat} (f : Vec5 n → Int) (h x : Vec5 n) : Int :=
  f x * f (x + h)

/-- Unnormalized Gowers `U^2` sum: `∑_{x, h1, h2} Δ_{h2}(Δ_{h1} f)(x)`. -/
def U2Sum (n : Nat) (f : Vec5 n → Int) : Int :=
  sumInt (allVec5 n) (fun h1 =>
    sumInt (allVec5 n) (fun h2 =>
      sumInt (allVec5 n) (fun x => deriv (deriv f h1) h2 x)))

/-- Unnormalized Gowers `U^3` sum: `∑_{h1, h2, h3, x} Δ_{h3}(Δ_{h2}(Δ_{h1} f))(x)`. -/
def U3Sum (n : Nat) (f : Vec5 n → Int) : Int :=
  sumInt (allVec5 n) (fun h1 => U2Sum n (deriv f h1))

/-- 3-AP multilinear counting form on `F_5^n`. -/
def Lambda3 (n : Nat) (f0 f1 f2 : Vec5 n → Int) : Int :=
  sumInt (allVec5 n) (fun x =>
    sumInt (allVec5 n) (fun d => f0 x * f1 (x + d) * f2 (x + vSmul 2 d)))

/-- 4-AP multilinear counting form on `F_5^n`. -/
def Lambda4 (n : Nat) (f0 f1 f2 f3 : Vec5 n → Int) : Int :=
  sumInt (allVec5 n) (fun x =>
    sumInt (allVec5 n) (fun d => f0 x * f1 (x + d) * f2 (x + vSmul 2 d) * f3 (x + vSmul 3 d)))

/-- Helper: integer square upper bound from `|u| ≤ B`. -/
private theorem int_sq_le_sq {u B : Int} (hlo : -B ≤ u) (hhi : u ≤ B) : u * u ≤ B * B := by
  have h1 : 0 ≤ (B - u) * (B + u) := Int.mul_nonneg (by omega) (by omega)
  grind

/-- Helper: product bound from `|u| ≤ B1` and `|v| ≤ B2`. -/
private theorem int_mul_bound {u v B1 B2 : Int}
    (hu1 : -B1 ≤ u) (hu2 : u ≤ B1) (hv1 : -B2 ≤ v) (hv2 : v ≤ B2) :
    -(B1 * B2) ≤ u * v ∧ u * v ≤ B1 * B2 := by
  have h1 : 0 ≤ (B1 - u) * (B2 - v) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (B1 + u) * (B2 + v) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (B1 - u) * (B2 + v) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (B1 + u) * (B2 - v) := Int.mul_nonneg (by omega) (by omega)
  constructor <;> grind

private theorem deriv_bound {n : Nat} {f : Vec5 n → Int} {B : Int}
    (hf : ∀ x, -B ≤ f x ∧ f x ≤ B) (h x : Vec5 n) :
    -(B * B) ≤ deriv f h x ∧ deriv f h x ≤ B * B :=
  int_mul_bound (hf x).1 (hf x).2 (hf (x + h)).1 (hf (x + h)).2

/-- Helper: `(∑_d g(d))^2 = ∑_{d, h} g(d) * g(d + h)` over `F_5^n`. -/
theorem sumInt_sq_eq_sum_shift {n : Nat} (g : Vec5 n → Int) :
    sumInt (allVec5 n) g * sumInt (allVec5 n) g =
    sumInt (allVec5 n) (fun h => sumInt (allVec5 n) (fun d => g d * g (d + h))) := by
  rw [← sumInt_mul_right]
  have h1 : sumInt (allVec5 n) (fun d => g d * sumInt (allVec5 n) g) =
      sumInt (allVec5 n) (fun d => sumInt (allVec5 n) (fun h => g d * g (d + h))) := by
    apply sumInt_congr; intro d _
    rw [← sumInt_add_right d g]
    have hcomm : sumInt (allVec5 n) (fun h => g (h + d)) = sumInt (allVec5 n) (fun h => g (d + h)) :=
      sumInt_congr (fun h _ => by rw [vAdd_comm])
    rw [hcomm, sumInt_mul_left]
  rw [h1, sumInt_comm]

/-- Helper: double-list sum equality `∑_{a ∈ l1} ∑_{b ∈ l2}` via `flatMap`. -/
private theorem sumInt_double_cauchy_schwarz {α β : Type} (l1 : List α) (l2 : List β)
    (a b : α → β → Int) :
    sumInt l1 (fun x => sumInt l2 (fun y => a x y * b x y)) *
    sumInt l1 (fun x => sumInt l2 (fun y => a x y * b x y)) ≤
    sumInt l1 (fun x => sumInt l2 (fun y => a x y * a x y)) *
    sumInt l1 (fun x => sumInt l2 (fun y => b x y * b x y)) := by
  let pairs := l1.flatMap (fun x => l2.map (fun y => (x, y)))
  have hcs := sumInt_cauchy_schwarz pairs (fun p => a p.1 p.2) (fun p => b p.1 p.2)
  rw [sumInt_flatMap_map, sumInt_flatMap_map, sumInt_flatMap_map] at hcs
  exact hcs

private theorem sumInt_triple_cauchy_schwarz {α β γ : Type} (l1 : List α) (l2 : List β) (l3 : List γ)
    (a b : α → β → γ → Int) :
    sumInt l1 (fun x => sumInt l2 (fun y => sumInt l3 (fun z => a x y z * b x y z))) *
    sumInt l1 (fun x => sumInt l2 (fun y => sumInt l3 (fun z => a x y z * b x y z))) ≤
    sumInt l1 (fun x => sumInt l2 (fun y => sumInt l3 (fun z => a x y z * a x y z))) *
    sumInt l1 (fun x => sumInt l2 (fun y => sumInt l3 (fun z => b x y z * b x y z))) := by
  let pairs := l1.flatMap (fun x => l2.map (fun y => (x, y)))
  have h := sumInt_double_cauchy_schwarz pairs l3 (fun p z => a p.1 p.2 z) (fun p z => b p.1 p.2 z)
  rw [sumInt_flatMap_map, sumInt_flatMap_map, sumInt_flatMap_map] at h
  exact h

/-- `U2Sum` is always nonnegative. -/
theorem U2Sum_nonneg (n : Nat) (f : Vec5 n → Int) : 0 ≤ U2Sum n f := by
  unfold U2Sum
  apply sumInt_nonneg; intro h1 _
  have hsq : sumInt (allVec5 n) (fun h2 => sumInt (allVec5 n) (fun x => deriv (deriv f h1) h2 x)) =
      sumInt (allVec5 n) (fun x => deriv f h1 x) * sumInt (allVec5 n) (fun x => deriv f h1 x) := by
    rw [sumInt_sq_eq_sum_shift]; rfl
  rw [hsq]
  exact sq_nonneg _

/-- `U3Sum` is always nonnegative. -/
theorem U3Sum_nonneg (n : Nat) (f : Vec5 n → Int) : 0 ≤ U3Sum n f := by
  unfold U3Sum
  apply sumInt_nonneg; intro h1 _
  exact U2Sum_nonneg n (deriv f h1)

/-- Exact Gowers monotonicity `U2Sum(f)^2 ≤ (5^n)^2 * U3Sum(f)`. -/
theorem u2_sq_le_u3 (n : Nat) (f : Vec5 n → Int) :
    U2Sum n f * U2Sum n f ≤ Int.ofNat (5 ^ n) * Int.ofNat (5 ^ n) * U3Sum n f := by
  let g : Vec5 n → Vec5 n → Int := fun h1 h2 => sumInt (allVec5 n) (fun x => deriv (deriv f h1) h2 x)
  have hU2 : U2Sum n f = sumInt (allVec5 n) (fun h1 => sumInt (allVec5 n) (fun h2 => (1 : Int) * g h1 h2)) := by
    unfold U2Sum; apply sumInt_congr; intro h1 _; apply sumInt_congr; intro h2 _; simp [g]
  have hcs := sumInt_double_cauchy_schwarz (allVec5 n) (allVec5 n) (fun _ _ => (1 : Int)) g
  rw [← hU2] at hcs
  have h1 : sumInt (allVec5 n) (fun _ => sumInt (allVec5 n) (fun _ => (1 : Int) * 1)) =
      Int.ofNat (5 ^ n) * Int.ofNat (5 ^ n) := by
    rw [sumInt_congr (fun _ _ => by rw [sumInt_const, allVec5_length, Int.mul_one]),
        sumInt_const, allVec5_length, Int.mul_one]
  rw [h1] at hcs
  have h2' : sumInt (allVec5 n) (fun h1 => sumInt (allVec5 n) (fun h2 => g h1 h2 * g h1 h2)) =
      U3Sum n f := by
    unfold U3Sum U2Sum
    apply sumInt_congr; intro h1 _
    apply sumInt_congr; intro h2 _
    exact sumInt_sq_eq_sum_shift (deriv (deriv f h1) h2)
  rw [h2'] at hcs
  exact hcs

/-- Helper: `Int` power monotonicity for nonnegative integers. -/
private theorem int_mul_le_mul_nonneg {a b c d : Int}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d := by
  have hb : 0 ≤ b := by omega
  have h1 : a * c ≤ b * c := Int.mul_le_mul_of_nonneg_right hab hc
  have h2 : b * c ≤ b * d := Int.mul_le_mul_of_nonneg_left hcd hb
  omega

/-- Helper: vector algebra `x + (d + h) = (x + d) + h`, `x + 2(d + h) = (x + 2d) + 2h`, etc. -/
private theorem vAdd_smul2_shift {n : Nat} (x d h : Vec5 n) :
    x + vSmul 2 (d + h) = (x + vSmul 2 d) + vSmul 2 h := by
  rw [vSmul_add, vAdd_assoc]

private theorem vAdd_smul3_shift {n : Nat} (x d h : Vec5 n) :
    x + vSmul 3 (d + h) = (x + vSmul 3 d) + vSmul 3 h := by
  rw [vSmul_add, vAdd_assoc]

private theorem vAdd_smul2_step {n : Nat} (x d : Vec5 n) :
    x + vSmul 2 d = (x + d) + d := by
  funext i; simp only [vAdd_apply, vSmul_apply]
  generalize x i = a; generalize d i = b; revert a b; decide

private theorem vAdd_smul3_step {n : Nat} (x d : Vec5 n) :
    x + vSmul 3 d = (x + d) + vSmul 2 d := by
  funext i; simp only [vAdd_apply, vSmul_apply]
  generalize x i = a; generalize d i = b; revert a b; decide

/-- **3-AP Generalized von Neumann over `F_5^n`:**
    `(Lambda3 n f0 f1 f2)^4 ≤ (5^n)^5 * B^8 * U2Sum n f2`. -/
theorem gvN_3ap_F5 {n : Nat} {B : Int} (_hB : 0 ≤ B)
    (f0 f1 f2 : Vec5 n → Int)
    (hb0 : ∀ x, -B ≤ f0 x ∧ f0 x ≤ B)
    (hb1 : ∀ x, -B ≤ f1 x ∧ f1 x ≤ B) :
    Lambda3 n f0 f1 f2 ^ 4 ≤
    Int.ofNat (5 ^ n) ^ 5 * B ^ 8 * U2Sum n f2 := by
  let N : Int := Int.ofNat (5 ^ n)
  have hN : 0 ≤ N := Int.natCast_nonneg _
  -- Step 1: CS in x to eliminate f0
  let R1 : Vec5 n → Int := fun x => sumInt (allVec5 n) (fun d => f1 (x + d) * f2 (x + vSmul 2 d))
  have hL : Lambda3 n f0 f1 f2 = sumInt (allVec5 n) (fun x => f0 x * R1 x) := by
    unfold Lambda3
    apply sumInt_congr; intro x _
    rw [← sumInt_mul_left]
    apply sumInt_congr; intro d _
    grind
  have hcs1 := sumInt_cauchy_schwarz (allVec5 n) f0 R1
  rw [← hL] at hcs1
  have hB0 : sumInt (allVec5 n) (fun x => f0 x * f0 x) ≤ N * (B * B) := by
    calc sumInt (allVec5 n) (fun x => f0 x * f0 x)
      _ ≤ sumInt (allVec5 n) (fun _ => B * B) :=
          sumInt_le_sumInt (fun x _ => int_sq_le_sq (hb0 x).1 (hb0 x).2)
      _ = N * (B * B) := by rw [sumInt_const, allVec5_length]
  let S1 : Int := sumInt (allVec5 n) (fun x => R1 x * R1 x)
  have hS1_nonneg : 0 ≤ S1 := sumInt_nonneg (fun x _ => sq_nonneg _)
  have hstep1 : Lambda3 n f0 f1 f2 * Lambda3 n f0 f1 f2 ≤ N * (B * B) * S1 :=
    Int.le_trans hcs1 (Int.mul_le_mul_of_nonneg_right hB0 hS1_nonneg)
  -- Rewrite S1 via shift h1 and change of variable y = x + d
  have hS1_eq : S1 = sumInt (allVec5 n) (fun h1 => sumInt (allVec5 n) (fun y =>
      deriv f1 h1 y * sumInt (allVec5 n) (fun d => deriv f2 (vSmul 2 h1) (y + d)))) := by
    dsimp only [S1, R1]
    have e1 : sumInt (allVec5 n) (fun x =>
        sumInt (allVec5 n) (fun d => f1 (x + d) * f2 (x + vSmul 2 d)) *
        sumInt (allVec5 n) (fun d => f1 (x + d) * f2 (x + vSmul 2 d))) =
        sumInt (allVec5 n) (fun x => sumInt (allVec5 n) (fun h1 => sumInt (allVec5 n) (fun d =>
          (f1 (x + d) * f2 (x + vSmul 2 d)) *
          (f1 (x + (d + h1)) * f2 (x + vSmul 2 (d + h1)))))) :=
      sumInt_congr (fun x _ => sumInt_sq_eq_sum_shift (fun d => f1 (x + d) * f2 (x + vSmul 2 d)))
    rw [e1, sumInt_comm]
    apply sumInt_congr; intro h1 _
    rw [sumInt_comm]
    have e2 : sumInt (allVec5 n) (fun d => sumInt (allVec5 n) (fun x =>
        (f1 (x + d) * f2 (x + vSmul 2 d)) *
        (f1 (x + (d + h1)) * f2 (x + vSmul 2 (d + h1))))) =
        sumInt (allVec5 n) (fun d => sumInt (allVec5 n) (fun y =>
          deriv f1 h1 y * deriv f2 (vSmul 2 h1) (y + d))) := by
      apply sumInt_congr; intro d _
      rw [← sumInt_add_right d (fun y => deriv f1 h1 y * deriv f2 (vSmul 2 h1) (y + d))]
      apply sumInt_congr; intro x _
      unfold deriv
      rw [← vAdd_assoc x d h1, vAdd_smul2_step x d, vAdd_smul2_shift x d h1, vAdd_smul2_step x d]
      grind
    rw [e2, sumInt_comm]
    apply sumInt_congr; intro y _
    rw [sumInt_mul_left]
  -- Step 2: CS in (h1, y) to eliminate deriv f1 h1 y
  let R2 : Vec5 n → Vec5 n → Int := fun h1 y => sumInt (allVec5 n) (fun d => deriv f2 (vSmul 2 h1) (y + d))
  have hcs2 := sumInt_double_cauchy_schwarz (allVec5 n) (allVec5 n) (deriv f1) R2
  rw [← hS1_eq] at hcs2
  have hB1 : sumInt (allVec5 n) (fun h1 => sumInt (allVec5 n) (fun y => deriv f1 h1 y * deriv f1 h1 y)) ≤
      N * N * (B * B * (B * B)) := by
    calc sumInt (allVec5 n) (fun h1 => sumInt (allVec5 n) (fun y => deriv f1 h1 y * deriv f1 h1 y))
      _ ≤ sumInt (allVec5 n) (fun _ => sumInt (allVec5 n) (fun _ => (B * B) * (B * B))) := by
          apply sumInt_le_sumInt; intro h1 _
          apply sumInt_le_sumInt; intro y _
          have hd := deriv_bound hb1 h1 y
          exact int_sq_le_sq hd.1 hd.2
      _ = N * N * (B * B * (B * B)) := by
          rw [sumInt_congr (fun _ _ => by rw [sumInt_const, allVec5_length]),
              sumInt_const, allVec5_length]
          grind
  have hR2_sq : sumInt (allVec5 n) (fun h1 => sumInt (allVec5 n) (fun y => R2 h1 y * R2 h1 y)) =
      N * U2Sum n f2 := by
    have e1 : sumInt (allVec5 n) (fun h1 => sumInt (allVec5 n) (fun y => R2 h1 y * R2 h1 y)) =
        sumInt (allVec5 n) (fun h1 => sumInt (allVec5 n) (fun y =>
          sumInt (allVec5 n) (fun h2 => sumInt (allVec5 n) (fun d =>
            deriv (deriv f2 (vSmul 2 h1)) h2 (y + d))))) := by
      apply sumInt_congr; intro h1 _; apply sumInt_congr; intro y _
      dsimp only [R2]
      rw [sumInt_sq_eq_sum_shift (fun d => deriv f2 (vSmul 2 h1) (y + d))]
      apply sumInt_congr; intro h2 _; apply sumInt_congr; intro d _
      unfold deriv; simp only [vAdd_assoc]
    rw [e1]
    have e2 : ∀ h1 : Vec5 n,
        sumInt (allVec5 n) (fun y => sumInt (allVec5 n) (fun h2 => sumInt (allVec5 n) (fun d =>
          deriv (deriv f2 (vSmul 2 h1)) h2 (y + d)))) =
        N * sumInt (allVec5 n) (fun h2 => sumInt (allVec5 n) (fun z =>
          deriv (deriv f2 (vSmul 2 h1)) h2 z)) := by
      intro h1
      rw [sumInt_comm]
      have ea : sumInt (allVec5 n) (fun h2 => sumInt (allVec5 n) (fun y => sumInt (allVec5 n) (fun d =>
          deriv (deriv f2 (vSmul 2 h1)) h2 (y + d)))) =
          sumInt (allVec5 n) (fun h2 => sumInt (allVec5 n) (fun d => sumInt (allVec5 n) (fun y =>
            deriv (deriv f2 (vSmul 2 h1)) h2 (y + d)))) :=
        sumInt_congr (fun h2 _ => sumInt_comm _ _ _)
      rw [ea]
      have eb : sumInt (allVec5 n) (fun h2 => sumInt (allVec5 n) (fun d => sumInt (allVec5 n) (fun y =>
          deriv (deriv f2 (vSmul 2 h1)) h2 (y + d)))) =
          sumInt (allVec5 n) (fun h2 => N * sumInt (allVec5 n) (fun z =>
            deriv (deriv f2 (vSmul 2 h1)) h2 z)) := by
        apply sumInt_congr; intro h2 _
        rw [sumInt_congr (fun d _ => sumInt_add_right d (deriv (deriv f2 (vSmul 2 h1)) h2)),
            sumInt_const, allVec5_length]
      rw [eb, sumInt_mul_left]
    rw [sumInt_congr (fun h1 _ => e2 h1), sumInt_mul_left]
    congr 1
    exact sumInt_smul 2 (by decide) (fun h1 => sumInt (allVec5 n) (fun h2 => sumInt (allVec5 n) (fun z =>
      deriv (deriv f2 h1) h2 z)))
  rw [hR2_sq] at hcs2
  have hNU2 : 0 ≤ N * U2Sum n f2 := Int.mul_nonneg hN (U2Sum_nonneg n f2)
  have hstep2 : S1 * S1 ≤ N * N * (B * B * (B * B)) * (N * U2Sum n f2) :=
    Int.le_trans hcs2 (Int.mul_le_mul_of_nonneg_right hB1 hNU2)
  -- Combine Step 1 and Step 2
  have hsq1 : (Lambda3 n f0 f1 f2 * Lambda3 n f0 f1 f2) * (Lambda3 n f0 f1 f2 * Lambda3 n f0 f1 f2) ≤
      (N * (B * B) * S1) * (N * (B * B) * S1) :=
    int_mul_le_mul_nonneg (sq_nonneg _) (sq_nonneg _) hstep1 hstep1
  have hNB4 : 0 ≤ N * (B * B) * (N * (B * B)) := sq_nonneg _
  have hcomb : (N * (B * B) * S1) * (N * (B * B) * S1) ≤
      N * (B * B) * (N * (B * B)) * (N * N * (B * B * (B * B)) * (N * U2Sum n f2)) := by
    have heq : (N * (B * B) * S1) * (N * (B * B) * S1) = (N * (B * B) * (N * (B * B))) * (S1 * S1) := by grind
    rw [heq]
    exact Int.mul_le_mul_of_nonneg_left hstep2 hNB4
  have hfin := Int.le_trans hsq1 hcomb
  have hlhs : Lambda3 n f0 f1 f2 ^ 4 =
      (Lambda3 n f0 f1 f2 * Lambda3 n f0 f1 f2) * (Lambda3 n f0 f1 f2 * Lambda3 n f0 f1 f2) := by grind
  have hrhs : N ^ 5 * B ^ 8 * U2Sum n f2 =
      N * (B * B) * (N * (B * B)) * (N * N * (B * B * (B * B)) * (N * U2Sum n f2)) := by grind
  rw [hlhs, hrhs]
  exact hfin

/-- **4-AP Generalized von Neumann over `F_5^n`:**
    `(Lambda4 n f0 f1 f2 f3)^8 ≤ (5^n)^12 * B^24 * U3Sum n f3`. -/
theorem gvN_4ap_F5 {n : Nat} {B : Int} (_hB : 0 ≤ B)
    (f0 f1 f2 f3 : Vec5 n → Int)
    (hb0 : ∀ x, -B ≤ f0 x ∧ f0 x ≤ B)
    (hb1 : ∀ x, -B ≤ f1 x ∧ f1 x ≤ B)
    (hb2 : ∀ x, -B ≤ f2 x ∧ f2 x ≤ B) :
    Lambda4 n f0 f1 f2 f3 ^ 8 ≤
    Int.ofNat (5 ^ n) ^ 12 * B ^ 24 * U3Sum n f3 := by
  let N : Int := Int.ofNat (5 ^ n)
  have hN : 0 ≤ N := Int.natCast_nonneg _
  -- Step 1: CS in x to eliminate f0
  let R1 : Vec5 n → Int := fun x =>
    sumInt (allVec5 n) (fun d => f1 (x + d) * f2 (x + vSmul 2 d) * f3 (x + vSmul 3 d))
  have hL : Lambda4 n f0 f1 f2 f3 = sumInt (allVec5 n) (fun x => f0 x * R1 x) := by
    unfold Lambda4
    apply sumInt_congr; intro x _
    rw [← sumInt_mul_left]
    apply sumInt_congr; intro d _
    grind
  have hcs1 := sumInt_cauchy_schwarz (allVec5 n) f0 R1
  rw [← hL] at hcs1
  have hB0 : sumInt (allVec5 n) (fun x => f0 x * f0 x) ≤ N * (B * B) := by
    calc sumInt (allVec5 n) (fun x => f0 x * f0 x)
      _ ≤ sumInt (allVec5 n) (fun _ => B * B) :=
          sumInt_le_sumInt (fun x _ => int_sq_le_sq (hb0 x).1 (hb0 x).2)
      _ = N * (B * B) := by rw [sumInt_const, allVec5_length]
  let S1 : Int := sumInt (allVec5 n) (fun x => R1 x * R1 x)
  have hS1_nonneg : 0 ≤ S1 := sumInt_nonneg (fun x _ => sq_nonneg _)
  have hstep1 : Lambda4 n f0 f1 f2 f3 * Lambda4 n f0 f1 f2 f3 ≤ N * (B * B) * S1 :=
    Int.le_trans hcs1 (Int.mul_le_mul_of_nonneg_right hB0 hS1_nonneg)
  -- Rewrite S1 via shift h1 and y = x + d
  let R2 : Vec5 n → Vec5 n → Int := fun h1 y =>
    sumInt (allVec5 n) (fun d => deriv f2 (vSmul 2 h1) (y + d) * deriv f3 (vSmul 3 h1) (y + vSmul 2 d))
  have hS1_eq : S1 = sumInt (allVec5 n) (fun h1 => sumInt (allVec5 n) (fun y => deriv f1 h1 y * R2 h1 y)) := by
    dsimp only [S1, R1, R2]
    have e1 : sumInt (allVec5 n) (fun x =>
        sumInt (allVec5 n) (fun d => f1 (x + d) * f2 (x + vSmul 2 d) * f3 (x + vSmul 3 d)) *
        sumInt (allVec5 n) (fun d => f1 (x + d) * f2 (x + vSmul 2 d) * f3 (x + vSmul 3 d))) =
        sumInt (allVec5 n) (fun x => sumInt (allVec5 n) (fun h1 => sumInt (allVec5 n) (fun d =>
          (f1 (x + d) * f2 (x + vSmul 2 d) * f3 (x + vSmul 3 d)) *
          (f1 (x + (d + h1)) * f2 (x + vSmul 2 (d + h1)) * f3 (x + vSmul 3 (d + h1)))))) :=
      sumInt_congr (fun x _ => sumInt_sq_eq_sum_shift (fun d => f1 (x + d) * f2 (x + vSmul 2 d) * f3 (x + vSmul 3 d)))
    rw [e1, sumInt_comm]
    apply sumInt_congr; intro h1 _
    rw [sumInt_comm]
    have e2 : sumInt (allVec5 n) (fun d => sumInt (allVec5 n) (fun x =>
        (f1 (x + d) * f2 (x + vSmul 2 d) * f3 (x + vSmul 3 d)) *
        (f1 (x + (d + h1)) * f2 (x + vSmul 2 (d + h1)) * f3 (x + vSmul 3 (d + h1))))) =
        sumInt (allVec5 n) (fun d => sumInt (allVec5 n) (fun y =>
          deriv f1 h1 y * (deriv f2 (vSmul 2 h1) (y + d) * deriv f3 (vSmul 3 h1) (y + vSmul 2 d)))) := by
      apply sumInt_congr; intro d _
      rw [← sumInt_add_right d (fun y =>
        deriv f1 h1 y * (deriv f2 (vSmul 2 h1) (y + d) * deriv f3 (vSmul 3 h1) (y + vSmul 2 d)))]
      apply sumInt_congr; intro x _
      unfold deriv
      rw [← vAdd_assoc x d h1, vAdd_smul2_shift x d h1, vAdd_smul3_shift x d h1,
          vAdd_smul2_step x d, vAdd_smul3_step x d]
      grind
    rw [e2, sumInt_comm]
    apply sumInt_congr; intro y _
    rw [sumInt_mul_left]
  -- Step 2: CS in (h1, y) to eliminate deriv f1 h1 y
  have hcs2 := sumInt_double_cauchy_schwarz (allVec5 n) (allVec5 n) (deriv f1) R2
  rw [← hS1_eq] at hcs2
  have hB1 : sumInt (allVec5 n) (fun h1 => sumInt (allVec5 n) (fun y => deriv f1 h1 y * deriv f1 h1 y)) ≤
      N * N * B ^ 4 := by
    calc sumInt (allVec5 n) (fun h1 => sumInt (allVec5 n) (fun y => deriv f1 h1 y * deriv f1 h1 y))
      _ ≤ sumInt (allVec5 n) (fun _ => sumInt (allVec5 n) (fun _ => (B * B) * (B * B))) := by
          apply sumInt_le_sumInt; intro h1 _
          apply sumInt_le_sumInt; intro y _
          have hd := deriv_bound hb1 h1 y
          exact int_sq_le_sq hd.1 hd.2
      _ = N * N * B ^ 4 := by
          rw [sumInt_congr (fun _ _ => by rw [sumInt_const, allVec5_length]),
              sumInt_const, allVec5_length]
          grind
  let S2 : Int := sumInt (allVec5 n) (fun h1 => sumInt (allVec5 n) (fun y => R2 h1 y * R2 h1 y))
  have hS2_nonneg : 0 ≤ S2 :=
    sumInt_nonneg (fun h1 _ => sumInt_nonneg (fun y _ => sq_nonneg _))
  have hstep2 : S1 * S1 ≤ N * N * B ^ 4 * S2 :=
    Int.le_trans hcs2 (Int.mul_le_mul_of_nonneg_right hB1 hS2_nonneg)
  -- Rewrite S2 via shift h2 and z = y + d
  let A2 : Vec5 n → Vec5 n → Vec5 n → Int := fun h1 h2 z => deriv (deriv f2 (vSmul 2 h1)) h2 z
  let R3 : Vec5 n → Vec5 n → Vec5 n → Int := fun h1 h2 z =>
    sumInt (allVec5 n) (fun d => deriv (deriv f3 (vSmul 3 h1)) (vSmul 2 h2) (z + d))
  have hS2_eq : S2 = sumInt (allVec5 n) (fun h1 => sumInt (allVec5 n) (fun h2 =>
      sumInt (allVec5 n) (fun z => A2 h1 h2 z * R3 h1 h2 z))) := by
    dsimp only [S2, R2, A2, R3]
    apply sumInt_congr; intro h1 _
    have e1 : sumInt (allVec5 n) (fun y =>
        sumInt (allVec5 n) (fun d => deriv f2 (vSmul 2 h1) (y + d) * deriv f3 (vSmul 3 h1) (y + vSmul 2 d)) *
        sumInt (allVec5 n) (fun d => deriv f2 (vSmul 2 h1) (y + d) * deriv f3 (vSmul 3 h1) (y + vSmul 2 d))) =
        sumInt (allVec5 n) (fun y => sumInt (allVec5 n) (fun h2 => sumInt (allVec5 n) (fun d =>
          (deriv f2 (vSmul 2 h1) (y + d) * deriv f3 (vSmul 3 h1) (y + vSmul 2 d)) *
          (deriv f2 (vSmul 2 h1) (y + (d + h2)) * deriv f3 (vSmul 3 h1) (y + vSmul 2 (d + h2)))))) :=
      sumInt_congr (fun y _ => sumInt_sq_eq_sum_shift (fun d =>
        deriv f2 (vSmul 2 h1) (y + d) * deriv f3 (vSmul 3 h1) (y + vSmul 2 d)))
    rw [e1, sumInt_comm]
    apply sumInt_congr; intro h2 _
    rw [sumInt_comm]
    have e2 : sumInt (allVec5 n) (fun d => sumInt (allVec5 n) (fun y =>
        (deriv f2 (vSmul 2 h1) (y + d) * deriv f3 (vSmul 3 h1) (y + vSmul 2 d)) *
        (deriv f2 (vSmul 2 h1) (y + (d + h2)) * deriv f3 (vSmul 3 h1) (y + vSmul 2 (d + h2))))) =
        sumInt (allVec5 n) (fun d => sumInt (allVec5 n) (fun z =>
          deriv (deriv f2 (vSmul 2 h1)) h2 z * deriv (deriv f3 (vSmul 3 h1)) (vSmul 2 h2) (z + d))) := by
      apply sumInt_congr; intro d _
      rw [← sumInt_add_right d (fun z =>
        deriv (deriv f2 (vSmul 2 h1)) h2 z * deriv (deriv f3 (vSmul 3 h1)) (vSmul 2 h2) (z + d))]
      apply sumInt_congr; intro y _
      unfold deriv
      rw [← vAdd_assoc y d h2, vAdd_smul2_shift y d h2, vAdd_smul2_step y d]
      grind
    rw [e2, sumInt_comm]
    apply sumInt_congr; intro z _
    rw [sumInt_mul_left]
  -- Step 3: CS in (h1, h2, z) to eliminate A2
  have hcs3 := sumInt_triple_cauchy_schwarz (allVec5 n) (allVec5 n) (allVec5 n) A2 R3
  rw [← hS2_eq] at hcs3
  have hB2 : sumInt (allVec5 n) (fun h1 => sumInt (allVec5 n) (fun h2 =>
      sumInt (allVec5 n) (fun z => A2 h1 h2 z * A2 h1 h2 z))) ≤ N ^ 3 * B ^ 8 := by
    calc sumInt (allVec5 n) (fun h1 => sumInt (allVec5 n) (fun h2 =>
        sumInt (allVec5 n) (fun z => A2 h1 h2 z * A2 h1 h2 z)))
      _ ≤ sumInt (allVec5 n) (fun _ => sumInt (allVec5 n) (fun _ =>
          sumInt (allVec5 n) (fun _ => (B * B * (B * B)) * (B * B * (B * B))))) := by
          apply sumInt_le_sumInt; intro h1 _
          apply sumInt_le_sumInt; intro h2 _
          apply sumInt_le_sumInt; intro z _
          have hd1 : ∀ u, -(B * B) ≤ deriv f2 (vSmul 2 h1) u ∧ deriv f2 (vSmul 2 h1) u ≤ B * B :=
            fun u => deriv_bound hb2 (vSmul 2 h1) u
          have hd2 := deriv_bound hd1 h2 z
          exact int_sq_le_sq hd2.1 hd2.2
      _ = N ^ 3 * B ^ 8 := by
          rw [sumInt_congr (fun _ _ => by
                rw [sumInt_congr (fun _ _ => by rw [sumInt_const, allVec5_length]),
                    sumInt_const, allVec5_length]),
              sumInt_const, allVec5_length]
          grind
  have hR3_sq : sumInt (allVec5 n) (fun h1 => sumInt (allVec5 n) (fun h2 =>
      sumInt (allVec5 n) (fun z => R3 h1 h2 z * R3 h1 h2 z))) = N * U3Sum n f3 := by
    have e1 : ∀ h1 h2 : Vec5 n,
        sumInt (allVec5 n) (fun z => R3 h1 h2 z * R3 h1 h2 z) =
        N * sumInt (allVec5 n) (fun h3 => sumInt (allVec5 n) (fun u =>
          deriv (deriv (deriv f3 (vSmul 3 h1)) (vSmul 2 h2)) h3 u)) := by
      intro h1 h2
      have ea : sumInt (allVec5 n) (fun z => R3 h1 h2 z * R3 h1 h2 z) =
          sumInt (allVec5 n) (fun z => sumInt (allVec5 n) (fun h3 => sumInt (allVec5 n) (fun d =>
            deriv (deriv (deriv f3 (vSmul 3 h1)) (vSmul 2 h2)) h3 (z + d)))) := by
        apply sumInt_congr; intro z _
        dsimp only [R3]
        rw [sumInt_sq_eq_sum_shift (fun d => deriv (deriv f3 (vSmul 3 h1)) (vSmul 2 h2) (z + d))]
        apply sumInt_congr; intro h3 _; apply sumInt_congr; intro d _
        unfold deriv; simp only [vAdd_assoc]
      rw [ea, sumInt_comm]
      have eb : sumInt (allVec5 n) (fun h3 => sumInt (allVec5 n) (fun z => sumInt (allVec5 n) (fun d =>
          deriv (deriv (deriv f3 (vSmul 3 h1)) (vSmul 2 h2)) h3 (z + d)))) =
          sumInt (allVec5 n) (fun h3 => N * sumInt (allVec5 n) (fun u =>
            deriv (deriv (deriv f3 (vSmul 3 h1)) (vSmul 2 h2)) h3 u)) := by
        apply sumInt_congr; intro h3 _
        rw [sumInt_comm, sumInt_congr (fun d _ => sumInt_add_right d _), sumInt_const, allVec5_length]
      rw [eb, sumInt_mul_left]
    rw [sumInt_congr (fun h1 _ => by
          rw [sumInt_congr (fun h2 _ => e1 h1 h2), sumInt_mul_left]),
        sumInt_mul_left]
    congr 1
    -- Bijections h1 ↦ 3•h1 and h2 ↦ 2•h2 (both nonzero in F_5!)
    have hinner2 : ∀ h1 : Vec5 n,
        sumInt (allVec5 n) (fun h2 => sumInt (allVec5 n) (fun h3 => sumInt (allVec5 n) (fun u =>
          deriv (deriv (deriv f3 (vSmul 3 h1)) (vSmul 2 h2)) h3 u))) =
        U2Sum n (deriv f3 (vSmul 3 h1)) := by
      intro h1
      exact sumInt_smul 2 (by decide) (fun h2 => sumInt (allVec5 n) (fun h3 =>
        sumInt (allVec5 n) (fun u => deriv (deriv (deriv f3 (vSmul 3 h1)) h2) h3 u)))
    rw [sumInt_congr (fun h1 _ => hinner2 h1)]
    exact sumInt_smul 3 (by decide) (fun h1 => U2Sum n (deriv f3 h1))
  rw [hR3_sq] at hcs3
  have hNU3 : 0 ≤ N * U3Sum n f3 := Int.mul_nonneg hN (U3Sum_nonneg n f3)
  have hstep3 : S2 * S2 ≤ N ^ 3 * B ^ 8 * (N * U3Sum n f3) :=
    Int.le_trans hcs3 (Int.mul_le_mul_of_nonneg_right hB2 hNU3)
  -- Combine Steps 1, 2, 3
  have hS1_4 : (S1 * S1) * (S1 * S1) ≤ (N * N * B ^ 4 * S2) * (N * N * B ^ 4 * S2) :=
    int_mul_le_mul_nonneg (sq_nonneg _) (sq_nonneg _) hstep2 hstep2
  have hC2_nonneg : 0 ≤ (N * N * B ^ 4) * (N * N * B ^ 4) := sq_nonneg _
  have hS1_4' : (S1 * S1) * (S1 * S1) ≤
      (N * N * B ^ 4) * (N * N * B ^ 4) * (N ^ 3 * B ^ 8 * (N * U3Sum n f3)) := by
    have heq : (N * N * B ^ 4 * S2) * (N * N * B ^ 4 * S2) =
        (N * N * B ^ 4) * (N * N * B ^ 4) * (S2 * S2) := by grind
    exact Int.le_trans hS1_4 (heq ▸ Int.mul_le_mul_of_nonneg_left hstep3 hC2_nonneg)
  have hL4 : (Lambda4 n f0 f1 f2 f3 * Lambda4 n f0 f1 f2 f3) *
      (Lambda4 n f0 f1 f2 f3 * Lambda4 n f0 f1 f2 f3) ≤
      (N * (B * B) * S1) * (N * (B * B) * S1) :=
    int_mul_le_mul_nonneg (sq_nonneg _) (sq_nonneg _) hstep1 hstep1
  have hL8 : Lambda4 n f0 f1 f2 f3 ^ 8 ≤
      ((N * (B * B) * S1) * (N * (B * B) * S1)) * ((N * (B * B) * S1) * (N * (B * B) * S1)) := by
    have hlhs : Lambda4 n f0 f1 f2 f3 ^ 8 =
        ((Lambda4 n f0 f1 f2 f3 * Lambda4 n f0 f1 f2 f3) *
         (Lambda4 n f0 f1 f2 f3 * Lambda4 n f0 f1 f2 f3)) *
        ((Lambda4 n f0 f1 f2 f3 * Lambda4 n f0 f1 f2 f3) *
         (Lambda4 n f0 f1 f2 f3 * Lambda4 n f0 f1 f2 f3)) := by grind
    rw [hlhs]
    exact int_mul_le_mul_nonneg (sq_nonneg _) (sq_nonneg _) hL4 hL4
  have hC1_nonneg : 0 ≤ (N * (B * B) * (N * (B * B))) * (N * (B * B) * (N * (B * B))) :=
    sq_nonneg _
  have hcomb : ((N * (B * B) * S1) * (N * (B * B) * S1)) * ((N * (B * B) * S1) * (N * (B * B) * S1)) ≤
      N ^ 12 * B ^ 24 * U3Sum n f3 := by
    have heq1 : ((N * (B * B) * S1) * (N * (B * B) * S1)) * ((N * (B * B) * S1) * (N * (B * B) * S1)) =
        ((N * (B * B) * (N * (B * B))) * (N * (B * B) * (N * (B * B)))) * ((S1 * S1) * (S1 * S1)) := by grind
    have heq2 : N ^ 12 * B ^ 24 * U3Sum n f3 =
        ((N * (B * B) * (N * (B * B))) * (N * (B * B) * (N * (B * B)))) *
        ((N * N * B ^ 4) * (N * N * B ^ 4) * (N ^ 3 * B ^ 8 * (N * U3Sum n f3))) := by grind
    rw [heq1, heq2]
    exact Int.mul_le_mul_of_nonneg_left hS1_4' hC1_nonneg
  exact Int.le_trans hL8 hcomb

/-- For a 4-AP-free set `A`, the only 4-APs in `A` are trivial (`d = 0`),
    so `Lambda4 n (scaledInd5 n A) ... = (5^n)^4 * |A|`. -/
theorem lambda4_of_fourAPFree {n : Nat} {A : Vec5 n → Bool} (hA : FourAPFree n A) :
    Lambda4 n (scaledInd5 n A) (scaledInd5 n A) (scaledInd5 n A) (scaledInd5 n A) =
    Int.ofNat (5 ^ n) ^ 4 * Int.ofNat (card5 n A) := by
  let N : Int := Int.ofNat (5 ^ n)
  have hinner : ∀ x : Vec5 n,
      sumInt (allVec5 n) (fun d =>
        scaledInd5 n A x * scaledInd5 n A (x + d) *
        scaledInd5 n A (x + vSmul 2 d) * scaledInd5 n A (x + vSmul 3 d)) =
      N ^ 4 * ind5 A x := by
    intro x
    have hterm : ∀ d ∈ allVec5 n,
        scaledInd5 n A x * scaledInd5 n A (x + d) *
        scaledInd5 n A (x + vSmul 2 d) * scaledInd5 n A (x + vSmul 3 d) =
        if d = 0 then N ^ 4 * ind5 A x else 0 := by
      intro d _
      by_cases hd : d = 0
      · subst hd
        have z2 : vSmul (2 : Fin 5) (0 : Vec5 n) = 0 := vSmul_zero 2
        have z3 : vSmul (3 : Fin 5) (0 : Vec5 n) = 0 := vSmul_zero 3
        rw [z2, z3, vAdd_zero]
        simp only [ite_true]
        unfold scaledInd5 ind5
        cases A x <;> simp <;> grind
      · simp only [hd, ite_false]
        unfold scaledInd5 ind5
        cases hx0 : A x
        · simp
        · cases hx1 : A (x + d)
          · simp
          · cases hx2 : A (x + vSmul 2 d)
            · simp
            · have hx3 := hA x d hd hx0 hx1 hx2
              simp [hx3]
    rw [sumInt_congr hterm]
    have hdelta : ∀ (l : List (Vec5 n)) (c : Int), l.Nodup →
        sumInt l (fun d => if d = 0 then c else 0) = if (0 : Vec5 n) ∈ l then c else 0 := by
      intro l c hl
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hl
        rw [sumInt_cons, ih hl.2]
        by_cases ha : a = 0
        · subst ha; simp [hl.1]
        · have hne : ((0 : Vec5 n) = a) = False := eq_false (fun h => ha h.symm)
          simp [ha, hne]
    rw [hdelta (allVec5 n) _ (allVec5_nodup n)]
    simp [mem_allVec5]
  unfold Lambda4
  rw [sumInt_congr (fun x _ => hinner x), sumInt_mul_left, sumInt_ind5]

/-- **4-AP-Free Sets Have Large Gowers `U^3` Norm on `F_5^n`:**
    If `A ⊆ F_5^n` is 4-AP-free with density `|A| ≥ 5^n / D` and `5^n ≥ 2 * D^3`,
    then `U3Sum n (bal5 n A) * (2^16 * D^32) ≥ (5^n)^12`. -/
theorem fourAPFree_large_U3 {n D : Nat} {A : Vec5 n → Bool}
    (hD : 1 ≤ D) (hA : FourAPFree n A)
    (hdens : 5 ^ n ≤ D * card5 n A) (hNbig : 2 * D ^ 3 ≤ 5 ^ n) :
    Int.ofNat (5 ^ n) ^ 12 ≤ U3Sum n (bal5 n A) * Int.ofNat (2 ^ 16 * D ^ 32) := by
  let N : Int := Int.ofNat (5 ^ n)
  let a : Int := Int.ofNat (card5 n A)
  let gA := scaledInd5 n A
  let f := bal5 n A
  let c : Vec5 n → Int := fun _ => a
  have hNpos : 0 < N := nat_pos_int (Nat.pow_pos (by omega))
  have hN : 0 ≤ N := by omega
  have ha : 0 ≤ a := Int.natCast_nonneg _
  have haN : a ≤ N := Int.ofNat_le.mpr (card5_le_pow n A)
  -- Telescoping identity: Lambda4(gA,gA,gA,gA) = Lambda4(c,c,c,c) + 0 + 0 + Lambda4(gA,gA,f,c) + Lambda4(gA,gA,gA,f)
  have htele : Lambda4 n gA gA gA gA =
      N * N * a ^ 4 + Lambda4 n gA gA f c + Lambda4 n gA gA gA f := by
    have hsplit : ∀ x d : Vec5 n,
        gA x * gA (x + d) * gA (x + vSmul 2 d) * gA (x + vSmul 3 d) =
        (a * a * a * a + f x * a * a * a + gA x * f (x + d) * a * a) +
        gA x * gA (x + d) * f (x + vSmul 2 d) * a +
        gA x * gA (x + d) * gA (x + vSmul 2 d) * f (x + vSmul 3 d) := by
      intro x d
      have e0 : gA x = a + f x := by dsimp only [f, bal5, gA, a]; omega
      have e1 : gA (x + d) = a + f (x + d) := by dsimp only [f, bal5, gA, a]; omega
      have e2 : gA (x + vSmul 2 d) = a + f (x + vSmul 2 d) := by dsimp only [f, bal5, gA, a]; omega
      have e3 : gA (x + vSmul 3 d) = a + f (x + vSmul 3 d) := by dsimp only [f, bal5, gA, a]; omega
      grind
    unfold Lambda4
    rw [sumInt_congr (fun x _ => sumInt_congr (fun d _ => hsplit x d))]
    rw [sumInt_congr (fun x _ => by rw [sumInt_add, sumInt_add]), sumInt_add, sumInt_add]
    have h0 : sumInt (allVec5 n) (fun x => sumInt (allVec5 n) (fun d =>
        a * a * a * a + f x * a * a * a + gA x * f (x + d) * a * a)) = N * N * a ^ 4 := by
      rw [sumInt_congr (fun x _ => by rw [sumInt_add, sumInt_add]), sumInt_add, sumInt_add]
      have t1 : sumInt (allVec5 n) (fun _ => sumInt (allVec5 n) (fun _ => a * a * a * a)) = N * N * a ^ 4 := by
        rw [sumInt_congr (fun _ _ => by rw [sumInt_const, allVec5_length]), sumInt_const, allVec5_length]
        grind
      have t2 : sumInt (allVec5 n) (fun x => sumInt (allVec5 n) (fun _ => f x * a * a * a)) = 0 := by
        rw [sumInt_congr (fun x _ => by rw [sumInt_const, allVec5_length]),
            sumInt_congr (fun x _ => show N * (f x * a * a * a) = (N * a * a * a) * f x by grind),
            sumInt_mul_left, sumInt_bal5, Int.mul_zero]
      have t3 : sumInt (allVec5 n) (fun x => sumInt (allVec5 n) (fun d => gA x * f (x + d) * a * a)) = 0 := by
        have hxi : ∀ x, sumInt (allVec5 n) (fun d => gA x * f (x + d) * a * a) = 0 := by
          intro x
          rw [sumInt_congr (fun d _ => show gA x * f (x + d) * a * a = (gA x * a * a) * f (d + x) by
                rw [vAdd_comm]; grind),
              sumInt_mul_left, sumInt_add_right x f, sumInt_bal5, Int.mul_zero]
        rw [sumInt_congr (fun x _ => hxi x), sumInt_const, Int.mul_zero]
      rw [t1, t2, t3]; omega
    rw [h0]
  rw [lambda4_of_fourAPFree hA] at htele
  -- Show 2 * N^4 * a ≤ N^2 * a^4
  have hDa : N ≤ Int.ofNat D * a := by
    have := Int.ofNat_le.mpr hdens
    simpa [N, a] using this
  have hN2D : 2 * Int.ofNat D ^ 3 ≤ N := by
    have := Int.ofNat_le.mpr hNbig
    have heq : Int.ofNat (2 * D ^ 3) = 2 * Int.ofNat D ^ 3 := by grind
    rw [← heq]; exact this
  have hDpos : (0 : Int) < Int.ofNat D := nat_pos_int (by omega)
  have hD3pos : (0 : Int) < Int.ofNat D ^ 3 := by
    have : 0 < Int.ofNat D * Int.ofNat D := Int.mul_pos hDpos hDpos
    have : 0 < Int.ofNat D * Int.ofNat D * Int.ofNat D := Int.mul_pos this hDpos
    grind
  have ha3 : 2 * N * N ≤ a * a * a := by
    have h1 : N * N * N ≤ (Int.ofNat D * a) * (Int.ofNat D * a) * (Int.ofNat D * a) := by
      have hsq : N * N ≤ (Int.ofNat D * a) * (Int.ofNat D * a) :=
        int_mul_le_mul_nonneg hN hN hDa hDa
      exact int_mul_le_mul_nonneg (Int.mul_nonneg hN hN) hN hsq hDa
    have h2 : 2 * Int.ofNat D ^ 3 * (N * N) ≤ N * N * N := by
      have := Int.mul_le_mul_of_nonneg_right hN2D (Int.mul_nonneg hN hN)
      grind
    have h3 : Int.ofNat D ^ 3 * (2 * N * N) ≤ Int.ofNat D ^ 3 * (a * a * a) := by grind
    exact Int.le_of_mul_le_mul_left h3 hD3pos
  have htriv : 2 * (N ^ 4 * a) ≤ N * N * a ^ 4 := by
    have h1 := Int.mul_le_mul_of_nonneg_right ha3 (Int.mul_nonneg (Int.mul_nonneg hN hN) ha)
    grind
  -- Therefore |Lambda4(gA,gA,f,c) + Lambda4(gA,gA,gA,f)| ≥ (1/2) N^2 a^4
  let T1 := Lambda4 n gA gA f c
  let T2 := Lambda4 n gA gA gA f
  have hsumT : N * N * a ^ 4 ≤ 2 * (-T1 - T2) := by
    have : N ^ 4 * a = N * N * a ^ 4 + T1 + T2 := htele
    omega
  -- Hence either (4 * T1)^2 ≥ (N^2 a^4)^2 or (4 * T2)^2 ≥ (N^2 a^4)^2
  have hmax : (N * N * a ^ 4) ^ 2 ≤ (4 * T1) ^ 2 ∨ (N * N * a ^ 4) ^ 2 ≤ (4 * T2) ^ 2 := by
    have hbig : N * N * a ^ 4 ≤ 4 * (-T1) ∨ N * N * a ^ 4 ≤ 4 * (-T2) := by omega
    have hnn : 0 ≤ N * N * a ^ 4 := by
      have : 0 ≤ a ^ 4 := by have := sq_nonneg (a * a); grind
      exact Int.mul_nonneg (Int.mul_nonneg hN hN) this
    rcases hbig with h1 | h2
    · left
      have := int_mul_le_mul_nonneg hnn hnn h1 h1
      grind
    · right
      have := int_mul_le_mul_nonneg hnn hnn h2 h2
      grind
  -- Bound both T1^8 and T2^8 by N^36 * U3Sum n f
  have hT2_8 : T2 ^ 8 ≤ N ^ 36 * U3Sum n f := by
    have h4 := gvN_4ap_F5 hN gA gA gA f (scaledInd5_bound n A) (scaledInd5_bound n A) (scaledInd5_bound n A)
    have hr : N ^ 12 * N ^ 24 * U3Sum n f = N ^ 36 * U3Sum n f := by grind
    rw [hr] at h4
    exact h4
  have hT1_8 : T1 ^ 8 ≤ N ^ 36 * U3Sum n f := by
    have hT1_eq : T1 = a * Lambda3 n gA gA f := by
      dsimp only [T1, Lambda4, Lambda3, c]
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro x _
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro d _
      grind
    have h3 := gvN_3ap_F5 hN gA gA f (scaledInd5_bound n A) (scaledInd5_bound n A)
    have hu23 := u2_sq_le_u3 n f
    have h3_nonneg : 0 ≤ Lambda3 n gA gA f ^ 4 := by
      have := sq_nonneg (Lambda3 n gA gA f * Lambda3 n gA gA f); grind
    have h3sq := int_mul_le_mul_nonneg h3_nonneg h3_nonneg h3 h3
    have hC3 : 0 ≤ (N ^ 5 * N ^ 8) * (N ^ 5 * N ^ 8) := sq_nonneg _
    have hL3_8 : Lambda3 n gA gA f ^ 8 ≤ N ^ 28 * U3Sum n f := by
      have hl : Lambda3 n gA gA f ^ 8 = Lambda3 n gA gA f ^ 4 * Lambda3 n gA gA f ^ 4 := by grind
      have hm : (N ^ 5 * N ^ 8 * U2Sum n f) * (N ^ 5 * N ^ 8 * U2Sum n f) ≤
          ((N ^ 5 * N ^ 8) * (N ^ 5 * N ^ 8)) * (N * N * U3Sum n f) := by
        have e : (N ^ 5 * N ^ 8 * U2Sum n f) * (N ^ 5 * N ^ 8 * U2Sum n f) =
            ((N ^ 5 * N ^ 8) * (N ^ 5 * N ^ 8)) * (U2Sum n f * U2Sum n f) := by grind
        rw [e]
        exact Int.mul_le_mul_of_nonneg_left hu23 hC3
      have hr : ((N ^ 5 * N ^ 8) * (N ^ 5 * N ^ 8)) * (N * N * U3Sum n f) = N ^ 28 * U3Sum n f := by grind
      rw [hl]; exact Int.le_trans h3sq (hr ▸ hm)
    have ha8 : a ^ 8 ≤ N ^ 8 := by
      have h2 := int_mul_le_mul_nonneg ha ha haN haN
      have h4 := int_mul_le_mul_nonneg (Int.mul_nonneg ha ha) (Int.mul_nonneg ha ha) h2 h2
      have h8 := int_mul_le_mul_nonneg (sq_nonneg (a * a)) (sq_nonneg (a * a)) h4 h4
      grind
    have ha8_nn : 0 ≤ a ^ 8 := by have := sq_nonneg (a ^ 4); grind
    have hL3_8_nn : 0 ≤ Lambda3 n gA gA f ^ 8 := by have := sq_nonneg (Lambda3 n gA gA f ^ 4); grind
    have hprod := int_mul_le_mul_nonneg ha8_nn hL3_8_nn ha8 hL3_8
    have heq1 : T1 ^ 8 = a ^ 8 * Lambda3 n gA gA f ^ 8 := by rw [hT1_eq]; grind
    have heq2 : N ^ 8 * (N ^ 28 * U3Sum n f) = N ^ 36 * U3Sum n f := by grind
    rw [heq1, ← heq2]
    exact hprod
  -- Raise hmax to the 4th power to get (N^2 a^4)^8 ≤ 4^8 * N^36 * U3Sum n f
  have h8bound : (N * N * a ^ 4) ^ 8 ≤ 2 ^ 16 * N ^ 36 * U3Sum n f := by
    have hraise : ∀ X : Int, (N * N * a ^ 4) ^ 2 ≤ (4 * X) ^ 2 → X ^ 8 ≤ N ^ 36 * U3Sum n f →
        (N * N * a ^ 4) ^ 8 ≤ 2 ^ 16 * N ^ 36 * U3Sum n f := by
      intro X hX2 hX8
      have hnn : 0 ≤ (N * N * a ^ 4) ^ 2 := by have := sq_nonneg (N * N * a ^ 4); grind
      have h4 := int_mul_le_mul_nonneg hnn hnn hX2 hX2
      have hnn4 : 0 ≤ (N * N * a ^ 4) ^ 2 * (N * N * a ^ 4) ^ 2 := Int.mul_nonneg hnn hnn
      have h8 := int_mul_le_mul_nonneg hnn4 hnn4 h4 h4
      have hl : (N * N * a ^ 4) ^ 8 = ((N * N * a ^ 4) ^ 2 * (N * N * a ^ 4) ^ 2) *
          ((N * N * a ^ 4) ^ 2 * (N * N * a ^ 4) ^ 2) := by grind
      have hr : ((4 * X) ^ 2 * (4 * X) ^ 2) * ((4 * X) ^ 2 * (4 * X) ^ 2) = 2 ^ 16 * X ^ 8 := by grind
      rw [hl]
      have hmid := Int.mul_le_mul_of_nonneg_left hX8 (by omega : (0 : Int) ≤ 2 ^ 16)
      have hfin : 2 ^ 16 * (N ^ 36 * U3Sum n f) = 2 ^ 16 * N ^ 36 * U3Sum n f := by grind
      exact Int.le_trans h8 (hr ▸ (hfin ▸ hmid))
    rcases hmax with h1 | h2
    · exact hraise T1 h1 hT1_8
    · exact hraise T2 h2 hT2_8
  -- Multiply by D^32 and use (D * a)^32 ≥ N^32, then cancel N^36 > 0
  have hDa32 : N ^ 32 ≤ (Int.ofNat D * a) ^ 32 := by
    have h2 := int_mul_le_mul_nonneg hN hN hDa hDa
    have h4 := int_mul_le_mul_nonneg (Int.mul_nonneg hN hN) (Int.mul_nonneg hN hN) h2 h2
    have h8 := int_mul_le_mul_nonneg (sq_nonneg (N * N)) (sq_nonneg (N * N)) h4 h4
    have h16 := int_mul_le_mul_nonneg (sq_nonneg (N * N * (N * N))) (sq_nonneg (N * N * (N * N))) h8 h8
    have h32 := int_mul_le_mul_nonneg (sq_nonneg _) (sq_nonneg _) h16 h16
    grind
  have hD32_nn : (0 : Int) ≤ Int.ofNat D ^ 32 := by
    have := sq_nonneg (Int.ofNat D ^ 16); grind
  have hmulD := Int.mul_le_mul_of_nonneg_left h8bound hD32_nn
  have hN16_nn : (0 : Int) ≤ N ^ 16 := by have := sq_nonneg (N ^ 8); grind
  have hlow : N ^ 48 ≤ Int.ofNat D ^ 32 * (N * N * a ^ 4) ^ 8 := by
    have h1 := Int.mul_le_mul_of_nonneg_left hDa32 hN16_nn
    grind
  have hcomb := Int.le_trans hlow hmulD
  have hN36_pos : (0 : Int) < N ^ 36 := by
    have h2 : 0 < N * N := Int.mul_pos hNpos hNpos
    have h4 : 0 < (N * N) * (N * N) := Int.mul_pos h2 h2
    have h8 : 0 < ((N * N) * (N * N)) * ((N * N) * (N * N)) := Int.mul_pos h4 h4
    have h16 : 0 < (((N * N) * (N * N)) * ((N * N) * (N * N))) * (((N * N) * (N * N)) * ((N * N) * (N * N))) := Int.mul_pos h8 h8
    have h32 := Int.mul_pos h16 h16
    have h36 := Int.mul_pos h32 h4
    grind
  have hcancel : N ^ 36 * N ^ 12 ≤ N ^ 36 * (U3Sum n f * Int.ofNat (2 ^ 16 * D ^ 32)) := by
    have hDnat : Int.ofNat (2 ^ 16 * D ^ 32) = 2 ^ 16 * Int.ofNat D ^ 32 := by grind
    rw [hDnat]; grind
  exact Int.le_of_mul_le_mul_left hcancel hN36_pos

/-! ============================================================================
    SECTION 2: EXACT DERIVATIVE-FOURIER U^3 IDENTITY & SELF-DUALITY OF W(h, w)
    ============================================================================ -/

/-- The spectral derivative weight `W f h ω = |dft (Δ_h f) ω|^2 ∈ Z[φ]`. -/
def W {n : Nat} (f : Vec5 n → Int) (h ω : Vec5 n) : ZPhi :=
  Zeta5.normSq (dft (fun x => Zeta5.ofInt (deriv f h x)) ω)

theorem W_nonneg {n : Nat} (f : Vec5 n → Int) (h ω : Vec5 n) : 0 ≤ W f h ω :=
  Zeta5.normSq_nonneg _

/-- Exact autocorrelation identity for any real-valued `g : Vec5 n → Int`:
    `ofZPhi (normSq (dft g ω)) = ∑_s (∑_x g(x) g(x + s)) * ω(dot ω s)`. -/
theorem normSq_dft_int_eq_auto {n : Nat} (g : Vec5 n → Int) (ω : Vec5 n) :
    Zeta5.ofZPhi (Zeta5.normSq (dft (fun x => Zeta5.ofInt (g x)) ω)) =
    Zeta5.sum (allVec5 n) (fun s =>
      Zeta5.ofInt (sumInt (allVec5 n) (fun x => deriv g s x)) * Zeta5.omega (dot ω s)) := by
  rw [← Zeta5.mul_conj_eq_ofZPhi_normSq]
  unfold dft
  rw [Zeta5.sum_conj, ← Zeta5.sum_mul_right]
  have h1 : Zeta5.sum (allVec5 n) (fun x =>
      (Zeta5.ofInt (g x) * Zeta5.omega (-(dot ω x))) *
      Zeta5.sum (allVec5 n) (fun y => Zeta5.conj (Zeta5.ofInt (g y) * Zeta5.omega (-(dot ω y))))) =
      Zeta5.sum (allVec5 n) (fun x => Zeta5.sum (allVec5 n) (fun y =>
        Zeta5.ofInt (g x * g y) * Zeta5.omega (dot ω (y - x)))) := by
    apply Zeta5.sum_congr; intro x _
    rw [← Zeta5.sum_mul_left]
    apply Zeta5.sum_congr; intro y _
    rw [Zeta5.conj_mul, Zeta5.conj_ofInt, ← Zeta5.omega_neg, f5_neg_neg]
    have hph : Zeta5.omega (-(dot ω x)) * Zeta5.omega (dot ω y) = Zeta5.omega (dot ω (y - x)) := by
      rw [← Zeta5.omega_add, dot_sub_right, f5_sub_eq_add_neg, f5_add_comm]
    rw [Zeta5.mul_assoc, Zeta5.mul_left_comm (Zeta5.omega (-(dot ω x))) (Zeta5.ofInt (g y)),
        ← Zeta5.mul_assoc, Zeta5.ofInt_mul, hph]
  rw [h1]
  have h2 : Zeta5.sum (allVec5 n) (fun x => Zeta5.sum (allVec5 n) (fun y =>
      Zeta5.ofInt (g x * g y) * Zeta5.omega (dot ω (y - x)))) =
      Zeta5.sum (allVec5 n) (fun x => Zeta5.sum (allVec5 n) (fun s =>
        Zeta5.ofInt (deriv g s x) * Zeta5.omega (dot ω s))) := by
    apply Zeta5.sum_congr; intro x _
    rw [← sumZeta5_add_right x (fun y => Zeta5.ofInt (g x * g y) * Zeta5.omega (dot ω (y - x)))]
    apply Zeta5.sum_congr; intro s _
    rw [vAdd_sub_cancel, vAdd_comm s x]
    rfl
  rw [h2, Zeta5.sum_comm]
  apply Zeta5.sum_congr; intro s _
  rw [← sumZeta5_ofInt, Zeta5.sum_mul_right]

/-- Exact Parseval identity for `U2Sum`:
    `5^n * U2Sum g = ∑_ω |dft g ω|^4`. -/
theorem u2_eq_sum_dft_fourth {n : Nat} (g : Vec5 n → Int) :
    ZPhi.ofNat (5 ^ n) * ZPhi.ofInt (U2Sum n g) =
    ZPhi.sum (allVec5 n) (fun ω =>
      Zeta5.normSq (dft (fun x => Zeta5.ofInt (g x)) ω) *
      Zeta5.normSq (dft (fun x => Zeta5.ofInt (g x)) ω)) := by
  let auto : Vec5 n → Zeta5 := fun s => Zeta5.ofInt (sumInt (allVec5 n) (fun x => deriv g s x))
  have hdft_auto : ∀ ω : Vec5 n,
      dft auto (-ω) = Zeta5.ofZPhi (Zeta5.normSq (dft (fun x => Zeta5.ofInt (g x)) ω)) := by
    intro ω
    rw [normSq_dft_int_eq_auto]
    unfold dft auto
    apply Zeta5.sum_congr; intro s _
    rw [dot_neg_left, f5_neg_neg]
  have hpars := parseval_f5 auto
  have hL : ZPhi.sum (allVec5 n) (fun ω => Zeta5.normSq (dft auto ω)) =
      ZPhi.sum (allVec5 n) (fun ω =>
        Zeta5.normSq (dft (fun x => Zeta5.ofInt (g x)) ω) *
        Zeta5.normSq (dft (fun x => Zeta5.ofInt (g x)) ω)) := by
    rw [← sumZPhi_bij (fun ω => -ω) (fun ω => -ω) vNeg_neg vNeg_neg]
    apply ZPhi.sum_congr; intro ω _
    rw [hdft_auto ω, Zeta5.normSq_ofZPhi]
  have hR : ZPhi.sum (allVec5 n) (fun s => Zeta5.normSq (auto s)) = ZPhi.ofInt (U2Sum n g) := by
    have hterm : ∀ s : Vec5 n,
        Zeta5.normSq (auto s) = ZPhi.ofInt (sumInt (allVec5 n) (fun h2 =>
          sumInt (allVec5 n) (fun x => deriv (deriv g s) h2 x))) := by
      intro s
      dsimp only [auto]
      rw [Zeta5.normSq_ofInt, sumInt_sq_eq_sum_shift (deriv g s)]; rfl
    rw [ZPhi.sum_congr (fun s _ => hterm s), sumZPhi_ofInt]
    rfl
  rw [hL, hR] at hpars
  exact hpars.symm

/-- **Exact Derivative-Fourier `U^3` Identity:**
    `5^n * U3Sum f = ∑_h ∑_ω W(f, h, ω)^2`. -/
theorem u3_eq_sum_W_sq {n : Nat} (f : Vec5 n → Int) :
    ZPhi.ofNat (5 ^ n) * ZPhi.ofInt (U3Sum n f) =
    ZPhi.sum (allVec5 n) (fun h => ZPhi.sum (allVec5 n) (fun ω => W f h ω * W f h ω)) := by
  unfold U3Sum W
  rw [← sumZPhi_ofInt, ← ZPhi.sum_mul_left]
  exact ZPhi.sum_congr (fun h _ => u2_eq_sum_dft_fourth (deriv f h))

/-- Parseval sum of `W f h ω` over `ω` for fixed `h`. -/
theorem sum_W_over_omega {n : Nat} (f : Vec5 n → Int) (h : Vec5 n) :
    ZPhi.sum (allVec5 n) (fun ω => W f h ω) =
    ZPhi.ofNat (5 ^ n) * ZPhi.ofInt (sumInt (allVec5 n) (fun x => deriv f h x * deriv f h x)) := by
  unfold W
  rw [parseval_f5]
  congr 1
  rw [ZPhi.sum_congr (fun x _ => Zeta5.normSq_ofInt (deriv f h x)), sumZPhi_ofInt]

theorem sum_W_over_omega_le {n : Nat} {f : Vec5 n → Int} {B : Int} (_hB : 0 ≤ B)
    (hf : ∀ x, -B ≤ f x ∧ f x ≤ B) (h : Vec5 n) :
    ZPhi.sum (allVec5 n) (fun ω => W f h ω) ≤ ZPhi.ofInt (Int.ofNat (5 ^ n) ^ 2 * B ^ 4) := by
  rw [sum_W_over_omega, ZPhi.ofNat_eq_ofInt, ← ZPhi.ofInt_mul, ZPhi.ofInt_le_ofInt_iff]
  have h1 : sumInt (allVec5 n) (fun x => deriv f h x * deriv f h x) ≤
      Int.ofNat (5 ^ n) * B ^ 4 := by
    calc sumInt (allVec5 n) (fun x => deriv f h x * deriv f h x)
      _ ≤ sumInt (allVec5 n) (fun _ => (B * B) * (B * B)) := by
          apply sumInt_le_sumInt; intro x _
          have hd := deriv_bound hf h x
          exact int_sq_le_sq hd.1 hd.2
      _ = Int.ofNat (5 ^ n) * B ^ 4 := by rw [sumInt_const, allVec5_length]; grind
  have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg (5 ^ n))
  grind

theorem W_le_bound {n : Nat} {f : Vec5 n → Int} {B : Int} (hB : 0 ≤ B)
    (hf : ∀ x, -B ≤ f x ∧ f x ≤ B) (h ω : Vec5 n) :
    W f h ω ≤ ZPhi.ofInt (Int.ofNat (5 ^ n) ^ 2 * B ^ 4) := by
  have hle : W f h ω ≤ ZPhi.sum (allVec5 n) (fun ω' => W f h ω') := by
    have haux : ∀ (l : List (Vec5 n)), ω ∈ l → (∀ x ∈ l, 0 ≤ W f h x) →
        W f h ω ≤ ZPhi.sum l (fun ω' => W f h ω') := by
      intro l hmem hnn
      induction l with
      | nil => cases hmem
      | cons a t ih =>
        rw [ZPhi.sum_cons]
        rcases List.mem_cons.mp hmem with rfl | ht
        · have ht0 : 0 ≤ ZPhi.sum t (fun ω' => W f h ω') :=
            ZPhi.sum_nonneg (fun x hx => hnn x (List.mem_cons_of_mem ω hx))
          have := ZPhi.add_le_add (ZPhi.le_refl (W f h ω)) ht0
          simpa [ZPhi.add_zero] using this
        · have ha0 : 0 ≤ W f h a := hnn a (List.mem_cons_self ..)
          have hti := ih ht (fun x hx => hnn x (List.mem_cons_of_mem a hx))
          have := ZPhi.add_le_add ha0 hti
          simpa [ZPhi.zero_add] using this
    exact haux (allVec5 n) (mem_allVec5 n ω) (fun x _ => W_nonneg f h x)
  exact ZPhi.le_trans hle (sum_W_over_omega_le hB hf h)

theorem sum_W_total_le {n : Nat} {f : Vec5 n → Int} {B : Int} (hB : 0 ≤ B)
    (hf : ∀ x, -B ≤ f x ∧ f x ≤ B) :
    ZPhi.sum (allVec5 n) (fun h => ZPhi.sum (allVec5 n) (fun ω => W f h ω)) ≤
    ZPhi.ofInt (Int.ofNat (5 ^ n) ^ 3 * B ^ 4) := by
  calc ZPhi.sum (allVec5 n) (fun h => ZPhi.sum (allVec5 n) (fun ω => W f h ω))
    _ ≤ ZPhi.sum (allVec5 n) (fun _ => ZPhi.ofInt (Int.ofNat (5 ^ n) ^ 2 * B ^ 4)) :=
        ZPhi.sum_le_sum (fun h _ => sum_W_over_omega_le hB hf h)
    _ = ZPhi.ofInt (Int.ofNat (5 ^ n) ^ 3 * B ^ 4) := by
        rw [ZPhi.sum_const, allVec5_length, ZPhi.ofNat_eq_ofInt, ← ZPhi.ofInt_mul]
        congr 1; grind

theorem U3Sum_le_bound {n : Nat} {f : Vec5 n → Int} {B : Int} (_hB : 0 ≤ B)
    (hf : ∀ x, -B ≤ f x ∧ f x ≤ B) :
    U3Sum n f ≤ Int.ofNat (5 ^ n) ^ 4 * B ^ 8 := by
  unfold U3Sum U2Sum
  calc sumInt (allVec5 n) (fun h1 => sumInt (allVec5 n) (fun h2 => sumInt (allVec5 n) (fun h3 =>
        sumInt (allVec5 n) (fun x => deriv (deriv (deriv f h1) h2) h3 x))))
    _ ≤ sumInt (allVec5 n) (fun _ => sumInt (allVec5 n) (fun _ => sumInt (allVec5 n) (fun _ =>
        sumInt (allVec5 n) (fun _ => B ^ 8)))) := by
        apply sumInt_le_sumInt; intro h1 _
        apply sumInt_le_sumInt; intro h2 _
        apply sumInt_le_sumInt; intro h3 _
        apply sumInt_le_sumInt; intro x _
        have hd1 : ∀ u, -(B * B) ≤ deriv f h1 u ∧ deriv f h1 u ≤ B * B := fun u => deriv_bound hf h1 u
        have hd2 : ∀ u, -(B * B * (B * B)) ≤ deriv (deriv f h1) h2 u ∧
            deriv (deriv f h1) h2 u ≤ B * B * (B * B) := fun u => deriv_bound hd1 h2 u
        have hd3 := deriv_bound hd2 h3 x
        have heq : (B * B * (B * B)) * (B * B * (B * B)) = B ^ 8 := by grind
        rw [heq] at hd3
        exact hd3.2
    _ = Int.ofNat (5 ^ n) ^ 4 * B ^ 8 := by
        rw [sumInt_congr (fun _ _ => by
              rw [sumInt_congr (fun _ _ => by
                    rw [sumInt_congr (fun _ _ => by rw [sumInt_const, allVec5_length]),
                        sumInt_const, allVec5_length]),
                  sumInt_const, allVec5_length]),
            sumInt_const, allVec5_length]
        grind

/-- **Exact Self-Duality of `W(f, h, ω)`:**
    `5^n * W(f, s, ξ) = ∑_{h, ω} W(f, h, ω) * ω(dot ξ h - dot ω s)`. -/
theorem weight_self_dual {n : Nat} (f : Vec5 n → Int) (s ξ : Vec5 n) :
    Zeta5.ofInt (Int.ofNat (5 ^ n)) * Zeta5.ofZPhi (W f s ξ) =
    Zeta5.sum (allVec5 n) (fun h => Zeta5.sum (allVec5 n) (fun ω =>
      Zeta5.ofZPhi (W f h ω) * Zeta5.omega (dot ξ h - dot ω s))) := by
  let T : Vec5 n → Vec5 n → Int := fun h t => sumInt (allVec5 n) (fun x => deriv (deriv f h) t x)
  have hTsym : ∀ h t, T h t = T t h := by
    intro h t
    dsimp only [T]
    apply sumInt_congr; intro x _
    unfold deriv
    rw [vAdd_assoc x t h, vAdd_comm t h, ← vAdd_assoc]
    grind
  have hW_T : ∀ h ω, Zeta5.ofZPhi (W f h ω) =
      Zeta5.sum (allVec5 n) (fun t => Zeta5.ofInt (T h t) * Zeta5.omega (dot ω t)) :=
    fun h ω => normSq_dft_int_eq_auto (deriv f h) ω
  -- Expand RHS using hW_T and apply character orthogonality in ω
  have hinner : ∀ h : Vec5 n,
      Zeta5.sum (allVec5 n) (fun ω => Zeta5.ofZPhi (W f h ω) * Zeta5.omega (dot ξ h - dot ω s)) =
      Zeta5.ofInt (Int.ofNat (5 ^ n)) * (Zeta5.ofInt (T h s) * Zeta5.omega (dot ξ h)) := by
    intro h
    have e1 : Zeta5.sum (allVec5 n) (fun ω => Zeta5.ofZPhi (W f h ω) * Zeta5.omega (dot ξ h - dot ω s)) =
        Zeta5.sum (allVec5 n) (fun ω => Zeta5.sum (allVec5 n) (fun t =>
          (Zeta5.ofInt (T h t) * Zeta5.omega (dot ξ h)) * Zeta5.omega (dot (t - s) ω))) := by
      apply Zeta5.sum_congr; intro ω _
      rw [hW_T h ω, ← Zeta5.sum_mul_right]
      apply Zeta5.sum_congr; intro t _
      have hph : Zeta5.omega (dot ω t) * Zeta5.omega (dot ξ h - dot ω s) =
          Zeta5.omega (dot ξ h) * Zeta5.omega (dot (t - s) ω) := by
        rw [← Zeta5.omega_add, ← Zeta5.omega_add, dot_sub_left, dot_comm t ω, dot_comm s ω]
        congr 1
        generalize dot ω t = a; generalize dot ξ h = b; generalize dot ω s = c
        revert a b c; decide
      rw [Zeta5.mul_assoc, hph, ← Zeta5.mul_assoc]
    rw [e1, Zeta5.sum_comm]
    have e2 : Zeta5.sum (allVec5 n) (fun t => Zeta5.sum (allVec5 n) (fun ω =>
        (Zeta5.ofInt (T h t) * Zeta5.omega (dot ξ h)) * Zeta5.omega (dot (t - s) ω))) =
        Zeta5.sum (allVec5 n) (fun t =>
          (Zeta5.ofInt (T h t) * Zeta5.omega (dot ξ h)) *
          if t - s = 0 then Zeta5.ofInt (Int.ofNat (5 ^ n)) else 0) := by
      apply Zeta5.sum_congr; intro t _
      rw [Zeta5.sum_mul_left, char_orthog]
    rw [e2]
    rw [← sumZeta5_add_right s (fun t =>
      (Zeta5.ofInt (T h t) * Zeta5.omega (dot ξ h)) *
      if t - s = 0 then Zeta5.ofInt (Int.ofNat (5 ^ n)) else 0)]
    have e3 : Zeta5.sum (allVec5 n) (fun z =>
        (Zeta5.ofInt (T h (z + s)) * Zeta5.omega (dot ξ h)) *
        if (z + s) - s = 0 then Zeta5.ofInt (Int.ofNat (5 ^ n)) else 0) =
        Zeta5.sum (allVec5 n) (fun z =>
          if z = 0 then (Zeta5.ofInt (T h (0 + s)) * Zeta5.omega (dot ξ h)) *
            Zeta5.ofInt (Int.ofNat (5 ^ n)) else 0) := by
      apply Zeta5.sum_congr; intro z _
      rw [vAdd_sub_cancel]
      by_cases hz : z = 0
      · subst hz; simp
      · simp [hz, Zeta5.mul_zero]
    rw [e3]
    have hdelta : ∀ (l : List (Vec5 n)) (c : Zeta5), l.Nodup →
        Zeta5.sum l (fun z => if z = 0 then c else 0) = if (0 : Vec5 n) ∈ l then c else 0 := by
      intro l c hl
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hl
        rw [Zeta5.sum_cons, ih hl.2]
        by_cases ha : a = 0
        · subst ha; simp [hl.1, Zeta5.add_zero]
        · have hne : ((0 : Vec5 n) = a) = False := eq_false (fun h => ha h.symm)
          simp [ha, hne, Zeta5.zero_add]
    rw [hdelta (allVec5 n) _ (allVec5_nodup n)]
    simp [mem_allVec5, vZero_add, Zeta5.mul_comm]
  rw [Zeta5.sum_congr (fun h _ => hinner h), Zeta5.sum_mul_left, hW_T s ξ]
  congr 1
  apply Zeta5.sum_congr; intro h _
  rw [hTsym h s]

/-! ============================================================================
    SECTION 3: WEIGHTED COMPLEX CAUCHY-SCHWARZ & PHASE-GRAPH ADDITIVE ENERGY
    ============================================================================ -/

private theorem conj_ofZPhi (z : ZPhi) : Zeta5.conj (Zeta5.ofZPhi z) = Zeta5.ofZPhi z := by
  apply Zeta5.ext <;> simp [Zeta5.ofZPhi] <;> omega

/-- **Zero-square-root weighted Cauchy-Schwarz in `Z[zeta_5]`:**
    For nonnegative weights `w : α → ZPhi` and values `c : α → Zeta5`,
    `|∑ w_x c_x|^2 ≤ (∑ w_x) * (∑ w_x |c_x|^2)`. -/
theorem zeta5_weighted_cauchy_schwarz {α : Type} (l : List α) (w : α → ZPhi) (c : α → Zeta5)
    (hw : ∀ x ∈ l, 0 ≤ w x) :
    Zeta5.normSq (Zeta5.sum l (fun x => Zeta5.ofZPhi (w x) * c x)) ≤
    ZPhi.sum l w * ZPhi.sum l (fun x => w x * Zeta5.normSq (c x)) := by
  apply ZPhi.le_of_ofInt_mul_le (by omega : (0 : Int) < 2)
  apply ZPhi.le_of_sub_nonneg
  have hdouble :
      ZPhi.ofInt 2 * (ZPhi.sum l w * ZPhi.sum l (fun x => w x * Zeta5.normSq (c x))) -
      ZPhi.ofInt 2 * Zeta5.normSq (Zeta5.sum l (fun x => Zeta5.ofZPhi (w x) * c x)) =
      ZPhi.sum l (fun x => ZPhi.sum l (fun y => (w x * w y) * Zeta5.normSq (c x - c y))) := by
    apply Zeta5.ofZPhi_injective
    rw [Zeta5.ofZPhi_sub, Zeta5.ofZPhi_mul, Zeta5.ofZPhi_mul, Zeta5.ofZPhi_mul]
    rw [← Zeta5.sum_ofZPhi l (fun x => ZPhi.sum l (fun y => (w x * w y) * Zeta5.normSq (c x - c y)))]
    have hinner : ∀ x,
        Zeta5.ofZPhi (ZPhi.sum l (fun y => (w x * w y) * Zeta5.normSq (c x - c y))) =
        Zeta5.sum l (fun y =>
          Zeta5.ofZPhi (w x) * (Zeta5.ofZPhi (w y) * (c y * Zeta5.conj (c y))) +
          Zeta5.ofZPhi (w y) * (Zeta5.ofZPhi (w x) * (c x * Zeta5.conj (c x))) -
          (Zeta5.ofZPhi (w x) * c x) * Zeta5.conj (Zeta5.ofZPhi (w y) * c y) -
          (Zeta5.ofZPhi (w y) * c y) * Zeta5.conj (Zeta5.ofZPhi (w x) * c x)) := by
      intro x
      rw [← Zeta5.sum_ofZPhi]
      apply Zeta5.sum_congr; intro y _
      rw [Zeta5.ofZPhi_mul, Zeta5.ofZPhi_mul, ← Zeta5.mul_conj_eq_ofZPhi_normSq,
          Zeta5.conj_sub, Zeta5.mul_sub, Zeta5.sub_mul, Zeta5.sub_mul,
          Zeta5.conj_mul, Zeta5.conj_mul, conj_ofZPhi, conj_ofZPhi]
      let hwx := Zeta5.ofZPhi (w x)
      let hwy := Zeta5.ofZPhi (w y)
      change (hwx * hwy) * ((c x * Zeta5.conj (c x) - c y * Zeta5.conj (c x)) -
                             (c x * Zeta5.conj (c y) - c y * Zeta5.conj (c y))) =
             hwx * (hwy * (c y * Zeta5.conj (c y))) +
             hwy * (hwx * (c x * Zeta5.conj (c x))) -
             (hwx * c x) * (hwy * Zeta5.conj (c y)) -
             (hwy * c y) * (hwx * Zeta5.conj (c x))
      have d1 : (hwx * hwy) * (c x * Zeta5.conj (c x)) = hwy * (hwx * (c x * Zeta5.conj (c x))) := by
        rw [Zeta5.mul_comm hwx hwy, Zeta5.mul_assoc]
      have d2 : (hwx * hwy) * (c y * Zeta5.conj (c y)) = hwx * (hwy * (c y * Zeta5.conj (c y))) := by
        rw [Zeta5.mul_assoc]
      have d3 : (hwx * hwy) * (c x * Zeta5.conj (c y)) = (hwx * c x) * (hwy * Zeta5.conj (c y)) := by
        rw [Zeta5.mul_assoc, Zeta5.mul_left_comm hwy (c x), ← Zeta5.mul_assoc]
      have d4 : (hwx * hwy) * (c y * Zeta5.conj (c x)) = (hwy * c y) * (hwx * Zeta5.conj (c x)) := by
        rw [Zeta5.mul_comm hwx hwy, Zeta5.mul_assoc, Zeta5.mul_left_comm hwx (c y), ← Zeta5.mul_assoc]
      rw [Zeta5.mul_sub, Zeta5.mul_sub, Zeta5.mul_sub, d1, d2, d3, d4]
      apply Zeta5.ext <;> simp <;> omega
    rw [Zeta5.sum_congr (fun x _ => hinner x)]
    have hsplit : ∀ x,
        Zeta5.sum l (fun y =>
          Zeta5.ofZPhi (w x) * (Zeta5.ofZPhi (w y) * (c y * Zeta5.conj (c y))) +
          Zeta5.ofZPhi (w y) * (Zeta5.ofZPhi (w x) * (c x * Zeta5.conj (c x))) -
          (Zeta5.ofZPhi (w x) * c x) * Zeta5.conj (Zeta5.ofZPhi (w y) * c y) -
          (Zeta5.ofZPhi (w y) * c y) * Zeta5.conj (Zeta5.ofZPhi (w x) * c x)) =
        Zeta5.ofZPhi (w x) * Zeta5.sum l (fun y => Zeta5.ofZPhi (w y) * (c y * Zeta5.conj (c y))) +
        Zeta5.sum l (fun y => Zeta5.ofZPhi (w y)) * (Zeta5.ofZPhi (w x) * (c x * Zeta5.conj (c x))) -
        (Zeta5.ofZPhi (w x) * c x) * Zeta5.conj (Zeta5.sum l (fun y => Zeta5.ofZPhi (w y) * c y)) -
        Zeta5.sum l (fun y => Zeta5.ofZPhi (w y) * c y) * Zeta5.conj (Zeta5.ofZPhi (w x) * c x) := by
      intro x
      rw [Zeta5.sum_sub, Zeta5.sum_sub, Zeta5.sum_add,
          Zeta5.sum_mul_left, Zeta5.sum_mul_right, Zeta5.sum_mul_left, Zeta5.sum_mul_right, ← Zeta5.sum_conj]
    rw [Zeta5.sum_congr (fun x _ => hsplit x), Zeta5.sum_sub, Zeta5.sum_sub, Zeta5.sum_add,
        Zeta5.sum_mul_right, Zeta5.sum_mul_left, Zeta5.sum_mul_right, Zeta5.sum_mul_left, ← Zeta5.sum_conj]
    have hW1 : Zeta5.ofZPhi (ZPhi.sum l w) = Zeta5.sum l (fun x => Zeta5.ofZPhi (w x)) :=
      (Zeta5.sum_ofZPhi l w).symm
    have hW2 : Zeta5.ofZPhi (ZPhi.sum l (fun x => w x * Zeta5.normSq (c x))) =
        Zeta5.sum l (fun x => Zeta5.ofZPhi (w x) * (c x * Zeta5.conj (c x))) := by
      rw [← Zeta5.sum_ofZPhi]
      exact Zeta5.sum_congr (fun x _ => by rw [Zeta5.ofZPhi_mul, ← Zeta5.mul_conj_eq_ofZPhi_normSq])
    rw [hW1, hW2, ← Zeta5.mul_conj_eq_ofZPhi_normSq, Zeta5.ofZPhi_ofInt]
    have h2 : ∀ z : Zeta5, Zeta5.ofInt 2 * z = z + z := by intro z; apply Zeta5.ext <;> simp <;> omega
    rw [h2, h2]
    apply Zeta5.ext <;> simp <;> omega
  rw [hdouble]
  apply ZPhi.sum_nonneg; intro x hx
  apply ZPhi.sum_nonneg; intro y hy
  exact ZPhi.mul_nonneg (ZPhi.mul_nonneg (hw x hx) (hw y hy)) (Zeta5.normSq_nonneg _)

/-- Exact additive energy of the phase graph `Γ = {(h, φ h) : h ∈ H} ⊆ F_5^n × F_5^n`. -/
def addEnergyPair {n : Nat} (H : List (Vec5 n)) (φ : Vec5 n → Vec5 n) : Nat :=
  H.foldl (fun acc1 h1 =>
    H.foldl (fun acc2 h2 =>
      H.foldl (fun acc3 h3 =>
        H.foldl (fun acc4 h4 =>
          acc4 + if h1 + h2 = h3 + h4 ∧ φ h1 + φ h2 = φ h3 + φ h4 then 1 else 0)
          acc3) acc2) acc1) 0

private theorem foldl_nat_shift {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (init + f a), ih (0 + f a)]; omega

theorem addEnergyPair_eq_sumInt {n : Nat} (H : List (Vec5 n)) (φ : Vec5 n → Vec5 n) :
    Int.ofNat (addEnergyPair H φ) =
    sumInt H (fun h1 => sumInt H (fun h2 => sumInt H (fun h3 => sumInt H (fun h4 =>
      if h1 + h2 = h3 + h4 ∧ φ h1 + φ h2 = φ h3 + φ h4 then 1 else 0)))) := by
  have hfold_int : ∀ {α : Type} (l : List α) (g : α → Nat),
      Int.ofNat (l.foldl (fun acc x => acc + g x) 0) = sumInt l (fun x => Int.ofNat (g x)) := by
    intro α l g
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.foldl_cons, Nat.zero_add, sumInt_cons]
      rw [foldl_nat_shift t g (g a), ← ih]; grind
  have hfold_eq : ∀ {α : Type} (l : List α) (step : Nat → α → Nat) (g : α → Nat),
      (∀ acc x, step acc x = acc + g x) →
      ∀ init, l.foldl step init = init + l.foldl (fun acc x => acc + g x) 0 := by
    intro α l step g hstep
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init; simp only [List.foldl_cons, hstep, Nat.zero_add]
      rw [ih (init + g a), foldl_nat_shift t g (g a)]; omega
  unfold addEnergyPair
  have e4 : ∀ acc3 h1 h2 h3,
      H.foldl (fun acc4 h4 => acc4 + if h1 + h2 = h3 + h4 ∧ φ h1 + φ h2 = φ h3 + φ h4 then 1 else 0) acc3 =
      acc3 + H.foldl (fun acc4 h4 => acc4 + if h1 + h2 = h3 + h4 ∧ φ h1 + φ h2 = φ h3 + φ h4 then 1 else 0) 0 :=
    fun acc3 h1 h2 h3 => foldl_nat_shift H _ acc3
  have e3 : ∀ acc2 h1 h2,
      H.foldl (fun acc3 h3 => H.foldl (fun acc4 h4 => acc4 + if h1 + h2 = h3 + h4 ∧ φ h1 + φ h2 = φ h3 + φ h4 then 1 else 0) acc3) acc2 =
      acc2 + H.foldl (fun acc3 h3 => acc3 + H.foldl (fun acc4 h4 => acc4 + if h1 + h2 = h3 + h4 ∧ φ h1 + φ h2 = φ h3 + φ h4 then 1 else 0) 0) 0 :=
    fun acc2 h1 h2 => hfold_eq H _ _ (fun a x => e4 a h1 h2 x) acc2
  have e2 : ∀ acc1 h1,
      H.foldl (fun acc2 h2 => H.foldl (fun acc3 h3 => H.foldl (fun acc4 h4 => acc4 + if h1 + h2 = h3 + h4 ∧ φ h1 + φ h2 = φ h3 + φ h4 then 1 else 0) acc3) acc2) acc1 =
      acc1 + H.foldl (fun acc2 h2 => acc2 + H.foldl (fun acc3 h3 => acc3 + H.foldl (fun acc4 h4 => acc4 + if h1 + h2 = h3 + h4 ∧ φ h1 + φ h2 = φ h3 + φ h4 then 1 else 0) 0) 0) 0 :=
    fun acc1 h1 => hfold_eq H _ _ (fun a x => e3 a h1 x) acc1
  rw [hfold_eq H _ _ (fun a x => e2 a x) 0, Nat.zero_add, hfold_int]
  apply sumInt_congr; intro h1 _
  rw [hfold_int]; apply sumInt_congr; intro h2 _
  rw [hfold_int]; apply sumInt_congr; intro h3 _
  rw [hfold_int]; apply sumInt_congr; intro h4 _
  split <;> rfl

/-- Exact Fourier identity for phase-graph additive energy:
    `∑_{s, ξ} |∑_{h ∈ H} ω(dot (φ h) s - dot ξ h)|^4 = (5^n)^2 * E(Γ)`. -/
theorem sum_fourth_eq_addEnergyPair {n : Nat} (H : List (Vec5 n)) (φ : Vec5 n → Vec5 n) :
    ZPhi.sum (allVec5 n) (fun s => ZPhi.sum (allVec5 n) (fun ξ =>
      Zeta5.normSq (Zeta5.sum H (fun h => Zeta5.omega (dot (φ h) s - dot ξ h))) *
      Zeta5.normSq (Zeta5.sum H (fun h => Zeta5.omega (dot (φ h) s - dot ξ h))))) =
    ZPhi.ofInt (Int.ofNat (5 ^ n) * Int.ofNat (5 ^ n) * Int.ofNat (addEnergyPair H φ)) := by
  apply Zeta5.ofZPhi_injective
  rw [← Zeta5.sum_ofZPhi]
  have hterm : ∀ s ξ : Vec5 n,
      Zeta5.ofZPhi (Zeta5.normSq (Zeta5.sum H (fun h => Zeta5.omega (dot (φ h) s - dot ξ h))) *
                    Zeta5.normSq (Zeta5.sum H (fun h => Zeta5.omega (dot (φ h) s - dot ξ h)))) =
      Zeta5.sum H (fun h1 => Zeta5.sum H (fun h2 => Zeta5.sum H (fun h3 => Zeta5.sum H (fun h4 =>
        Zeta5.omega (dot ((φ h1 + φ h2) - (φ h3 + φ h4)) s) *
        Zeta5.omega (dot ((h3 + h4) - (h1 + h2)) ξ))))) := by
    intro s ξ
    let C := Zeta5.sum H (fun h => Zeta5.omega (dot (φ h) s - dot ξ h))
    rw [Zeta5.ofZPhi_mul, ← Zeta5.mul_conj_eq_ofZPhi_normSq]
    have hC2 : C * C = Zeta5.sum H (fun h1 => Zeta5.sum H (fun h2 =>
        Zeta5.omega (dot (φ h1 + φ h2) s - dot (h1 + h2) ξ))) := by
      dsimp only [C]
      rw [← Zeta5.sum_mul_right]
      apply Zeta5.sum_congr; intro h1 _
      rw [← Zeta5.sum_mul_left]
      apply Zeta5.sum_congr; intro h2 _
      rw [← Zeta5.omega_add, dot_add_left, dot_add_left, dot_comm ξ h1, dot_comm ξ h2]
      congr 1
      generalize dot (φ h1) s = a; generalize dot h1 ξ = b
      generalize dot (φ h2) s = c; generalize dot h2 ξ = d
      revert a b c d; decide
    have h4 : (C * Zeta5.conj C) * (C * Zeta5.conj C) = (C * C) * Zeta5.conj (C * C) := by
      rw [Zeta5.conj_mul, Zeta5.mul_assoc, Zeta5.mul_left_comm (Zeta5.conj C) C, ← Zeta5.mul_assoc]
    rw [h4, hC2, Zeta5.sum_conj, ← Zeta5.sum_mul_right]
    apply Zeta5.sum_congr; intro h1 _
    rw [← Zeta5.sum_mul_right]
    apply Zeta5.sum_congr; intro h2 _
    rw [← Zeta5.sum_mul_left]
    apply Zeta5.sum_congr; intro h3 _
    rw [Zeta5.sum_conj, ← Zeta5.sum_mul_left]
    apply Zeta5.sum_congr; intro h4 _
    rw [← Zeta5.omega_neg, ← Zeta5.omega_add, ← Zeta5.omega_add, dot_sub_left, dot_sub_left]
    congr 1
    generalize dot (φ h1 + φ h2) s = a; generalize dot (h1 + h2) ξ = b
    generalize dot (φ h3 + φ h4) s = c; generalize dot (h3 + h4) ξ = d
    revert a b c d; decide
  have hL1 : Zeta5.sum (allVec5 n) (fun s => Zeta5.ofZPhi (ZPhi.sum (allVec5 n) (fun ξ =>
      Zeta5.normSq (Zeta5.sum H (fun h => Zeta5.omega (dot (φ h) s - dot ξ h))) *
      Zeta5.normSq (Zeta5.sum H (fun h => Zeta5.omega (dot (φ h) s - dot ξ h)))))) =
      Zeta5.sum (allVec5 n) (fun s => Zeta5.sum (allVec5 n) (fun ξ =>
        Zeta5.sum H (fun h1 => Zeta5.sum H (fun h2 => Zeta5.sum H (fun h3 => Zeta5.sum H (fun h4 =>
          Zeta5.omega (dot ((φ h1 + φ h2) - (φ h3 + φ h4)) s) *
          Zeta5.omega (dot ((h3 + h4) - (h1 + h2)) ξ))))))) := by
    apply Zeta5.sum_congr; intro s _
    rw [← Zeta5.sum_ofZPhi]
    exact Zeta5.sum_congr (fun ξ _ => hterm s ξ)
  rw [hL1]
  -- Pull h1, h2, h3, h4 out of ξ, then out of s
  have hswapξ : ∀ s : Vec5 n,
      Zeta5.sum (allVec5 n) (fun ξ =>
        Zeta5.sum H (fun h1 => Zeta5.sum H (fun h2 => Zeta5.sum H (fun h3 => Zeta5.sum H (fun h4 =>
          Zeta5.omega (dot ((φ h1 + φ h2) - (φ h3 + φ h4)) s) *
          Zeta5.omega (dot ((h3 + h4) - (h1 + h2)) ξ)))))) =
      Zeta5.sum H (fun h1 => Zeta5.sum H (fun h2 => Zeta5.sum H (fun h3 => Zeta5.sum H (fun h4 =>
        Zeta5.omega (dot ((φ h1 + φ h2) - (φ h3 + φ h4)) s) *
        if (h3 + h4) - (h1 + h2) = 0 then Zeta5.ofInt (Int.ofNat (5 ^ n)) else 0)))) := by
    intro s
    rw [Zeta5.sum_comm]; apply Zeta5.sum_congr; intro h1 _
    rw [Zeta5.sum_comm]; apply Zeta5.sum_congr; intro h2 _
    rw [Zeta5.sum_comm]; apply Zeta5.sum_congr; intro h3 _
    rw [Zeta5.sum_comm]; apply Zeta5.sum_congr; intro h4 _
    rw [Zeta5.sum_mul_left, char_orthog]
  rw [Zeta5.sum_congr (fun s _ => hswapξ s)]
  have hRfin : ∀ h1 h2 h3 h4 : Vec5 n,
      Zeta5.sum (allVec5 n) (fun s =>
        Zeta5.omega (dot ((φ h1 + φ h2) - (φ h3 + φ h4)) s) *
        if (h3 + h4) - (h1 + h2) = 0 then Zeta5.ofInt (Int.ofNat (5 ^ n)) else 0) =
      Zeta5.ofInt (Int.ofNat (5 ^ n) * Int.ofNat (5 ^ n)) *
      Zeta5.ofInt (if h1 + h2 = h3 + h4 ∧ φ h1 + φ h2 = φ h3 + φ h4 then 1 else 0) := by
    intro h1 h2 h3 h4
    rw [Zeta5.sum_mul_right, char_orthog]
    have hsub_iff : ∀ u v : Vec5 n, u - v = 0 ↔ u = v := by
      intro u v; constructor
      · intro h; calc u = (u - v) + v := (vSub_add_cancel u v).symm
          _ = 0 + v := by rw [h]
          _ = v := vZero_add v
      · intro h; subst h; funext i; simp only [vSub_apply, vZero_apply]
        generalize u i = a; revert a; decide
    by_cases h12 : (h3 + h4) - (h1 + h2) = 0
    · have h12eq : h1 + h2 = h3 + h4 := ((hsub_iff _ _).mp h12).symm
      by_cases hφ : (φ h1 + φ h2) - (φ h3 + φ h4) = 0
      · have hφeq : φ h1 + φ h2 = φ h3 + φ h4 := (hsub_iff _ _).mp hφ
        simp only [h12, hφ, ite_true]
        simp only [h12eq, hφeq, and_self, ite_true]
        rw [← Zeta5.ofInt_mul]
        change Zeta5.ofInt _ = Zeta5.ofInt _ * 1
        rw [Zeta5.mul_one]
      · have hφne : ¬(φ h1 + φ h2 = φ h3 + φ h4) := fun h => hφ ((hsub_iff _ _).mpr h)
        simp only [h12, hφ, ite_true, ite_false]
        simp only [h12eq, hφne, and_false, ite_false]
        change 0 * _ = _ * 0
        rw [Zeta5.zero_mul, Zeta5.mul_zero]
    · have h12ne : ¬(h1 + h2 = h3 + h4) := fun h => h12 ((hsub_iff _ _).mpr h.symm)
      simp only [h12, ite_false]
      simp only [h12ne, false_and, ite_false]
      change _ * 0 = _ * 0
      rw [Zeta5.mul_zero, Zeta5.mul_zero]
  have hswaps :
      Zeta5.sum (allVec5 n) (fun s =>
        Zeta5.sum H (fun h1 => Zeta5.sum H (fun h2 => Zeta5.sum H (fun h3 => Zeta5.sum H (fun h4 =>
          Zeta5.omega (dot ((φ h1 + φ h2) - (φ h3 + φ h4)) s) *
          if (h3 + h4) - (h1 + h2) = 0 then Zeta5.ofInt (Int.ofNat (5 ^ n)) else 0))))) =
      Zeta5.sum H (fun h1 => Zeta5.sum H (fun h2 => Zeta5.sum H (fun h3 => Zeta5.sum H (fun h4 =>
        Zeta5.ofInt (Int.ofNat (5 ^ n) * Int.ofNat (5 ^ n)) *
        Zeta5.ofInt (if h1 + h2 = h3 + h4 ∧ φ h1 + φ h2 = φ h3 + φ h4 then 1 else 0))))) := by
    rw [Zeta5.sum_comm]; apply Zeta5.sum_congr; intro h1 _
    rw [Zeta5.sum_comm]; apply Zeta5.sum_congr; intro h2 _
    rw [Zeta5.sum_comm]; apply Zeta5.sum_congr; intro h3 _
    rw [Zeta5.sum_comm]; apply Zeta5.sum_congr; intro h4 _
    exact hRfin h1 h2 h3 h4
  rw [hswaps]
  have hpull :
      Zeta5.sum H (fun h1 => Zeta5.sum H (fun h2 => Zeta5.sum H (fun h3 => Zeta5.sum H (fun h4 =>
        Zeta5.ofInt (Int.ofNat (5 ^ n) * Int.ofNat (5 ^ n)) *
        Zeta5.ofInt (if h1 + h2 = h3 + h4 ∧ φ h1 + φ h2 = φ h3 + φ h4 then 1 else 0))))) =
      Zeta5.ofInt (Int.ofNat (5 ^ n) * Int.ofNat (5 ^ n)) *
      Zeta5.ofInt (Int.ofNat (addEnergyPair H φ)) := by
    rw [addEnergyPair_eq_sumInt, ← sumZeta5_ofInt]
    rw [← Zeta5.sum_mul_left]; apply Zeta5.sum_congr; intro h1 _
    rw [← sumZeta5_ofInt, ← Zeta5.sum_mul_left]; apply Zeta5.sum_congr; intro h2 _
    rw [← sumZeta5_ofInt, ← Zeta5.sum_mul_left]; apply Zeta5.sum_congr; intro h3 _
    rw [← sumZeta5_ofInt, ← Zeta5.sum_mul_left]
  rw [hpull, Zeta5.ofZPhi_ofInt, ← Zeta5.ofInt_mul]

/-- Pure integer/Nat cancellation helper for `u3_to_phase_graph_energy`. -/
private theorem energy_cancel_helper (N B M hlen E : Nat)
    (hN : 0 < N) (hB : 0 < B) (_hM : 0 < M) (hSize : N ≤ 2 * M * hlen)
    (hchain :
      (ZPhi.ofInt (Int.ofNat hlen * (Int.ofNat N ^ 3 * Int.ofNat B ^ 4)) *
       ZPhi.ofInt (Int.ofNat hlen * (Int.ofNat N ^ 3 * Int.ofNat B ^ 4))) *
      (ZPhi.ofInt (Int.ofNat hlen * (Int.ofNat N ^ 3 * Int.ofNat B ^ 4)) *
       ZPhi.ofInt (Int.ofNat hlen * (Int.ofNat N ^ 3 * Int.ofNat B ^ 4))) ≤
      ((ZPhi.ofNat (2 * M) * ZPhi.ofNat (2 * M)) * (ZPhi.ofNat (2 * M) * ZPhi.ofNat (2 * M))) *
      ZPhi.ofInt (Int.ofNat N ^ 13 * Int.ofNat B ^ 16 * Int.ofNat E)) :
    hlen ^ 3 ≤ 32 * M ^ 5 * E := by
  let Ni : Int := Int.ofNat N
  let Bi : Int := Int.ofNat B
  let Mi : Int := Int.ofNat M
  let Hi : Int := Int.ofNat hlen
  let Ei : Int := Int.ofNat E
  have hNpos : 0 < Ni := nat_pos_int hN
  have hBpos : 0 < Bi := nat_pos_int hB
  have hL_int :
      (ZPhi.ofInt (Hi * (Ni ^ 3 * Bi ^ 4)) * ZPhi.ofInt (Hi * (Ni ^ 3 * Bi ^ 4))) *
      (ZPhi.ofInt (Hi * (Ni ^ 3 * Bi ^ 4)) * ZPhi.ofInt (Hi * (Ni ^ 3 * Bi ^ 4))) =
      ZPhi.ofInt (Hi ^ 4 * (Ni ^ 12 * Bi ^ 16)) := by
    simp only [← ZPhi.ofInt_mul]; congr 1; grind
  have hR_int :
      ((ZPhi.ofNat (2 * M) * ZPhi.ofNat (2 * M)) * (ZPhi.ofNat (2 * M) * ZPhi.ofNat (2 * M))) *
      ZPhi.ofInt (Ni ^ 13 * Bi ^ 16 * Ei) =
      ZPhi.ofInt ((16 * Mi ^ 4 * Ni * Ei) * (Ni ^ 12 * Bi ^ 16)) := by
    rw [ZPhi.ofNat_eq_ofInt]; simp only [← ZPhi.ofInt_mul]
    congr 1
    have h2M : Int.ofNat (2 * M) = 2 * Mi := Int.natCast_mul 2 M
    rw [h2M]; grind
  rw [hL_int, hR_int, ZPhi.ofInt_le_ofInt_iff] at hchain
  have hN12B16_pos : 0 < Ni ^ 12 * Bi ^ 16 := by
    have hN2 : 0 < Ni * Ni := Int.mul_pos hNpos hNpos
    have hN4 : 0 < (Ni * Ni) * (Ni * Ni) := Int.mul_pos hN2 hN2
    have hN12 : 0 < ((Ni * Ni) * (Ni * Ni)) * (((Ni * Ni) * (Ni * Ni)) * ((Ni * Ni) * (Ni * Ni))) :=
      Int.mul_pos hN4 (Int.mul_pos hN4 hN4)
    have hB2 : 0 < Bi * Bi := Int.mul_pos hBpos hBpos
    have hB4 : 0 < (Bi * Bi) * (Bi * Bi) := Int.mul_pos hB2 hB2
    have hB8 : 0 < ((Bi * Bi) * (Bi * Bi)) * ((Bi * Bi) * (Bi * Bi)) := Int.mul_pos hB4 hB4
    have hB16 : 0 < (((Bi * Bi) * (Bi * Bi)) * ((Bi * Bi) * (Bi * Bi))) *
                    (((Bi * Bi) * (Bi * Bi)) * ((Bi * Bi) * (Bi * Bi))) :=
      Int.mul_pos hB8 hB8
    have hprod := Int.mul_pos hN12 hB16
    grind
  have hH4 : Hi ^ 4 ≤ 16 * Mi ^ 4 * Ni * Ei := Int.le_of_mul_le_mul_right hchain hN12B16_pos
  have hHpos : 0 < Hi := by
    have hHgt : 0 < hlen := by
      by_cases hz : hlen = 0
      · rw [hz, Nat.mul_zero] at hSize; omega
      · omega
    exact nat_pos_int hHgt
  have hNle : Ni ≤ 2 * Mi * Hi := by
    have hle := Int.ofNat_le.mpr hSize
    simpa [Ni, Mi, Hi, Int.ofNat_eq_natCast, Int.natCast_mul] using hle
  have hH4' : Hi * Hi ^ 3 ≤ Hi * (32 * Mi ^ 5 * Ei) := by
    have hM4 : 0 ≤ Mi ^ 4 := by
      have h4 := sq_nonneg (Mi * Mi)
      have : Mi ^ 4 = (Mi * Mi) * (Mi * Mi) := by grind
      rw [this]; exact h4
    have h16_nn : 0 ≤ 16 * Mi ^ 4 * Ei :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) hM4) (Int.natCast_nonneg E)
    have hm := Int.mul_le_mul_of_nonneg_left hNle h16_nn
    have hl : Hi * Hi ^ 3 = Hi ^ 4 := by rw [Int.mul_comm, ← Int.pow_succ]
    have hmid : 16 * Mi ^ 4 * Ni * Ei = (16 * Mi ^ 4 * Ei) * Ni :=
      Int.mul_right_comm (16 * Mi ^ 4) Ni Ei
    have hr : (16 * Mi ^ 4 * Ei) * (2 * Mi * Hi) = Hi * (32 * Mi ^ 5 * Ei) := by
      have hM5 : Mi ^ 5 = Mi ^ 4 * Mi := Int.pow_succ Mi 4
      rw [hM5]; grind
    rw [hmid] at hH4
    rw [hr] at hm
    rw [hl]
    exact Int.le_trans hH4 hm
  have hH3 := Int.le_of_mul_le_mul_left hH4' hHpos
  apply Int.ofNat_le.mp
  change Int.ofNat (hlen ^ 3) ≤ Int.ofNat (32 * M ^ 5 * E)
  have e1 : Int.ofNat (hlen ^ 3) = Hi ^ 3 := Int.natCast_pow hlen 3
  have e2 : Int.ofNat (32 * M ^ 5 * E) = 32 * Mi ^ 5 * Ei := by
    change ((32 * M ^ 5 * E : Nat) : Int) = 32 * Mi ^ 5 * Ei
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_pow]
    rfl
  rw [e1, e2]; exact hH3

/-- **Phase-Graph Additive Energy Extraction from Large Gowers `U^3`:**
    Given `f : Vec5 n → Int` bounded by `B ≥ 1` with `U3Sum n f * M ≥ (5^n)^4 * B^8`,
    there exist a duplicate-free set of popular shifts `H ⊆ F_5^n` and a frequency
    selector `φ : F_5^n → F_5^n` such that:
      1. `2 * M * H.length ≥ 5^n`
      2. `∀ h ∈ H, (5^n)^2 * B^4 ≤ (2 * M) * W f h (φ h)`
      3. `32 * M^5 * addEnergyPair H φ ≥ H.length^3`. -/
theorem u3_to_phase_graph_energy {n B M : Nat} {f : Vec5 n → Int}
    (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hf : ∀ x, -Int.ofNat B ≤ f x ∧ f x ≤ Int.ofNat B)
    (hU3 : Int.ofNat (5 ^ n) ^ 4 * Int.ofNat B ^ 8 ≤ U3Sum n f * Int.ofNat M) :
    ∃ (H : List (Vec5 n)) (φ : Vec5 n → Vec5 n),
      H.Nodup ∧
      5 ^ n ≤ 2 * M * H.length ∧
      (∀ h ∈ H, ZPhi.ofInt (Int.ofNat (5 ^ n) ^ 2 * Int.ofNat B ^ 4) ≤ ZPhi.ofNat (2 * M) * W f h (φ h)) ∧
      H.length ^ 3 ≤ 32 * M ^ 5 * addEnergyPair H φ := by
  let N : Int := Int.ofNat (5 ^ n)
  let Bi : Int := Int.ofNat B
  let Mi : Int := Int.ofNat M
  have hNpos : 0 < N := nat_pos_int (Nat.pow_pos (by omega))
  have hBpos : 0 < Bi := nat_pos_int (by omega)
  have hMpos : 0 < Mi := nat_pos_int (by omega)
  have hBi : 0 ≤ Bi := by omega
  -- 1. For each h, pick φ(h) maximizing W f h ω over allVec5 n
  have hmax_ex : ∀ h : Vec5 n, ∃ ω ∈ allVec5 n, ∀ ω' ∈ allVec5 n, W f h ω' ≤ W f h ω :=
    fun h => ZPhi.exists_max_mem (allVec5 n) (allVec5_ne_nil n) (W f h)
  let φ : Vec5 n → Vec5 n := fun h => Classical.choose (hmax_ex h)
  have hφ_max : ∀ h ω : Vec5 n, W f h ω ≤ W f h (φ h) := fun h ω =>
    (Classical.choose_spec (hmax_ex h)).2 ω (mem_allVec5 n ω)
  -- 2. Show ∑_h W f h (φ h) ≥ N^3 * B^4 / M, i.e., M * ∑_h W f h (φ h) ≥ N^3 * B^4
  have hsum_phi : ZPhi.ofInt (N ^ 3 * Bi ^ 4) ≤ ZPhi.ofNat M * ZPhi.sum (allVec5 n) (fun h => W f h (φ h)) := by
    have hWsq_le : ∀ h : Vec5 n,
        ZPhi.sum (allVec5 n) (fun ω => W f h ω * W f h ω) ≤
        ZPhi.ofInt (N ^ 2 * Bi ^ 4) * W f h (φ h) := by
      intro h
      calc ZPhi.sum (allVec5 n) (fun ω => W f h ω * W f h ω)
        _ ≤ ZPhi.sum (allVec5 n) (fun ω => W f h ω * W f h (φ h)) :=
            ZPhi.sum_le_sum (fun ω _ => ZPhi.mul_le_mul_of_nonneg_left (W_nonneg f h ω) (hφ_max h ω))
        _ = ZPhi.sum (allVec5 n) (fun ω => W f h ω) * W f h (φ h) := ZPhi.sum_mul_right _ _ _
        _ ≤ ZPhi.ofInt (N ^ 2 * Bi ^ 4) * W f h (φ h) :=
            ZPhi.mul_le_mul_of_nonneg_right (W_nonneg f h (φ h)) (sum_W_over_omega_le hBi hf h)
    have htot1 : ZPhi.ofInt (N ^ 5 * Bi ^ 8) ≤
        ZPhi.ofNat M * ZPhi.sum (allVec5 n) (fun h => ZPhi.sum (allVec5 n) (fun ω => W f h ω * W f h ω)) := by
      rw [← u3_eq_sum_W_sq, ZPhi.ofNat_eq_ofInt, ZPhi.ofNat_eq_ofInt,
          ← ZPhi.ofInt_mul, ← ZPhi.ofInt_mul, ZPhi.ofInt_le_ofInt_iff]
      have := Int.mul_le_mul_of_nonneg_left hU3 (by omega : 0 ≤ N)
      grind
    have htot2 : ZPhi.ofNat M * ZPhi.sum (allVec5 n) (fun h => ZPhi.sum (allVec5 n) (fun ω => W f h ω * W f h ω)) ≤
        ZPhi.ofInt (N ^ 2 * Bi ^ 4) * (ZPhi.ofNat M * ZPhi.sum (allVec5 n) (fun h => W f h (φ h))) := by
      have hsum_le := ZPhi.sum_le_sum (l := allVec5 n) (fun h _ => hWsq_le h)
      rw [ZPhi.sum_mul_left] at hsum_le
      have hM_nn : 0 ≤ ZPhi.ofNat M := by
        rw [ZPhi.ofNat_eq_ofInt]
        exact ZPhi.zero_le_of_nonneg (ZPhi.nonneg_ofInt (Int.natCast_nonneg M))
      have hmul := ZPhi.mul_le_mul_of_nonneg_left hM_nn hsum_le
      rw [ZPhi.mul_left_comm] at hmul
      exact hmul
    have hcomb := ZPhi.le_trans htot1 htot2
    have hN2B4_pos : 0 < N ^ 2 * Bi ^ 4 := by
      have h1 : 0 < N * N := Int.mul_pos hNpos hNpos
      have h2 : 0 < Bi * Bi := Int.mul_pos hBpos hBpos
      have h3 : 0 < (Bi * Bi) * (Bi * Bi) := Int.mul_pos h2 h2
      have h4 := Int.mul_pos h1 h3
      grind
    apply ZPhi.le_of_ofInt_mul_le hN2B4_pos
    have hl : ZPhi.ofInt (N ^ 2 * Bi ^ 4) * ZPhi.ofInt (N ^ 3 * Bi ^ 4) = ZPhi.ofInt (N ^ 5 * Bi ^ 8) := by
      rw [← ZPhi.ofInt_mul]; congr 1; grind
    rw [hl]; exact hcomb
  -- 3. Define popular shift set H = {h : N^2 * B^4 ≤ (2*M) * W f h (φ h)}
  let thresh : ZPhi := ZPhi.ofInt (N ^ 2 * Bi ^ 4)
  let isPop : Vec5 n → Bool := fun h => decide (thresh ≤ ZPhi.ofNat (2 * M) * W f h (φ h))
  let H : List (Vec5 n) := (allVec5 n).filter isPop
  have hH_nodup : H.Nodup := (allVec5_nodup n).filter isPop
  have hH_pop : ∀ h ∈ H, thresh ≤ ZPhi.ofNat (2 * M) * W f h (φ h) := by
    intro h hh
    have hmem := List.mem_filter.mp hh
    exact of_decide_eq_true hmem.2
  -- Show 2 * M * ∑_{h ∈ H} W f h (φ h) ≥ N^3 * B^4, hence 2 * M * |H| ≥ 5^n
  have hsplit_sum : ∀ (l : List (Vec5 n)) (p : Vec5 n → Bool) (g : Vec5 n → ZPhi),
      ZPhi.sum l g = ZPhi.sum (l.filter p) g + ZPhi.sum (l.filter (fun x => !p x)) g := by
    intro l p g
    induction l with
    | nil => simp [ZPhi.add_zero]
    | cons a t ih =>
      rw [ZPhi.sum_cons, List.filter_cons, List.filter_cons, ih]
      cases p a
      · simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true, ZPhi.sum_cons]
        rw [← ZPhi.add_assoc, ZPhi.add_comm (g a), ZPhi.add_assoc, ZPhi.add_comm (ZPhi.sum _ g)]
      · simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false, ZPhi.sum_cons, ZPhi.add_assoc]
  have hnonpop : ZPhi.ofNat (2 * M) * ZPhi.sum ((allVec5 n).filter (fun h => !isPop h)) (fun h => W f h (φ h)) ≤
      ZPhi.ofInt (N ^ 3 * Bi ^ 4) := by
    rw [← ZPhi.sum_mul_left]
    calc ZPhi.sum ((allVec5 n).filter (fun h => !isPop h)) (fun h => ZPhi.ofNat (2 * M) * W f h (φ h))
      _ ≤ ZPhi.sum ((allVec5 n).filter (fun h => !isPop h)) (fun _ => thresh) := by
          apply ZPhi.sum_le_sum; intro h hh
          have hmf := (List.mem_filter.mp hh).2
          have hnot : ¬(thresh ≤ ZPhi.ofNat (2 * M) * W f h (φ h)) := by
            intro hle
            have : isPop h = true := decide_eq_true hle
            simp [this] at hmf
          rcases ZPhi.le_total thresh (ZPhi.ofNat (2 * M) * W f h (φ h)) with h1 | h2
          · exact absurd h1 hnot
          · exact h2
      _ = ZPhi.ofNat ((allVec5 n).filter (fun h => !isPop h)).length * thresh := ZPhi.sum_const _ _
      _ ≤ ZPhi.ofNat (5 ^ n) * thresh := by
          have hlen : ((allVec5 n).filter (fun h => !isPop h)).length ≤ 5 ^ n := by
            have := List.length_filter_le (fun h => !isPop h) (allVec5 n)
            rwa [allVec5_length] at this
          apply ZPhi.mul_le_mul_of_nonneg_right
          · exact ZPhi.zero_le_of_nonneg (ZPhi.nonneg_ofInt (by
              have : 0 ≤ N ^ 2 * Bi ^ 4 := by
                have := sq_nonneg N; have := sq_nonneg (Bi * Bi); grind
              exact this))
          · rw [ZPhi.ofNat_eq_ofInt, ZPhi.ofNat_eq_ofInt, ZPhi.ofInt_le_ofInt_iff]
            exact Int.ofNat_le.mpr hlen
      _ = ZPhi.ofInt (N ^ 3 * Bi ^ 4) := by
          dsimp only [thresh]; rw [ZPhi.ofNat_eq_ofInt, ← ZPhi.ofInt_mul]; congr 1; grind
  have hpop_sum : ZPhi.ofInt (N ^ 3 * Bi ^ 4) ≤ ZPhi.ofNat (2 * M) * ZPhi.sum H (fun h => W f h (φ h)) := by
    have h2 : ZPhi.ofInt (2 * (N ^ 3 * Bi ^ 4)) ≤
        ZPhi.ofNat (2 * M) * ZPhi.sum (allVec5 n) (fun h => W f h (φ h)) := by
      have hm := ZPhi.mul_le_mul_of_nonneg_left (ZPhi.zero_le_of_nonneg (ZPhi.nonneg_ofInt (by omega : (0 : Int) ≤ 2))) hsum_phi
      have hl : ZPhi.ofInt 2 * ZPhi.ofInt (N ^ 3 * Bi ^ 4) = ZPhi.ofInt (2 * (N ^ 3 * Bi ^ 4)) :=
        (ZPhi.ofInt_mul _ _).symm
      have hr : ZPhi.ofInt 2 * (ZPhi.ofNat M * ZPhi.sum (allVec5 n) (fun h => W f h (φ h))) =
          ZPhi.ofNat (2 * M) * ZPhi.sum (allVec5 n) (fun h => W f h (φ h)) := by
        have h2M : ZPhi.ofInt 2 * ZPhi.ofNat M = ZPhi.ofNat (2 * M) := by
          apply ZPhi.ext <;> simp [ZPhi.ofNat, ZPhi.ofInt] <;> grind
        rw [← ZPhi.mul_assoc, h2M]
      rw [hl, hr] at hm; exact hm
    rw [hsplit_sum (allVec5 n) isPop (fun h => W f h (φ h)), ZPhi.left_distrib] at h2
    -- 2*X ≤ A + B and B ≤ X implies X ≤ A
    have hsub : ZPhi.ofInt (N ^ 3 * Bi ^ 4) ≤
        ZPhi.ofNat (2 * M) * ZPhi.sum H (fun h => W f h (φ h)) := by
      show ZPhi.Nonneg (ZPhi.ofNat (2 * M) * ZPhi.sum H (fun h => W f h (φ h)) - ZPhi.ofInt (N ^ 3 * Bi ^ 4))
      have hcomb := ZPhi.nonneg_add h2 hnonpop
      have heq :
          (ZPhi.ofNat (2 * M) * ZPhi.sum H (fun h => W f h (φ h)) +
           ZPhi.ofNat (2 * M) * ZPhi.sum ((allVec5 n).filter (fun h => !isPop h)) (fun h => W f h (φ h)) -
           ZPhi.ofInt (2 * (N ^ 3 * Bi ^ 4))) +
          (ZPhi.ofInt (N ^ 3 * Bi ^ 4) -
           ZPhi.ofNat (2 * M) * ZPhi.sum ((allVec5 n).filter (fun h => !isPop h)) (fun h => W f h (φ h))) =
          ZPhi.ofNat (2 * M) * ZPhi.sum H (fun h => W f h (φ h)) - ZPhi.ofInt (N ^ 3 * Bi ^ 4) := by
        apply ZPhi.ext <;> simp <;> omega
      rwa [heq] at hcomb
    exact hsub
  -- Deduce 5^n ≤ 2 * M * H.length
  have hH_size : 5 ^ n ≤ 2 * M * H.length := by
    have hupper : ZPhi.sum H (fun h => W f h (φ h)) ≤ ZPhi.ofNat H.length * thresh := by
      calc ZPhi.sum H (fun h => W f h (φ h))
        _ ≤ ZPhi.sum H (fun _ => thresh) := ZPhi.sum_le_sum (fun h _ => W_le_bound hBi hf h (φ h))
        _ = ZPhi.ofNat H.length * thresh := ZPhi.sum_const _ _
    have h2M_nn0 : 0 ≤ ZPhi.ofNat (2 * M) := by
      rw [ZPhi.ofNat_eq_ofInt]
      exact ZPhi.zero_le_of_nonneg (ZPhi.nonneg_ofInt (Int.natCast_nonneg (2 * M)))
    have hmul := ZPhi.mul_le_mul_of_nonneg_left h2M_nn0 hupper
    have hchain := ZPhi.le_trans hpop_sum hmul
    rw [ZPhi.ofNat_eq_ofInt, ZPhi.ofNat_eq_ofInt, ← ZPhi.mul_assoc] at hchain
    dsimp only [thresh] at hchain
    rw [← ZPhi.ofInt_mul, ← ZPhi.ofInt_mul, ZPhi.ofInt_le_ofInt_iff] at hchain
    have hN2B4_pos : 0 < N ^ 2 * Bi ^ 4 := by
      have h1 : 0 < N * N := Int.mul_pos hNpos hNpos
      have h2 : 0 < Bi * Bi := Int.mul_pos hBpos hBpos
      have h3 : 0 < (Bi * Bi) * (Bi * Bi) := Int.mul_pos h2 h2
      have h4 := Int.mul_pos h1 h3
      grind
    have hcmp : N * (N ^ 2 * Bi ^ 4) ≤ Int.ofNat (2 * M * H.length) * (N ^ 2 * Bi ^ 4) := by
      have : Int.ofNat (2 * M * H.length) = Int.ofNat (2 * M) * Int.ofNat H.length := by grind
      rw [this]; grind
    have hle := Int.le_of_mul_le_mul_right hcmp hN2B4_pos
    exact Int.ofNat_le.mp hle
  -- 4. Energy bound via Self-Duality + Weighted Complex CS + ZPhi CS
  let S : ZPhi := ZPhi.sum H (fun h => W f h (φ h))
  have hS_nn : 0 ≤ S := ZPhi.sum_nonneg (fun h _ => W_nonneg f h (φ h))
  have hS_lb : ZPhi.ofInt (Int.ofNat H.length * (N ^ 2 * Bi ^ 4)) ≤ ZPhi.ofNat (2 * M) * S := by
    dsimp only [S]
    rw [← ZPhi.sum_mul_left]
    calc ZPhi.ofInt (Int.ofNat H.length * (N ^ 2 * Bi ^ 4))
      _ = ZPhi.sum H (fun _ => thresh) := by
          rw [ZPhi.sum_const, ZPhi.ofNat_eq_ofInt, ← ZPhi.ofInt_mul]
      _ ≤ ZPhi.sum H (fun h => ZPhi.ofNat (2 * M) * W f h (φ h)) :=
          ZPhi.sum_le_sum (fun h hh => hH_pop h hh)
  -- Express N * S using weight_self_dual
  let pairs := (allVec5 n).flatMap (fun s => (allVec5 n).map (fun ξ => (s, ξ)))
  let wPair : Vec5 n × Vec5 n → ZPhi := fun p => W f p.1 p.2
  let cPair : Vec5 n × Vec5 n → Zeta5 := fun p =>
    Zeta5.sum H (fun h => Zeta5.omega (dot (φ h) p.1 - dot p.2 h))
  have hNS_eq : Zeta5.ofZPhi (ZPhi.ofNat (5 ^ n) * S) =
      Zeta5.sum pairs (fun p => Zeta5.ofZPhi (wPair p) * cPair p) := by
    rw [Zeta5.ofZPhi_mul, ZPhi.ofNat_eq_ofInt, Zeta5.ofZPhi_ofInt]
    dsimp only [S]
    rw [← Zeta5.sum_ofZPhi, ← Zeta5.sum_mul_left]
    have h1 : Zeta5.sum H (fun h => Zeta5.ofInt (Int.ofNat (5 ^ n)) * Zeta5.ofZPhi (W f h (φ h))) =
        Zeta5.sum H (fun h => Zeta5.sum (allVec5 n) (fun s => Zeta5.sum (allVec5 n) (fun ξ =>
          Zeta5.ofZPhi (W f s ξ) * Zeta5.omega (dot (φ h) s - dot ξ h)))) :=
      Zeta5.sum_congr (fun h _ => weight_self_dual f h (φ h))
    rw [h1, Zeta5.sum_comm]
    have h2 : Zeta5.sum (allVec5 n) (fun s => Zeta5.sum H (fun h => Zeta5.sum (allVec5 n) (fun ξ =>
        Zeta5.ofZPhi (W f s ξ) * Zeta5.omega (dot (φ h) s - dot ξ h)))) =
        Zeta5.sum (allVec5 n) (fun s => Zeta5.sum (allVec5 n) (fun ξ =>
          Zeta5.ofZPhi (W f s ξ) * Zeta5.sum H (fun h => Zeta5.omega (dot (φ h) s - dot ξ h)))) := by
      apply Zeta5.sum_congr; intro s _
      rw [Zeta5.sum_comm]
      apply Zeta5.sum_congr; intro ξ _
      rw [Zeta5.sum_mul_left]
    rw [h2]
    dsimp only [pairs, wPair, cPair]
    rw [sumZeta5_flatMap_map]
  -- Apply weighted complex CS on pairs: (N * S)^2 ≤ (∑ wPair) * (∑ wPair * |cPair|^2)
  have hwcs := zeta5_weighted_cauchy_schwarz pairs wPair cPair (fun p _ => W_nonneg f p.1 p.2)
  rw [← hNS_eq, Zeta5.normSq_ofZPhi] at hwcs
  -- Square and apply ZPhi.cauchy_schwarz: (N * S)^4 ≤ (∑ wPair)^2 * (∑ wPair^2) * (∑ |cPair|^4)
  have hNS_sq_nn : 0 ≤ (ZPhi.ofNat (5 ^ n) * S) * (ZPhi.ofNat (5 ^ n) * S) := ZPhi.mul_self_nonneg _
  have hsq_wcs := ZPhi.sq_le_sq_of_le hNS_sq_nn hwcs
  have hcs_zphi := ZPhi.cauchy_schwarz pairs wPair (fun p => Zeta5.normSq (cPair p))
  have hWsum_sq_nn : 0 ≤ ZPhi.sum pairs wPair * ZPhi.sum pairs wPair := ZPhi.mul_self_nonneg _
  have hholder : ((ZPhi.ofNat (5 ^ n) * S) * (ZPhi.ofNat (5 ^ n) * S)) *
      ((ZPhi.ofNat (5 ^ n) * S) * (ZPhi.ofNat (5 ^ n) * S)) ≤
      (ZPhi.sum pairs wPair * ZPhi.sum pairs wPair) *
      (ZPhi.sum pairs (fun p => wPair p * wPair p) *
       ZPhi.sum pairs (fun p => Zeta5.normSq (cPair p) * Zeta5.normSq (cPair p))) := by
    have hre : (ZPhi.sum pairs wPair * ZPhi.sum pairs (fun p => wPair p * Zeta5.normSq (cPair p))) *
        (ZPhi.sum pairs wPair * ZPhi.sum pairs (fun p => wPair p * Zeta5.normSq (cPair p))) =
        (ZPhi.sum pairs wPair * ZPhi.sum pairs wPair) *
        (ZPhi.sum pairs (fun p => wPair p * Zeta5.normSq (cPair p)) *
         ZPhi.sum pairs (fun p => wPair p * Zeta5.normSq (cPair p))) := by
      rw [ZPhi.mul_assoc, ZPhi.mul_left_comm (ZPhi.sum pairs (fun p => wPair p * Zeta5.normSq (cPair p)))
            (ZPhi.sum pairs wPair), ← ZPhi.mul_assoc]
    exact ZPhi.le_trans hsq_wcs (hre ▸ ZPhi.mul_le_mul_of_nonneg_left hWsum_sq_nn hcs_zphi)
  -- Plug in the three exact upper bounds on the three factors
  have hf1 : ZPhi.sum pairs wPair ≤ ZPhi.ofInt (N ^ 3 * Bi ^ 4) := by
    dsimp only [pairs, wPair]; rw [sumZPhi_flatMap_map]; exact sum_W_total_le hBi hf
  have hf1_nn : 0 ≤ ZPhi.sum pairs wPair := ZPhi.sum_nonneg (fun p _ => W_nonneg f p.1 p.2)
  have hf1_sq : ZPhi.sum pairs wPair * ZPhi.sum pairs wPair ≤
      ZPhi.ofInt (N ^ 3 * Bi ^ 4) * ZPhi.ofInt (N ^ 3 * Bi ^ 4) :=
    ZPhi.sq_le_sq_of_le hf1_nn hf1
  have hf2 : ZPhi.sum pairs (fun p => wPair p * wPair p) ≤ ZPhi.ofInt (N ^ 5 * Bi ^ 8) := by
    dsimp only [pairs, wPair]; rw [sumZPhi_flatMap_map, ← u3_eq_sum_W_sq]
    rw [ZPhi.ofNat_eq_ofInt, ← ZPhi.ofInt_mul, ZPhi.ofInt_le_ofInt_iff]
    have := Int.mul_le_mul_of_nonneg_left (U3Sum_le_bound hBi hf) (by omega : 0 ≤ N)
    grind
  have hf2_nn : 0 ≤ ZPhi.sum pairs (fun p => wPair p * wPair p) :=
    ZPhi.sum_nonneg (fun p _ => ZPhi.mul_self_nonneg _)
  have hf3 : ZPhi.sum pairs (fun p => Zeta5.normSq (cPair p) * Zeta5.normSq (cPair p)) =
      ZPhi.ofInt (N * N * Int.ofNat (addEnergyPair H φ)) := by
    dsimp only [pairs, cPair]; rw [sumZPhi_flatMap_map]; exact sum_fourth_eq_addEnergyPair H φ
  have hf3_nn : 0 ≤ ZPhi.ofInt (N * N * Int.ofNat (addEnergyPair H φ)) :=
    ZPhi.zero_le_of_nonneg (ZPhi.nonneg_ofInt (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.natCast_nonneg _)))
  have hRHS_ub : (ZPhi.sum pairs wPair * ZPhi.sum pairs wPair) *
      (ZPhi.sum pairs (fun p => wPair p * wPair p) *
       ZPhi.sum pairs (fun p => Zeta5.normSq (cPair p) * Zeta5.normSq (cPair p))) ≤
      ZPhi.ofInt (N ^ 13 * Bi ^ 16 * Int.ofNat (addEnergyPair H φ)) := by
    rw [hf3]
    have h23 : ZPhi.sum pairs (fun p => wPair p * wPair p) * ZPhi.ofInt (N * N * Int.ofNat (addEnergyPair H φ)) ≤
        ZPhi.ofInt (N ^ 5 * Bi ^ 8) * ZPhi.ofInt (N * N * Int.ofNat (addEnergyPair H φ)) :=
      ZPhi.mul_le_mul_of_nonneg_right hf3_nn hf2
    have h23_nn : 0 ≤ ZPhi.sum pairs (fun p => wPair p * wPair p) * ZPhi.ofInt (N * N * Int.ofNat (addEnergyPair H φ)) :=
      ZPhi.mul_nonneg hf2_nn hf3_nn
    have h123 : (ZPhi.sum pairs wPair * ZPhi.sum pairs wPair) *
        (ZPhi.sum pairs (fun p => wPair p * wPair p) * ZPhi.ofInt (N * N * Int.ofNat (addEnergyPair H φ))) ≤
        (ZPhi.ofInt (N ^ 3 * Bi ^ 4) * ZPhi.ofInt (N ^ 3 * Bi ^ 4)) *
        (ZPhi.ofInt (N ^ 5 * Bi ^ 8) * ZPhi.ofInt (N * N * Int.ofNat (addEnergyPair H φ))) :=
      ZPhi.le_trans (ZPhi.mul_le_mul_of_nonneg_left hWsum_sq_nn h23)
        (ZPhi.mul_le_mul_of_nonneg_right (ZPhi.le_trans h23_nn h23) hf1_sq)
    have hfold : (ZPhi.ofInt (N ^ 3 * Bi ^ 4) * ZPhi.ofInt (N ^ 3 * Bi ^ 4)) *
        (ZPhi.ofInt (N ^ 5 * Bi ^ 8) * ZPhi.ofInt (N * N * Int.ofNat (addEnergyPair H φ))) =
        ZPhi.ofInt (N ^ 13 * Bi ^ 16 * Int.ofNat (addEnergyPair H φ)) := by
      rw [← ZPhi.ofInt_mul, ← ZPhi.ofInt_mul, ← ZPhi.ofInt_mul]; congr 1; grind
    exact hfold ▸ h123
  have hmain_ub := ZPhi.le_trans hholder hRHS_ub
  -- Multiply by (2*M)^4 and substitute hS_lb: (2*M*N*S)^4 ≥ (N * |H| * N^2 * B^4)^4
  have h2M_nn : 0 ≤ ZPhi.ofNat (2 * M) :=
    ZPhi.zero_le_of_nonneg (ZPhi.nonneg_ofInt (Int.natCast_nonneg _))
  have hNS_lb : ZPhi.ofInt (Int.ofNat H.length * (N ^ 3 * Bi ^ 4)) ≤
      ZPhi.ofNat (2 * M) * (ZPhi.ofNat (5 ^ n) * S) := by
    have hN_nn : 0 ≤ ZPhi.ofNat (5 ^ n) :=
      ZPhi.zero_le_of_nonneg (ZPhi.nonneg_ofInt (Int.natCast_nonneg _))
    have hm := ZPhi.mul_le_mul_of_nonneg_left hN_nn hS_lb
    have hl : ZPhi.ofNat (5 ^ n) * ZPhi.ofInt (Int.ofNat H.length * (N ^ 2 * Bi ^ 4)) =
        ZPhi.ofInt (Int.ofNat H.length * (N ^ 3 * Bi ^ 4)) := by
      rw [ZPhi.ofNat_eq_ofInt, ← ZPhi.ofInt_mul]; congr 1; grind
    rw [hl, ZPhi.mul_left_comm] at hm; exact hm
  have hNS_lb_nn : 0 ≤ ZPhi.ofInt (Int.ofNat H.length * (N ^ 3 * Bi ^ 4)) :=
    ZPhi.zero_le_of_nonneg (ZPhi.nonneg_ofInt (by
      have h1 : 0 ≤ N ^ 3 * Bi ^ 4 := by
        have := Int.mul_pos hNpos (Int.mul_pos hNpos hNpos)
        have := sq_nonneg (Bi * Bi); grind
      exact Int.mul_nonneg (Int.natCast_nonneg _) h1))
  have h2_lb := ZPhi.sq_le_sq_of_le hNS_lb_nn hNS_lb
  have h4_lb := ZPhi.sq_le_sq_of_le (ZPhi.mul_self_nonneg _) h2_lb
  have h2M4_nn : 0 ≤ (ZPhi.ofNat (2 * M) * ZPhi.ofNat (2 * M)) * (ZPhi.ofNat (2 * M) * ZPhi.ofNat (2 * M)) :=
    ZPhi.mul_self_nonneg _
  have h4_ub := ZPhi.mul_le_mul_of_nonneg_left h2M4_nn hmain_ub
  have hre4 :
      ((ZPhi.ofNat (2 * M) * (ZPhi.ofNat (5 ^ n) * S)) * (ZPhi.ofNat (2 * M) * (ZPhi.ofNat (5 ^ n) * S))) *
      ((ZPhi.ofNat (2 * M) * (ZPhi.ofNat (5 ^ n) * S)) * (ZPhi.ofNat (2 * M) * (ZPhi.ofNat (5 ^ n) * S))) =
      ((ZPhi.ofNat (2 * M) * ZPhi.ofNat (2 * M)) * (ZPhi.ofNat (2 * M) * ZPhi.ofNat (2 * M))) *
      (((ZPhi.ofNat (5 ^ n) * S) * (ZPhi.ofNat (5 ^ n) * S)) *
       ((ZPhi.ofNat (5 ^ n) * S) * (ZPhi.ofNat (5 ^ n) * S))) := by
    have hsq2 : (ZPhi.ofNat (2 * M) * (ZPhi.ofNat (5 ^ n) * S)) * (ZPhi.ofNat (2 * M) * (ZPhi.ofNat (5 ^ n) * S)) =
        (ZPhi.ofNat (2 * M) * ZPhi.ofNat (2 * M)) * ((ZPhi.ofNat (5 ^ n) * S) * (ZPhi.ofNat (5 ^ n) * S)) := by
      rw [ZPhi.mul_assoc, ZPhi.mul_left_comm (ZPhi.ofNat (5 ^ n) * S) (ZPhi.ofNat (2 * M)), ← ZPhi.mul_assoc]
    rw [hsq2, ZPhi.mul_assoc,
        ZPhi.mul_left_comm ((ZPhi.ofNat (5 ^ n) * S) * (ZPhi.ofNat (5 ^ n) * S))
          (ZPhi.ofNat (2 * M) * ZPhi.ofNat (2 * M)),
        ← ZPhi.mul_assoc]
  have hchain := ZPhi.le_trans h4_lb (hre4 ▸ h4_ub)
  have hH3_nat : H.length ^ 3 ≤ 32 * M ^ 5 * addEnergyPair H φ :=
    energy_cancel_helper (5 ^ n) B M H.length (addEnergyPair H φ)
      (Nat.pow_pos (by omega)) (by omega) (by omega) hH_size hchain
  exact ⟨H, φ, hH_nodup, hH_size, hH_pop, hH3_nat⟩

end M03Effective
