/-
  M03Effective/ZPhiZeta5.lean
  Exact ordered golden-ratio ring Z[phi] (phi = (1 + sqrt(5))/2) and
  exact cyclotomic ring Z[zeta_5] (zeta_5^4 + zeta_5^3 + zeta_5^2 + zeta_5 + 1 = 0),
  zero Mathlib, zero floating-point arithmetic, zero Real/Complex imports.
-/

namespace M03Effective

/-- Exact element `a + b * phi` of `Z[(1 + sqrt 5)/2]`, where `phi^2 = phi + 1`. -/
structure ZPhi where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZPhi

def zero : ZPhi := ⟨0, 0⟩
def one : ZPhi := ⟨1, 0⟩
def phi : ZPhi := ⟨0, 1⟩
def ofInt (k : Int) : ZPhi := ⟨k, 0⟩
def ofNat (k : Nat) : ZPhi := ⟨Int.ofNat k, 0⟩

def add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : ZPhi) : ZPhi := ⟨-x.a, -x.b⟩
def sub (x y : ZPhi) : ZPhi := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : ZPhi) : ZPhi := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩

instance : Zero ZPhi := ⟨zero⟩
instance : One ZPhi := ⟨one⟩
instance : Add ZPhi := ⟨add⟩
instance : Neg ZPhi := ⟨neg⟩
instance : Sub ZPhi := ⟨sub⟩
instance : Mul ZPhi := ⟨mul⟩

@[simp] theorem zero_a : (0 : ZPhi).a = 0 := rfl
@[simp] theorem zero_b : (0 : ZPhi).b = 0 := rfl
@[simp] theorem one_a : (1 : ZPhi).a = 1 := rfl
@[simp] theorem one_b : (1 : ZPhi).b = 0 := rfl
@[simp] theorem add_a (x y : ZPhi) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : ZPhi) : (x + y).b = x.b + y.b := rfl
@[simp] theorem neg_a (x : ZPhi) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : ZPhi) : (-x).b = -x.b := rfl
@[simp] theorem sub_a (x y : ZPhi) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : ZPhi) : (x - y).b = x.b - y.b := rfl
@[simp] theorem mul_a (x y : ZPhi) : (x * y).a = x.a * y.a + x.b * y.b := rfl
@[simp] theorem mul_b (x y : ZPhi) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl
@[simp] theorem ofInt_a (k : Int) : (ofInt k).a = k := rfl
@[simp] theorem ofInt_b (k : Int) : (ofInt k).b = 0 := rfl
@[simp] theorem ofNat_a (k : Nat) : (ofNat k).a = Int.ofNat k := rfl
@[simp] theorem ofNat_b (k : Nat) : (ofNat k).b = 0 := rfl

theorem ext {x y : ZPhi} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp only at ha hb; subst ha; subst hb; rfl

theorem add_comm (x y : ZPhi) : x + y = y + x := by apply ext <;> simp <;> omega
theorem add_assoc (x y z : ZPhi) : (x + y) + z = x + (y + z) := by apply ext <;> simp <;> omega
theorem zero_add (x : ZPhi) : 0 + x = x := by apply ext <;> simp
theorem add_zero (x : ZPhi) : x + 0 = x := by apply ext <;> simp
theorem add_neg_cancel (x : ZPhi) : x + (-x) = 0 := by apply ext <;> simp <;> omega
theorem sub_self (x : ZPhi) : x - x = 0 := by apply ext <;> simp <;> omega
theorem sub_zero (x : ZPhi) : x - 0 = x := by apply ext <;> simp
theorem sub_eq_add_neg (x y : ZPhi) : x - y = x + (-y) := by apply ext <;> simp <;> omega
theorem neg_add (x y : ZPhi) : -(x + y) = (-x) + (-y) := by apply ext <;> simp <;> omega
theorem neg_neg (x : ZPhi) : -(-x) = x := by apply ext <;> simp
theorem mul_comm (x y : ZPhi) : x * y = y * x := by apply ext <;> simp <;> grind
theorem mul_assoc (x y z : ZPhi) : (x * y) * z = x * (y * z) := by apply ext <;> simp <;> grind
theorem mul_left_comm (x y z : ZPhi) : x * (y * z) = y * (x * z) := by apply ext <;> simp <;> grind
theorem one_mul (x : ZPhi) : 1 * x = x := by apply ext <;> simp
theorem mul_one (x : ZPhi) : x * 1 = x := by apply ext <;> simp
theorem zero_mul (x : ZPhi) : 0 * x = 0 := by apply ext <;> simp
theorem mul_zero (x : ZPhi) : x * 0 = 0 := by apply ext <;> simp
theorem left_distrib (x y z : ZPhi) : x * (y + z) = x * y + x * z := by apply ext <;> simp <;> grind
theorem right_distrib (x y z : ZPhi) : (x + y) * z = x * z + y * z := by apply ext <;> simp <;> grind
theorem mul_neg (x y : ZPhi) : x * (-y) = -(x * y) := by apply ext <;> simp <;> grind
theorem neg_mul (x y : ZPhi) : (-x) * y = -(x * y) := by apply ext <;> simp <;> grind
theorem mul_sub (x y z : ZPhi) : x * (y - z) = x * y - x * z := by apply ext <;> simp <;> grind
theorem sub_mul (x y z : ZPhi) : (x - y) * z = x * z - y * z := by apply ext <;> simp <;> grind
theorem ofInt_zero : ofInt 0 = 0 := rfl
theorem ofInt_one : ofInt 1 = 1 := rfl
theorem ofInt_add (j k : Int) : ofInt (j + k) = ofInt j + ofInt k := by apply ext <;> simp
theorem ofInt_sub (j k : Int) : ofInt (j - k) = ofInt j - ofInt k := by apply ext <;> simp
theorem ofInt_neg (k : Int) : ofInt (-k) = -ofInt k := by apply ext <;> simp
theorem ofInt_mul (j k : Int) : ofInt (j * k) = ofInt j * ofInt k := by apply ext <;> simp
theorem ofNat_eq_ofInt (k : Nat) : ofNat k = ofInt (Int.ofNat k) := rfl
theorem two_mul (x : ZPhi) : ofInt 2 * x = x + x := by apply ext <;> simp <;> omega
theorem sq_sub (u v : ZPhi) : (u - v) * (u - v) = u * u + v * v - ofInt 2 * (u * v) := by
  apply ext <;> simp <;> grind

/-- Exact sign predicate for `u + v * sqrt 5 ≥ 0` over integers. -/
def NonnegSqrt5 (u v : Int) : Prop :=
  (0 ≤ u ∧ 0 ≤ v) ∨
  (0 ≤ u ∧ v < 0 ∧ 5 * (v * v) ≤ u * u) ∨
  (u < 0 ∧ 0 ≤ v ∧ u * u ≤ 5 * (v * v))

instance (u v : Int) : Decidable (NonnegSqrt5 u v) := by
  unfold NonnegSqrt5; infer_instance

/-- Since `2 * (a + b * phi) = (2*a + b) + b * sqrt 5`, exact nonnegativity in `ZPhi`. -/
def Nonneg (x : ZPhi) : Prop := NonnegSqrt5 (2 * x.a + x.b) x.b

def le (x y : ZPhi) : Prop := Nonneg (y - x)

instance : LE ZPhi := ⟨le⟩

instance (x y : ZPhi) : Decidable (x ≤ y) := by
  change Decidable (Nonneg (y - x))
  unfold Nonneg; infer_instance

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have := Int.mul_nonneg h' h'
    rw [Int.neg_mul_neg] at this; exact this

private theorem int_le_of_sq_le_sq {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * a ≤ b * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hba : b < a := by omega
    have h1 : b * b ≤ a * b := Int.mul_le_mul_of_nonneg_right (by omega) hb
    have h2 : a * b < a * a := Int.mul_lt_mul_of_pos_left hba (by omega)
    omega

private theorem int_sq_le_of_le {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * a ≤ b * b := by
  have hb : 0 ≤ b := by omega
  have h1 : a * a ≤ a * b := Int.mul_le_mul_of_nonneg_left hab ha
  have h2 : a * b ≤ b * b := Int.mul_le_mul_of_nonneg_right hab hb
  omega

private theorem int_mul_le_of_sq_mul {a b c d : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : 5 * (c * c) ≤ a * a) (h2 : b * b ≤ 5 * (d * d)) :
    b * c ≤ a * d := by
  apply int_le_of_sq_le_sq (Int.mul_nonneg hb hc) (Int.mul_nonneg ha hd)
  have hstep1 : (b * b) * (c * c) ≤ (5 * (d * d)) * (c * c) :=
    Int.mul_le_mul_of_nonneg_right h2 (int_sq_nonneg c)
  have hstep3 : (5 * (c * c)) * (d * d) ≤ (a * a) * (d * d) :=
    Int.mul_le_mul_of_nonneg_right h1 (int_sq_nonneg d)
  grind

private theorem int_diff_sq_ge {a b c d : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (_hab : b ≤ a) (hcd : d < c)
    (h1 : 5 * (c * c) ≤ a * a) (h2 : b * b ≤ 5 * (d * d)) :
    5 * ((c - d) * (c - d)) ≤ (a - b) * (a - b) := by
  have hbc_le_ad : b * c ≤ a * d := int_mul_le_of_sq_mul ha hb hc hd h1 h2
  have hlin : a * (c - d) ≤ c * (a - b) := by grind
  have hsq : (a * (c - d)) * (a * (c - d)) ≤ (c * (a - b)) * (c * (a - b)) :=
    int_sq_le_of_le (Int.mul_nonneg ha (by omega)) hlin
  have h5 : (5 * (c * c)) * ((c - d) * (c - d)) ≤ (a * a) * ((c - d) * (c - d)) :=
    Int.mul_le_mul_of_nonneg_right h1 (int_sq_nonneg _)
  have hcomb : (c * c) * (5 * ((c - d) * (c - d))) ≤ (c * c) * ((a - b) * (a - b)) := by grind
  exact Int.le_of_mul_le_mul_left hcomb (Int.mul_pos (by omega) (by omega))

private theorem int_diff_sq_le {a b c d : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hab : a < b) (_hcd : c ≤ d)
    (h1 : 5 * (c * c) ≤ a * a) (h2 : b * b ≤ 5 * (d * d)) :
    (b - a) * (b - a) ≤ 5 * ((d - c) * (d - c)) := by
  have hbc_le_ad : b * c ≤ a * d := int_mul_le_of_sq_mul ha hb hc hd h1 h2
  have hlin : d * (b - a) ≤ b * (d - c) := by grind
  have hsq : (d * (b - a)) * (d * (b - a)) ≤ (b * (d - c)) * (b * (d - c)) :=
    int_sq_le_of_le (Int.mul_nonneg hd (by omega)) hlin
  have h5 : (b * b) * ((d - c) * (d - c)) ≤ (5 * (d * d)) * ((d - c) * (d - c)) :=
    Int.mul_le_mul_of_nonneg_right h2 (int_sq_nonneg _)
  have hcomb : (d * d) * ((b - a) * (b - a)) ≤ (d * d) * (5 * ((d - c) * (d - c))) := by grind
  have hd_pos : 0 < d := by
    by_cases hdz : d = 0
    · subst hdz
      have : 0 < b * b := Int.mul_pos (by omega) (by omega)
      omega
    · omega
  exact Int.le_of_mul_le_mul_left hcomb (Int.mul_pos hd_pos hd_pos)

theorem nonnegSqrt5_add {u1 v1 u2 v2 : Int}
    (h1 : NonnegSqrt5 u1 v1) (h2 : NonnegSqrt5 u2 v2) :
    NonnegSqrt5 (u1 + u2) (v1 + v2) := by
  rcases h1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1, hsq1⟩ | ⟨hu1, hv1, hsq1⟩ <;>
  rcases h2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2, hsq2⟩ | ⟨hu2, hv2, hsq2⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · by_cases hv : 0 ≤ v1 + v2
    · exact Or.inl ⟨by omega, hv⟩
    · refine Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)
      have hvs : (-(v1 + v2)) * (-(v1 + v2)) ≤ (-v2) * (-v2) := int_sq_le_of_le (by omega) (by omega)
      have hus : u2 * u2 ≤ (u1 + u2) * (u1 + u2) := int_sq_le_of_le hu2 (by omega)
      grind
  · by_cases hu : 0 ≤ u1 + u2
    · exact Or.inl ⟨hu, by omega⟩
    · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
      have hus : (-(u1 + u2)) * (-(u1 + u2)) ≤ (-u2) * (-u2) := int_sq_le_of_le (by omega) (by omega)
      have hvs : v2 * v2 ≤ (v1 + v2) * (v1 + v2) := int_sq_le_of_le hv2 (by omega)
      grind
  · by_cases hv : 0 ≤ v1 + v2
    · exact Or.inl ⟨by omega, hv⟩
    · refine Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)
      have hvs : (-(v1 + v2)) * (-(v1 + v2)) ≤ (-v1) * (-v1) := int_sq_le_of_le (by omega) (by omega)
      have hus : u1 * u1 ≤ (u1 + u2) * (u1 + u2) := int_sq_le_of_le hu1 (by omega)
      grind
  · refine Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)
    have hprod_sq : (5 * ((-v1) * (-v2))) * (5 * ((-v1) * (-v2))) ≤ (u1 * u2) * (u1 * u2) := by
      have s1 : (5 * (v1 * v1)) * (5 * (v2 * v2)) ≤ (u1 * u1) * (5 * (v2 * v2)) :=
        Int.mul_le_mul_of_nonneg_right hsq1 (by have := int_sq_nonneg v2; omega)
      have s2 : (u1 * u1) * (5 * (v2 * v2)) ≤ (u1 * u1) * (u2 * u2) :=
        Int.mul_le_mul_of_nonneg_left hsq2 (int_sq_nonneg u1)
      grind
    have hcross : 5 * ((-v1) * (-v2)) ≤ u1 * u2 :=
      int_le_of_sq_le_sq
        (by have := Int.mul_nonneg (show 0 ≤ -v1 by omega) (show 0 ≤ -v2 by omega); omega)
        (Int.mul_nonneg hu1 hu2) hprod_sq
    grind
  · have h_ad : (-u2) * (-v1) ≤ u1 * v2 :=
      int_mul_le_of_sq_mul hu1 (by omega) (by omega) hv2 (by grind) (by grind)
    by_cases hu : 0 ≤ u1 + u2
    · by_cases hv : 0 ≤ v1 + v2
      · exact Or.inl ⟨hu, hv⟩
      · refine Or.inr (Or.inl ⟨hu, by omega, ?_⟩)
        have hres := int_diff_sq_ge hu1 (by omega : 0 ≤ -u2) (by omega : 0 ≤ -v1) hv2
          (by omega) (by omega) (by grind) (by grind)
        grind
    · by_cases hv : 0 ≤ v1 + v2
      · refine Or.inr (Or.inr ⟨by omega, hv, ?_⟩)
        have hres := int_diff_sq_le hu1 (by omega : 0 ≤ -u2) (by omega : 0 ≤ -v1) hv2
          (by omega) (by omega) (by grind) (by grind)
        grind
      · exfalso
        have s1 : u1 * v2 ≤ (-u2) * v2 := Int.mul_le_mul_of_nonneg_right (by omega) hv2
        have s2 : (-u2) * v2 < (-u2) * (-v1) := Int.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
  · by_cases hu : 0 ≤ u1 + u2
    · exact Or.inl ⟨hu, by omega⟩
    · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
      have hus : (-(u1 + u2)) * (-(u1 + u2)) ≤ (-u1) * (-u1) := int_sq_le_of_le (by omega) (by omega)
      have hvs : v1 * v1 ≤ (v1 + v2) * (v1 + v2) := int_sq_le_of_le hv1 (by omega)
      grind
  · have h_ad : (-u1) * (-v2) ≤ u2 * v1 :=
      int_mul_le_of_sq_mul hu2 (by omega) (by omega) hv1 (by grind) (by grind)
    by_cases hu : 0 ≤ u1 + u2
    · by_cases hv : 0 ≤ v1 + v2
      · exact Or.inl ⟨hu, hv⟩
      · refine Or.inr (Or.inl ⟨hu, by omega, ?_⟩)
        have hres := int_diff_sq_ge hu2 (by omega : 0 ≤ -u1) (by omega : 0 ≤ -v2) hv1
          (by omega) (by omega) (by grind) (by grind)
        grind
    · by_cases hv : 0 ≤ v1 + v2
      · refine Or.inr (Or.inr ⟨by omega, hv, ?_⟩)
        have hres := int_diff_sq_le hu2 (by omega : 0 ≤ -u1) (by omega : 0 ≤ -v2) hv1
          (by omega) (by omega) (by grind) (by grind)
        grind
      · exfalso
        have s1 : u2 * v1 ≤ (-u1) * v1 := Int.mul_le_mul_of_nonneg_right (by omega) hv1
        have s2 : (-u1) * v1 < (-u1) * (-v2) := Int.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
  · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
    have hprod_sq : ((-u1) * (-u2)) * ((-u1) * (-u2)) ≤ (5 * (v1 * v2)) * (5 * (v1 * v2)) := by
      have s1 : (u1 * u1) * (u2 * u2) ≤ (5 * (v1 * v1)) * (u2 * u2) :=
        Int.mul_le_mul_of_nonneg_right hsq1 (int_sq_nonneg u2)
      have s2 : (5 * (v1 * v1)) * (u2 * u2) ≤ (5 * (v1 * v1)) * (5 * (v2 * v2)) :=
        Int.mul_le_mul_of_nonneg_left hsq2 (by have := int_sq_nonneg v1; omega)
      grind
    have hcross : (-u1) * (-u2) ≤ 5 * (v1 * v2) :=
      int_le_of_sq_le_sq (Int.mul_nonneg (by omega) (by omega))
        (by have := Int.mul_nonneg hv1 hv2; omega) hprod_sq
    grind

private theorem norm_mul_sqrt5 (u1 v1 u2 v2 : Int) :
    (u1 * u2 + 5 * (v1 * v2)) * (u1 * u2 + 5 * (v1 * v2)) -
    5 * ((u1 * v2 + v1 * u2) * (u1 * v2 + v1 * u2)) =
    (u1 * u1 - 5 * (v1 * v1)) * (u2 * u2 - 5 * (v2 * v2)) := by
  grind

private theorem int_sq_pos_of_neg {a : Int} (ha : a < 0) : 0 < a * a := by
  have h : 0 < (-a) * (-a) := Int.mul_pos (by omega) (by omega)
  rw [Int.neg_mul_neg] at h; exact h

private theorem nonnegSqrt5_mul_pp_pm {u1 v1 u2 v2 : Int}
    (hu1 : 0 ≤ u1) (hv1 : 0 ≤ v1) (hu2 : 0 ≤ u2) (hv2 : v2 < 0) (hsq2 : 5 * (v2 * v2) ≤ u2 * u2) :
    NonnegSqrt5 (u1 * u2 + 5 * (v1 * v2)) (u1 * v2 + v1 * u2) := by
  have hnorm := norm_mul_sqrt5 u1 v1 u2 v2
  let U := u1 * u2 + 5 * (v1 * v2)
  let V := u1 * v2 + v1 * u2
  change NonnegSqrt5 U V
  by_cases hV : 0 ≤ V
  · by_cases hU : 0 ≤ U
    · exact Or.inl ⟨hU, hV⟩
    · refine Or.inr (Or.inr ⟨by omega, hV, ?_⟩)
      have hn1 : u1 * u1 - 5 * (v1 * v1) < 0 := by
        by_cases h5 : 5 * (v1 * v1) ≤ u1 * u1
        · exfalso
          have hprod : (5 * (v1 * (-v2))) * (5 * (v1 * (-v2))) ≤ (u1 * u2) * (u1 * u2) := by
            have s1 : (5 * (v1 * v1)) * (5 * (v2 * v2)) ≤ (u1 * u1) * (5 * (v2 * v2)) :=
              Int.mul_le_mul_of_nonneg_right h5 (by have := int_sq_nonneg v2; omega)
            have s2 : (u1 * u1) * (5 * (v2 * v2)) ≤ (u1 * u1) * (u2 * u2) :=
              Int.mul_le_mul_of_nonneg_left hsq2 (int_sq_nonneg u1)
            grind
          have hle := int_le_of_sq_le_sq
            (by have := Int.mul_nonneg hv1 (show 0 ≤ -v2 by omega); omega)
            (Int.mul_nonneg hu1 hu2) hprod
          grind
        · omega
      have hp : (u1 * u1 - 5 * (v1 * v1)) * (u2 * u2 - 5 * (v2 * v2)) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      dsimp only [U, V]; omega
  · have hU : 0 ≤ U := by
      have hlt : v1 * u2 < u1 * (-v2) := by grind
      have hprod : (v1 * u2) * (5 * (-v2)) ≤ (u1 * (-v2)) * (5 * (-v2)) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have h2' : u1 * (5 * (v2 * v2)) ≤ u1 * (u2 * u2) :=
        Int.mul_le_mul_of_nonneg_left hsq2 hu1
      have h3' : u2 * (5 * (v1 * (-v2))) ≤ u2 * (u1 * u2) := by grind
      by_cases hu2z : u2 = 0
      · subst hu2z
        have : 0 < v2 * v2 := int_sq_pos_of_neg hv2; omega
      · have hle : 5 * (v1 * (-v2)) ≤ u1 * u2 := Int.le_of_mul_le_mul_left h3' (by omega)
        grind
    refine Or.inr (Or.inl ⟨hU, by omega, ?_⟩)
    have hn1 : 0 ≤ u1 * u1 - 5 * (v1 * v1) := by
      have hlt : v1 * u2 < u1 * (-v2) := by grind
      have hsq : (v1 * u2) * (v1 * u2) ≤ (u1 * (-v2)) * (u1 * (-v2)) :=
        int_sq_le_of_le (Int.mul_nonneg hv1 hu2) (by omega)
      have s2 : (u1 * u1) * (5 * (v2 * v2)) ≤ (u1 * u1) * (u2 * u2) :=
        Int.mul_le_mul_of_nonneg_left hsq2 (int_sq_nonneg u1)
      have hu2pos : 0 < u2 * u2 := by
        have : 0 < v2 * v2 := int_sq_pos_of_neg hv2; omega
      have := Int.le_of_mul_le_mul_right (show (5 * (v1 * v1)) * (u2 * u2) ≤ (u1 * u1) * (u2 * u2) by grind) hu2pos
      omega
    have hp : 0 ≤ (u1 * u1 - 5 * (v1 * v1)) * (u2 * u2 - 5 * (v2 * v2)) :=
      Int.mul_nonneg hn1 (by omega)
    dsimp only [U, V]; omega

private theorem nonnegSqrt5_mul_pp_mp {u1 v1 u2 v2 : Int}
    (hu1 : 0 ≤ u1) (hv1 : 0 ≤ v1) (hu2 : u2 < 0) (hv2 : 0 ≤ v2) (hsq2 : u2 * u2 ≤ 5 * (v2 * v2)) :
    NonnegSqrt5 (u1 * u2 + 5 * (v1 * v2)) (u1 * v2 + v1 * u2) := by
  have hnorm := norm_mul_sqrt5 u1 v1 u2 v2
  let U := u1 * u2 + 5 * (v1 * v2)
  let V := u1 * v2 + v1 * u2
  change NonnegSqrt5 U V
  by_cases hU : 0 ≤ U
  · by_cases hV : 0 ≤ V
    · exact Or.inl ⟨hU, hV⟩
    · refine Or.inr (Or.inl ⟨hU, by omega, ?_⟩)
      have hn1' : u1 * u1 - 5 * (v1 * v1) ≤ 0 := by
        have hlt : u1 * v2 < v1 * (-u2) := by grind
        have hsq : (u1 * v2) * (u1 * v2) ≤ (v1 * (-u2)) * (v1 * (-u2)) :=
          int_sq_le_of_le (Int.mul_nonneg hu1 hv2) (by omega)
        have s1 : (v1 * v1) * (u2 * u2) ≤ (v1 * v1) * (5 * (v2 * v2)) :=
          Int.mul_le_mul_of_nonneg_left hsq2 (int_sq_nonneg v1)
        have hv2pos : 0 < v2 * v2 := by
          have : 0 < u2 * u2 := int_sq_pos_of_neg hu2; omega
        have := Int.le_of_mul_le_mul_right (show (u1 * u1) * (v2 * v2) ≤ (5 * (v1 * v1)) * (v2 * v2) by grind) hv2pos
        omega
      have hp : 0 ≤ (u1 * u1 - 5 * (v1 * v1)) * (u2 * u2 - 5 * (v2 * v2)) :=
        Int.mul_nonneg_of_nonpos_of_nonpos hn1' (by omega)
      dsimp only [U, V]; omega
  · have hV : 0 ≤ V := by
      have hlt : 5 * (v1 * v2) < u1 * (-u2) := by grind
      have hprod : (5 * (v1 * v2)) * (-u2) ≤ (u1 * (-u2)) * (-u2) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have h2' : u1 * (u2 * u2) ≤ u1 * (5 * (v2 * v2)) :=
        Int.mul_le_mul_of_nonneg_left hsq2 hu1
      have h3' : (5 * v2) * (v1 * (-u2)) ≤ (5 * v2) * (u1 * v2) := by grind
      have hv2pos : 0 < 5 * v2 := by
        have : 0 < u2 * u2 := int_sq_pos_of_neg hu2
        by_cases hv2z : v2 = 0
        · subst hv2z; omega
        · omega
      have hle : v1 * (-u2) ≤ u1 * v2 := Int.le_of_mul_le_mul_left h3' hv2pos
      grind
    refine Or.inr (Or.inr ⟨by omega, hV, ?_⟩)
    have hn1 : 0 ≤ u1 * u1 - 5 * (v1 * v1) := by
      have hlt : 5 * (v1 * v2) < u1 * (-u2) := by grind
      have hsq : (5 * (v1 * v2)) * (5 * (v1 * v2)) ≤ (u1 * (-u2)) * (u1 * (-u2)) :=
        int_sq_le_of_le (by have := Int.mul_nonneg hv1 hv2; omega) (by omega)
      have s1 : (u1 * u1) * (u2 * u2) ≤ (u1 * u1) * (5 * (v2 * v2)) :=
        Int.mul_le_mul_of_nonneg_left hsq2 (int_sq_nonneg u1)
      have hv2pos : 0 < 5 * (v2 * v2) := by
        have : 0 < u2 * u2 := int_sq_pos_of_neg hu2; omega
      have := Int.le_of_mul_le_mul_right
        (show (5 * (v1 * v1)) * (5 * (v2 * v2)) ≤ (u1 * u1) * (5 * (v2 * v2)) by grind) hv2pos
      omega
    have hp : (u1 * u1 - 5 * (v1 * v1)) * (u2 * u2 - 5 * (v2 * v2)) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos hn1 (by omega)
    dsimp only [U, V]; omega

private theorem nonnegSqrt5_mul_pm_mp {u1 v1 u2 v2 : Int}
    (hu1 : 0 ≤ u1) (hv1 : v1 < 0) (hsq1 : 5 * (v1 * v1) ≤ u1 * u1)
    (hu2 : u2 < 0) (hv2 : 0 ≤ v2) (hsq2 : u2 * u2 ≤ 5 * (v2 * v2)) :
    NonnegSqrt5 (u1 * u2 + 5 * (v1 * v2)) (u1 * v2 + v1 * u2) := by
  have hnorm := norm_mul_sqrt5 u1 v1 u2 v2
  let U := u1 * u2 + 5 * (v1 * v2)
  let V := u1 * v2 + v1 * u2
  change NonnegSqrt5 U V
  have hU : U ≤ 0 := by
    have h1' := Int.mul_nonneg hu1 (show 0 ≤ -u2 by omega)
    have h2' := Int.mul_nonneg (show 0 ≤ -v1 by omega) hv2
    grind
  have hV : 0 ≤ V := by
    have h1' := Int.mul_nonneg hu1 hv2
    have h2' := Int.mul_nonneg (show 0 ≤ -v1 by omega) (show 0 ≤ -u2 by omega)
    grind
  by_cases hUz : U = 0
  · exact Or.inl ⟨by omega, hV⟩
  · refine Or.inr (Or.inr ⟨by omega, hV, ?_⟩)
    have hp : (u1 * u1 - 5 * (v1 * v1)) * (u2 * u2 - 5 * (v2 * v2)) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    dsimp only [U, V]; omega

theorem nonnegSqrt5_mul {u1 v1 u2 v2 : Int}
    (h1 : NonnegSqrt5 u1 v1) (h2 : NonnegSqrt5 u2 v2) :
    NonnegSqrt5 (u1 * u2 + 5 * (v1 * v2)) (u1 * v2 + v1 * u2) := by
  have hnorm := norm_mul_sqrt5 u1 v1 u2 v2
  let U := u1 * u2 + 5 * (v1 * v2)
  let V := u1 * v2 + v1 * u2
  change NonnegSqrt5 U V
  rcases h1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1, hsq1⟩ | ⟨hu1, hv1, hsq1⟩ <;>
  rcases h2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2, hsq2⟩ | ⟨hu2, hv2, hsq2⟩
  · exact Or.inl ⟨by have := Int.mul_nonneg hu1 hu2; have := Int.mul_nonneg hv1 hv2; omega,
                  by have := Int.mul_nonneg hu1 hv2; have := Int.mul_nonneg hv1 hu2; omega⟩
  · exact nonnegSqrt5_mul_pp_pm hu1 hv1 hu2 hv2 hsq2
  · exact nonnegSqrt5_mul_pp_mp hu1 hv1 hu2 hv2 hsq2
  · have h := nonnegSqrt5_mul_pp_pm hu2 hv2 hu1 hv1 hsq1
    have e1 : u2 * u1 + 5 * (v2 * v1) = U := by grind
    have e2 : u2 * v1 + v2 * u1 = V := by grind
    rw [e1, e2] at h; exact h
  · have hU : 0 ≤ U := by
      have := Int.mul_nonneg hu1 hu2
      have h2' := Int.mul_nonneg (show 0 ≤ -v1 by omega) (show 0 ≤ -v2 by omega)
      grind
    have hV : V ≤ 0 := by
      have h1' := Int.mul_nonneg hu1 (show 0 ≤ -v2 by omega)
      have h2' := Int.mul_nonneg (show 0 ≤ -v1 by omega) hu2
      grind
    by_cases hVz : V = 0
    · exact Or.inl ⟨hU, by omega⟩
    · refine Or.inr (Or.inl ⟨hU, by omega, ?_⟩)
      have hp : 0 ≤ (u1 * u1 - 5 * (v1 * v1)) * (u2 * u2 - 5 * (v2 * v2)) :=
        Int.mul_nonneg (by omega) (by omega)
      dsimp only [U, V]; omega
  · exact nonnegSqrt5_mul_pm_mp hu1 hv1 hsq1 hu2 hv2 hsq2
  · have h := nonnegSqrt5_mul_pp_mp hu2 hv2 hu1 hv1 hsq1
    have e1 : u2 * u1 + 5 * (v2 * v1) = U := by grind
    have e2 : u2 * v1 + v2 * u1 = V := by grind
    rw [e1, e2] at h; exact h
  · have h := nonnegSqrt5_mul_pm_mp hu2 hv2 hsq2 hu1 hv1 hsq1
    have e1 : u2 * u1 + 5 * (v2 * v1) = U := by grind
    have e2 : u2 * v1 + v2 * u1 = V := by grind
    rw [e1, e2] at h; exact h
  · have hU : 0 ≤ U := by
      have h1' := Int.mul_nonneg (show 0 ≤ -u1 by omega) (show 0 ≤ -u2 by omega)
      have h2' := Int.mul_nonneg hv1 hv2
      grind
    have hV : V ≤ 0 := by
      have h1' := Int.mul_nonneg (show 0 ≤ -u1 by omega) hv2
      have h2' := Int.mul_nonneg hv1 (show 0 ≤ -u2 by omega)
      grind
    by_cases hVz : V = 0
    · exact Or.inl ⟨hU, by omega⟩
    · refine Or.inr (Or.inl ⟨hU, by omega, ?_⟩)
      have hp : 0 ≤ (u1 * u1 - 5 * (v1 * v1)) * (u2 * u2 - 5 * (v2 * v2)) :=
        Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      dsimp only [U, V]; omega

theorem nonnegSqrt5_scale_pos {c u v : Int} (hc : 0 < c)
    (h : NonnegSqrt5 (c * u) (c * v)) : NonnegSqrt5 u v := by
  have hc2 : 0 < c * c := Int.mul_pos hc hc
  rcases h with ⟨hu, hv⟩ | ⟨hu, hv, hsq⟩ | ⟨hu, hv, hsq⟩
  · exact Or.inl ⟨Int.nonneg_of_mul_nonneg_right hu hc, Int.nonneg_of_mul_nonneg_right hv hc⟩
  · refine Or.inr (Or.inl ⟨Int.nonneg_of_mul_nonneg_right hu hc, ?_, ?_⟩)
    · by_cases hge : 0 ≤ v
      · have := Int.mul_nonneg (by omega : 0 ≤ c) hge; omega
      · omega
    · exact Int.le_of_mul_le_mul_left (show (c * c) * (5 * (v * v)) ≤ (c * c) * (u * u) by grind) hc2
  · refine Or.inr (Or.inr ⟨?_, Int.nonneg_of_mul_nonneg_right hv hc, ?_⟩)
    · by_cases hge : 0 ≤ u
      · have := Int.mul_nonneg (by omega : 0 ≤ c) hge; omega
      · omega
    · exact Int.le_of_mul_le_mul_left (show (c * c) * (u * u) ≤ (c * c) * (5 * (v * v)) by grind) hc2

theorem nonneg_zero : Nonneg 0 := Or.inl ⟨by simp, by simp⟩

theorem nonneg_ofInt {k : Int} (hk : 0 ≤ k) : Nonneg (ofInt k) :=
  Or.inl ⟨by simp; omega, by simp⟩

theorem nonneg_ofInt_iff (k : Int) : Nonneg (ofInt k) ↔ 0 ≤ k := by
  constructor
  · intro h
    unfold Nonneg NonnegSqrt5 at h
    simp only [ofInt_a, ofInt_b, Int.add_zero] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, hsq⟩
    · omega
    · omega
    · have : 0 < (2 * k) * (2 * k) := int_sq_pos_of_neg (by omega)
      omega
  · exact nonneg_ofInt

theorem nonneg_add {x y : ZPhi} (hx : Nonneg x) (hy : Nonneg y) : Nonneg (x + y) := by
  unfold Nonneg at hx hy ⊢
  have h1 : 2 * (x + y).a + (x + y).b = (2 * x.a + x.b) + (2 * y.a + y.b) := by simp; omega
  have h2 : (x + y).b = x.b + y.b := rfl
  rw [h1, h2]
  exact nonnegSqrt5_add hx hy

theorem nonneg_mul {x y : ZPhi} (hx : Nonneg x) (hy : Nonneg y) : Nonneg (x * y) := by
  unfold Nonneg at hx hy ⊢
  have hm := nonnegSqrt5_mul hx hy
  have h1 : (2 * x.a + x.b) * (2 * y.a + y.b) + 5 * (x.b * y.b) =
      2 * (2 * (x * y).a + (x * y).b) := by simp; grind
  have h2 : (2 * x.a + x.b) * y.b + x.b * (2 * y.a + y.b) = 2 * (x * y).b := by simp; grind
  rw [h1, h2] at hm
  exact nonnegSqrt5_scale_pos (by omega : (0 : Int) < 2) hm

theorem nonneg_sq (x : ZPhi) : Nonneg (x * x) := by
  unfold Nonneg
  let u := 2 * x.a + x.b
  let v := x.b
  have h1 : 2 * (2 * (x * x).a + (x * x).b) = u * u + 5 * (v * v) := by simp [u, v]; grind
  have h2 : 2 * (x * x).b = 2 * (u * v) := by simp [u, v]; grind
  apply nonnegSqrt5_scale_pos (by omega : (0 : Int) < 2)
  rw [h1, h2]
  have hu2 : 0 ≤ u * u := int_sq_nonneg u
  have hv2 : 0 ≤ v * v := int_sq_nonneg v
  by_cases huv : 0 ≤ 2 * (u * v)
  · exact Or.inl ⟨by omega, huv⟩
  · refine Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)
    have hsq0 : 0 ≤ (u * u - 5 * (v * v)) * (u * u - 5 * (v * v)) := int_sq_nonneg _
    grind

theorem nonneg_two_add_phi : Nonneg ⟨2, 1⟩ := Or.inl ⟨by decide, by decide⟩

theorem le_refl (x : ZPhi) : x ≤ x := by
  show Nonneg (x - x); rw [sub_self]; exact nonneg_zero

theorem le_trans {x y z : ZPhi} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  show Nonneg (z - x)
  have : z - x = (y - x) + (z - y) := by apply ext <;> simp <;> omega
  rw [this]; exact nonneg_add h1 h2

theorem add_le_add {x1 y1 x2 y2 : ZPhi} (h1 : x1 ≤ y1) (h2 : x2 ≤ y2) :
    x1 + x2 ≤ y1 + y2 := by
  show Nonneg ((y1 + y2) - (x1 + x2))
  have : (y1 + y2) - (x1 + x2) = (y1 - x1) + (y2 - x2) := by apply ext <;> simp <;> omega
  rw [this]; exact nonneg_add h1 h2

theorem zero_le_of_nonneg {x : ZPhi} (h : Nonneg x) : 0 ≤ x := by
  show Nonneg (x - 0); rw [sub_zero]; exact h

theorem nonneg_of_zero_le {x : ZPhi} (h : 0 ≤ x) : Nonneg x := by
  have h' : Nonneg (x - 0) := h
  rw [sub_zero] at h'; exact h'

theorem mul_nonneg {x y : ZPhi} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y :=
  zero_le_of_nonneg (nonneg_mul (nonneg_of_zero_le hx) (nonneg_of_zero_le hy))

theorem mul_self_nonneg (x : ZPhi) : 0 ≤ x * x := zero_le_of_nonneg (nonneg_sq x)

theorem mul_le_mul_of_nonneg_left {c x y : ZPhi} (hc : 0 ≤ c) (hxy : x ≤ y) :
    c * x ≤ c * y := by
  show Nonneg (c * y - c * x)
  rw [← mul_sub]; exact nonneg_mul (nonneg_of_zero_le hc) hxy

theorem mul_le_mul_of_nonneg_right {c x y : ZPhi} (hc : 0 ≤ c) (hxy : x ≤ y) :
    x * c ≤ y * c := by
  rw [mul_comm x c, mul_comm y c]; exact mul_le_mul_of_nonneg_left hc hxy

theorem le_total (x y : ZPhi) : x ≤ y ∨ y ≤ x := by
  show Nonneg (y - x) ∨ Nonneg (x - y)
  unfold Nonneg NonnegSqrt5
  let u := 2 * (y - x).a + (y - x).b
  let v := (y - x).b
  have hu : 2 * (x - y).a + (x - y).b = -u := by simp only [u, sub_a, sub_b]; omega
  have hv : (x - y).b = -v := by simp only [v, sub_b]; omega
  change ((0 ≤ u ∧ 0 ≤ v) ∨ (0 ≤ u ∧ v < 0 ∧ 5 * (v * v) ≤ u * u) ∨ (u < 0 ∧ 0 ≤ v ∧ u * u ≤ 5 * (v * v))) ∨ _
  rw [hu, hv, Int.neg_mul_neg, Int.neg_mul_neg]
  by_cases h1 : 0 ≤ u
  · by_cases h2 : 0 ≤ v
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · by_cases h3 : 5 * (v * v) ≤ u * u
      · exact Or.inl (Or.inr (Or.inl ⟨h1, by omega, h3⟩))
      · by_cases huz : u = 0
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
  · by_cases h2 : 0 ≤ v
    · by_cases h3 : u * u ≤ 5 * (v * v)
      · exact Or.inl (Or.inr (Or.inr ⟨by omega, h2, h3⟩))
      · by_cases hvz : v = 0
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)

theorem ofInt_le_ofInt_iff (j k : Int) : ofInt j ≤ ofInt k ↔ j ≤ k := by
  show Nonneg (ofInt k - ofInt j) ↔ j ≤ k
  rw [← ofInt_sub, nonneg_ofInt_iff]; omega

theorem le_of_ofInt_mul_le {k : Int} (hk : 0 < k) {x y : ZPhi}
    (h : ofInt k * x ≤ ofInt k * y) : x ≤ y := by
  show Nonneg (y - x)
  have h1 : Nonneg (ofInt k * (y - x)) := by rw [mul_sub]; exact h
  unfold Nonneg at h1 ⊢
  have ea : 2 * (ofInt k * (y - x)).a + (ofInt k * (y - x)).b = k * (2 * (y - x).a + (y - x).b) := by
    simp; grind
  have eb : (ofInt k * (y - x)).b = k * (y - x).b := by simp
  rw [ea, eb] at h1
  exact nonnegSqrt5_scale_pos hk h1

theorem le_of_sub_nonneg {x y : ZPhi} (h : 0 ≤ y - x) : x ≤ y := nonneg_of_zero_le h

theorem sq_le_sq_of_le {x y : ZPhi} (hx : 0 ≤ x) (hxy : x ≤ y) : x * x ≤ y * y := by
  have hy : 0 ≤ y := le_trans hx hxy
  exact le_trans (mul_le_mul_of_nonneg_left hx hxy) (mul_le_mul_of_nonneg_right hy hxy)

/-- List sum in `ZPhi`. -/
def sum {α : Type} (l : List α) (f : α → ZPhi) : ZPhi :=
  l.foldl (fun acc x => acc + f x) 0

private theorem sum_foldl_shift {α : Type} (l : List α) (f : α → ZPhi) (init : ZPhi) :
    l.foldl (fun acc x => acc + f x) init = init + sum l f := by
  induction l generalizing init with
  | nil => simp [sum, add_zero]
  | cons a t ih =>
    simp only [sum, List.foldl_cons]
    rw [ih (init + f a), ih (0 + f a), zero_add, add_assoc]

@[simp] theorem sum_nil {α : Type} (f : α → ZPhi) : sum [] f = 0 := rfl

theorem sum_cons {α : Type} (a : α) (t : List α) (f : α → ZPhi) :
    sum (a :: t) f = f a + sum t f := by
  simp only [sum, List.foldl_cons, zero_add]
  exact sum_foldl_shift t f (f a)

theorem sum_append {α : Type} (l1 l2 : List α) (f : α → ZPhi) :
    sum (l1 ++ l2) f = sum l1 f + sum l2 f := by
  induction l1 with
  | nil => simp [zero_add]
  | cons a t ih => rw [List.cons_append, sum_cons, sum_cons, ih, add_assoc]

theorem sum_congr {α : Type} {l : List α} {f g : α → ZPhi} (h : ∀ x ∈ l, f x = g x) :
    sum l f = sum l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [sum_cons, sum_cons, h a (List.mem_cons_self ..)]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sum_add {α : Type} (l : List α) (f g : α → ZPhi) :
    sum l (fun x => f x + g x) = sum l f + sum l g := by
  induction l with
  | nil => simp [add_zero]
  | cons a t ih =>
    rw [sum_cons, sum_cons, sum_cons, ih]
    rw [add_assoc, ← add_assoc (g a), add_comm (g a), add_assoc (sum t f), ← add_assoc]

theorem sum_sub {α : Type} (l : List α) (f g : α → ZPhi) :
    sum l (fun x => f x - g x) = sum l f - sum l g := by
  induction l with
  | nil => apply ext <;> simp
  | cons a t ih =>
    rw [sum_cons, sum_cons, sum_cons, ih]
    apply ext <;> simp <;> omega

theorem sum_mul_left {α : Type} (l : List α) (c : ZPhi) (f : α → ZPhi) :
    sum l (fun x => c * f x) = c * sum l f := by
  induction l with
  | nil => simp [mul_zero]
  | cons a t ih => rw [sum_cons, sum_cons, ih, left_distrib]

theorem sum_mul_right {α : Type} (l : List α) (f : α → ZPhi) (c : ZPhi) :
    sum l (fun x => f x * c) = sum l f * c := by
  induction l with
  | nil => simp [zero_mul]
  | cons a t ih => rw [sum_cons, sum_cons, ih, right_distrib]

theorem sum_const {α : Type} (l : List α) (c : ZPhi) :
    sum l (fun _ => c) = ofNat l.length * c := by
  induction l with
  | nil => apply ext <;> simp
  | cons a t ih =>
    rw [sum_cons, ih, List.length_cons]
    have : ofNat (t.length + 1) = 1 + ofNat t.length := by
      apply ext <;> simp <;> omega
    rw [this, right_distrib, one_mul]

theorem sum_comm {α β : Type} (la : List α) (lb : List β) (f : α → β → ZPhi) :
    sum la (fun a => sum lb (fun b => f a b)) = sum lb (fun b => sum la (fun a => f a b)) := by
  induction la with
  | nil =>
    rw [sum_nil]
    induction lb with
    | nil => rfl
    | cons b tb ihb => rw [sum_cons, sum_nil, zero_add, ihb]
  | cons a ta iha =>
    rw [sum_cons, iha]
    have : sum lb (fun b => f a b + sum ta (fun a' => f a' b)) =
        sum lb (fun b => f a b) + sum lb (fun b => sum ta (fun a' => f a' b)) :=
      sum_add lb _ _
    rw [← this]
    exact sum_congr (fun b _ => (sum_cons a ta (fun a' => f a' b)).symm)

theorem sum_le_sum {α : Type} {l : List α} {f g : α → ZPhi}
    (h : ∀ x ∈ l, f x ≤ g x) : sum l f ≤ sum l g := by
  induction l with
  | nil => exact le_refl 0
  | cons a t ih =>
    rw [sum_cons, sum_cons]
    exact add_le_add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem sum_nonneg {α : Type} {l : List α} {f : α → ZPhi}
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ sum l f := by
  have hz : sum l (fun _ => (0 : ZPhi)) = 0 := by rw [sum_const, mul_zero]
  rw [← hz]; exact sum_le_sum h

theorem sum_map {α β : Type} (l : List α) (g : α → β) (f : β → ZPhi) :
    sum (l.map g) f = sum l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.map_cons, sum_cons, sum_cons, ih]

/-- Exact weighted Cauchy-Schwarz in `ZPhi` (zero square roots!). -/
theorem weighted_cauchy_schwarz {α : Type} (l : List α) (w b : α → ZPhi)
    (hw : ∀ x ∈ l, 0 ≤ w x) :
    sum l (fun x => w x * b x) * sum l (fun x => w x * b x) ≤
    sum l w * sum l (fun x => w x * (b x * b x)) := by
  apply le_of_ofInt_mul_le (by omega : (0 : Int) < 2)
  apply le_of_sub_nonneg
  have hdouble :
      ofInt 2 * (sum l w * sum l (fun x => w x * (b x * b x))) -
      ofInt 2 * (sum l (fun x => w x * b x) * sum l (fun x => w x * b x)) =
      sum l (fun x => sum l (fun y => w x * w y * ((b x - b y) * (b x - b y)))) := by
    have hexp : ∀ x y, w x * w y * ((b x - b y) * (b x - b y)) =
        (w x * (b x * b x)) * w y + w x * (w y * (b y * b y)) -
        ofInt 2 * ((w x * b x) * (w y * b y)) := by
      intro x y
      rw [sq_sub, mul_sub, left_distrib]
      have t1 : w x * w y * (b x * b x) = w x * (b x * b x) * w y := by
        rw [mul_assoc, mul_comm (w y), ← mul_assoc]
      have t2 : w x * w y * (b y * b y) = w x * (w y * (b y * b y)) := by rw [mul_assoc]
      have t3 : w x * w y * (ofInt 2 * (b x * b y)) = ofInt 2 * ((w x * b x) * (w y * b y)) := by
        rw [mul_left_comm (w x * w y) (ofInt 2)]
        congr 1; rw [mul_assoc, mul_left_comm (w y) (b x) (b y), ← mul_assoc]
      rw [t1, t2, t3]
    have hinner : ∀ x, sum l (fun y => w x * w y * ((b x - b y) * (b x - b y))) =
        w x * (b x * b x) * sum l w + w x * sum l (fun y => w y * (b y * b y)) -
        ofInt 2 * ((w x * b x) * sum l (fun y => w y * b y)) := by
      intro x
      rw [sum_congr (fun y _ => hexp x y), sum_sub, sum_add,
          sum_mul_left, sum_mul_left, sum_mul_left, sum_mul_left]
    rw [sum_congr (fun x _ => hinner x), sum_sub, sum_add,
        sum_mul_right, sum_mul_right, sum_mul_left, sum_mul_right]
    rw [mul_comm (sum l (fun x => w x * (b x * b x))) (sum l w), two_mul]
  rw [hdouble]
  apply sum_nonneg; intro x hx
  apply sum_nonneg; intro y hy
  exact mul_nonneg (mul_nonneg (hw x hx) (hw y hy)) (mul_self_nonneg (b x - b y))

/-- Ordinary Cauchy-Schwarz in `ZPhi`. -/
theorem cauchy_schwarz {α : Type} (l : List α) (a b : α → ZPhi) :
    sum l (fun x => a x * b x) * sum l (fun x => a x * b x) ≤
    sum l (fun x => a x * a x) * sum l (fun x => b x * b x) := by
  apply le_of_ofInt_mul_le (by omega : (0 : Int) < 2)
  apply le_of_sub_nonneg
  have hdouble :
      ofInt 2 * (sum l (fun x => a x * a x) * sum l (fun x => b x * b x)) -
      ofInt 2 * (sum l (fun x => a x * b x) * sum l (fun x => a x * b x)) =
      sum l (fun x => sum l (fun y => (a x * b y - a y * b x) * (a x * b y - a y * b x))) := by
    have hexp : ∀ x y, (a x * b y - a y * b x) * (a x * b y - a y * b x) =
        (a x * a x) * (b y * b y) + (a y * a y) * (b x * b x) -
        ofInt 2 * ((a x * b x) * (a y * b y)) := by
      intro x y
      rw [sq_sub]
      have t1 : (a x * b y) * (a x * b y) = (a x * a x) * (b y * b y) := by
        rw [mul_assoc, mul_left_comm (b y) (a x) (b y), ← mul_assoc]
      have t2 : (a y * b x) * (a y * b x) = (a y * a y) * (b x * b x) := by
        rw [mul_assoc, mul_left_comm (b x) (a y) (b x), ← mul_assoc]
      have t3 : (a x * b y) * (a y * b x) = (a x * b x) * (a y * b y) := by
        rw [mul_assoc, mul_left_comm (b y) (a y) (b x), mul_comm (b y) (b x),
            mul_left_comm (a y) (b x) (b y), ← mul_assoc]
      rw [t1, t2, t3]
    have hinner : ∀ x, sum l (fun y => (a x * b y - a y * b x) * (a x * b y - a y * b x)) =
        (a x * a x) * sum l (fun y => b y * b y) + sum l (fun y => a y * a y) * (b x * b x) -
        ofInt 2 * ((a x * b x) * sum l (fun y => a y * b y)) := by
      intro x
      rw [sum_congr (fun y _ => hexp x y), sum_sub, sum_add,
          sum_mul_left, sum_mul_right, sum_mul_left, sum_mul_left]
    rw [sum_congr (fun x _ => hinner x), sum_sub, sum_add,
        sum_mul_right, sum_mul_left, sum_mul_left, sum_mul_right, two_mul]
  rw [hdouble]
  apply sum_nonneg; intro x _
  apply sum_nonneg; intro y _
  exact mul_self_nonneg _

/-- Exact Hölder-free 4th-power inequality in `ZPhi`:
    `(∑ a_i b_i)^4 ≤ (∑ a_i)^2 * (∑ a_i^2) * (∑ b_i^4)` for `0 ≤ a_i, 0 ≤ b_i`. -/
theorem holder4_bound {α : Type} (l : List α) (a b : α → ZPhi)
    (ha : ∀ x ∈ l, 0 ≤ a x) (hb : ∀ x ∈ l, 0 ≤ b x) :
    let S := sum l (fun x => a x * b x)
    (S * S) * (S * S) ≤
    (sum l a * sum l a) * sum l (fun x => a x * a x) *
    sum l (fun x => (b x * b x) * (b x * b x)) := by
  dsimp only
  have hS0 : 0 ≤ sum l (fun x => a x * b x) := sum_nonneg (fun x hx => mul_nonneg (ha x hx) (hb x hx))
  have hstep1 := weighted_cauchy_schwarz l a b ha
  have hsq1 := sq_le_sq_of_le (mul_nonneg hS0 hS0) hstep1
  have hrearr :
      (sum l a * sum l (fun x => a x * (b x * b x))) *
      (sum l a * sum l (fun x => a x * (b x * b x))) =
      (sum l a * sum l a) *
      (sum l (fun x => a x * (b x * b x)) * sum l (fun x => a x * (b x * b x))) := by
    rw [mul_assoc, mul_left_comm (sum l (fun x => a x * (b x * b x))) (sum l a), ← mul_assoc]
  have hstep2 := cauchy_schwarz l a (fun x => b x * b x)
  have hstep3 := mul_le_mul_of_nonneg_left (mul_self_nonneg (sum l a)) hstep2
  rw [hrearr] at hsq1
  have hstep4 : (sum l a * sum l a) * (sum l (fun x => a x * a x) * sum l (fun x => (b x * b x) * (b x * b x))) =
      ((sum l a * sum l a) * sum l (fun x => a x * a x)) * sum l (fun x => (b x * b x) * (b x * b x)) :=
    (mul_assoc _ _ _).symm
  rw [hstep4] at hstep3
  exact le_trans hsq1 hstep3

theorem exists_max_mem {α : Type} (l : List α) (hne : l ≠ []) (f : α → ZPhi) :
    ∃ x0 ∈ l, ∀ x ∈ l, f x ≤ f x0 := by
  match l with
  | [] => exact absurd rfl hne
  | [a] => exact ⟨a, List.mem_cons_self .., fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hnil
      · exact le_refl _
      · cases hnil⟩
  | a :: b :: t =>
    rcases exists_max_mem (b :: t) (by simp) f with ⟨m, hm, hmax⟩
    rcases le_total (f a) (f m) with hle | hge
    · refine ⟨m, List.mem_cons_of_mem a hm, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hle
      · exact hmax x hx'
    · refine ⟨a, List.mem_cons_self .., fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_refl _
      · exact le_trans (hmax x hx') hge

theorem exists_ge_avg {α : Type} (l : List α) (hne : l ≠ []) (f : α → ZPhi) (c : ZPhi)
    (h : ofNat l.length * c ≤ sum l f) : ∃ x ∈ l, c ≤ f x := by
  rcases exists_max_mem l hne f with ⟨m, hm, hmax⟩
  refine ⟨m, hm, ?_⟩
  have hle : sum l f ≤ ofNat l.length * f m := by
    rw [← sum_const l (f m)]
    exact sum_le_sum hmax
  have hmul : ofInt (Int.ofNat l.length) * c ≤ ofInt (Int.ofNat l.length) * f m :=
    le_trans h hle
  have hpos : (0 : Int) < Int.ofNat l.length := by
    match l with
    | [] => exact absurd rfl hne
    | _ :: _ => simp
  exact le_of_ofInt_mul_le hpos hmul

end ZPhi

/-- Exact element `c0 + c1*z + c2*z^2 + c3*z^3` of `Z[zeta_5]` with `z^4 = -1 - z - z^2 - z^3`. -/
structure Zeta5 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  deriving DecidableEq, Repr

namespace Zeta5

def zero : Zeta5 := ⟨0, 0, 0, 0⟩
def one : Zeta5 := ⟨1, 0, 0, 0⟩
def ofInt (k : Int) : Zeta5 := ⟨k, 0, 0, 0⟩
def ofZPhi (x : ZPhi) : Zeta5 := ⟨x.a, 0, -x.b, -x.b⟩

def add (x y : Zeta5) : Zeta5 := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩
def neg (x : Zeta5) : Zeta5 := ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩
def sub (x y : Zeta5) : Zeta5 := ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩

def mul (x y : Zeta5) : Zeta5 :=
  let r0 := x.c0 * y.c0
  let r1 := x.c0 * y.c1 + x.c1 * y.c0
  let r2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0
  let r3 := x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0
  let r4 := x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1
  let r5 := x.c2 * y.c3 + x.c3 * y.c2
  let r6 := x.c3 * y.c3
  ⟨r0 + r5 - r4, r1 + r6 - r4, r2 - r4, r3 - r4⟩

def conj (x : Zeta5) : Zeta5 := ⟨x.c0 - x.c1, -x.c1, x.c3 - x.c1, x.c2 - x.c1⟩

def omega (r : Fin 5) : Zeta5 :=
  match r.val with
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | 3 => ⟨0, 0, 0, 1⟩
  | _ => ⟨-1, -1, -1, -1⟩

instance : Zero Zeta5 := ⟨zero⟩
instance : One Zeta5 := ⟨one⟩
instance : Add Zeta5 := ⟨add⟩
instance : Neg Zeta5 := ⟨neg⟩
instance : Sub Zeta5 := ⟨sub⟩
instance : Mul Zeta5 := ⟨mul⟩

@[simp] theorem zero_c0 : (0 : Zeta5).c0 = 0 := rfl
@[simp] theorem zero_c1 : (0 : Zeta5).c1 = 0 := rfl
@[simp] theorem zero_c2 : (0 : Zeta5).c2 = 0 := rfl
@[simp] theorem zero_c3 : (0 : Zeta5).c3 = 0 := rfl
@[simp] theorem one_c0 : (1 : Zeta5).c0 = 1 := rfl
@[simp] theorem one_c1 : (1 : Zeta5).c1 = 0 := rfl
@[simp] theorem one_c2 : (1 : Zeta5).c2 = 0 := rfl
@[simp] theorem one_c3 : (1 : Zeta5).c3 = 0 := rfl
@[simp] theorem ofInt_c0 (k : Int) : (ofInt k).c0 = k := rfl
@[simp] theorem ofInt_c1 (k : Int) : (ofInt k).c1 = 0 := rfl
@[simp] theorem ofInt_c2 (k : Int) : (ofInt k).c2 = 0 := rfl
@[simp] theorem ofInt_c3 (k : Int) : (ofInt k).c3 = 0 := rfl
@[simp] theorem ofZPhi_c0 (x : ZPhi) : (ofZPhi x).c0 = x.a := rfl
@[simp] theorem ofZPhi_c1 (x : ZPhi) : (ofZPhi x).c1 = 0 := rfl
@[simp] theorem ofZPhi_c2 (x : ZPhi) : (ofZPhi x).c2 = -x.b := rfl
@[simp] theorem ofZPhi_c3 (x : ZPhi) : (ofZPhi x).c3 = -x.b := rfl
@[simp] theorem add_c0 (x y : Zeta5) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] theorem add_c1 (x y : Zeta5) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] theorem add_c2 (x y : Zeta5) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] theorem add_c3 (x y : Zeta5) : (x + y).c3 = x.c3 + y.c3 := rfl
@[simp] theorem neg_c0 (x : Zeta5) : (-x).c0 = -x.c0 := rfl
@[simp] theorem neg_c1 (x : Zeta5) : (-x).c1 = -x.c1 := rfl
@[simp] theorem neg_c2 (x : Zeta5) : (-x).c2 = -x.c2 := rfl
@[simp] theorem neg_c3 (x : Zeta5) : (-x).c3 = -x.c3 := rfl
@[simp] theorem sub_c0 (x y : Zeta5) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] theorem sub_c1 (x y : Zeta5) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] theorem sub_c2 (x y : Zeta5) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] theorem sub_c3 (x y : Zeta5) : (x - y).c3 = x.c3 - y.c3 := rfl
@[simp] theorem conj_c0 (x : Zeta5) : (conj x).c0 = x.c0 - x.c1 := rfl
@[simp] theorem conj_c1 (x : Zeta5) : (conj x).c1 = -x.c1 := rfl
@[simp] theorem conj_c2 (x : Zeta5) : (conj x).c2 = x.c3 - x.c1 := rfl
@[simp] theorem conj_c3 (x : Zeta5) : (conj x).c3 = x.c2 - x.c1 := rfl
@[simp] theorem mul_c0 (x y : Zeta5) :
    (x * y).c0 = x.c0 * y.c0 + (x.c2 * y.c3 + x.c3 * y.c2) - (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) := rfl
@[simp] theorem mul_c1 (x y : Zeta5) :
    (x * y).c1 = (x.c0 * y.c1 + x.c1 * y.c0) + x.c3 * y.c3 - (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) := rfl
@[simp] theorem mul_c2 (x y : Zeta5) :
    (x * y).c2 = (x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0) - (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) := rfl
@[simp] theorem mul_c3 (x y : Zeta5) :
    (x * y).c3 = (x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0) - (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) := rfl

theorem ext {x y : Zeta5} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1)
    (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x; cases y; simp only at h0 h1 h2 h3; subst h0 h1 h2 h3; rfl

theorem add_comm (x y : Zeta5) : x + y = y + x := by apply ext <;> simp <;> omega
theorem add_assoc (x y z : Zeta5) : (x + y) + z = x + (y + z) := by apply ext <;> simp <;> omega
theorem zero_add (x : Zeta5) : 0 + x = x := by apply ext <;> simp
theorem add_zero (x : Zeta5) : x + 0 = x := by apply ext <;> simp
theorem add_neg_cancel (x : Zeta5) : x + (-x) = 0 := by apply ext <;> simp <;> omega
theorem sub_eq_add_neg (x y : Zeta5) : x - y = x + (-y) := by apply ext <;> simp <;> omega
theorem mul_comm (x y : Zeta5) : x * y = y * x := by apply ext <;> simp <;> grind
theorem mul_assoc (x y z : Zeta5) : (x * y) * z = x * (y * z) := by apply ext <;> simp <;> grind
theorem mul_left_comm (x y z : Zeta5) : x * (y * z) = y * (x * z) := by apply ext <;> simp <;> grind
theorem one_mul (x : Zeta5) : 1 * x = x := by apply ext <;> simp
theorem mul_one (x : Zeta5) : x * 1 = x := by apply ext <;> simp
theorem zero_mul (x : Zeta5) : 0 * x = 0 := by apply ext <;> simp
theorem mul_zero (x : Zeta5) : x * 0 = 0 := by apply ext <;> simp
theorem left_distrib (x y z : Zeta5) : x * (y + z) = x * y + x * z := by apply ext <;> simp <;> grind
theorem right_distrib (x y z : Zeta5) : (x + y) * z = x * z + y * z := by apply ext <;> simp <;> grind
theorem mul_neg (x y : Zeta5) : x * (-y) = -(x * y) := by apply ext <;> simp <;> grind
theorem neg_mul (x y : Zeta5) : (-x) * y = -(x * y) := by apply ext <;> simp <;> grind
theorem mul_sub (x y z : Zeta5) : x * (y - z) = x * y - x * z := by apply ext <;> simp <;> grind
theorem sub_mul (x y z : Zeta5) : (x - y) * z = x * z - y * z := by apply ext <;> simp <;> grind

theorem conj_add (x y : Zeta5) : conj (x + y) = conj x + conj y := by apply ext <;> simp <;> omega
theorem conj_neg (x : Zeta5) : conj (-x) = -conj x := by apply ext <;> simp <;> omega
theorem conj_sub (x y : Zeta5) : conj (x - y) = conj x - conj y := by apply ext <;> simp <;> omega
theorem conj_conj (x : Zeta5) : conj (conj x) = x := by apply ext <;> simp <;> omega
theorem conj_zero : conj 0 = 0 := rfl
theorem conj_one : conj 1 = 1 := rfl
theorem conj_ofInt (k : Int) : conj (ofInt k) = ofInt k := by apply ext <;> simp
theorem conj_ofZPhi (x : ZPhi) : conj (ofZPhi x) = ofZPhi x := by apply ext <;> simp
theorem conj_mul (x y : Zeta5) : conj (x * y) = conj x * conj y := by apply ext <;> simp <;> grind

theorem ofZPhi_injective {x y : ZPhi} (h : ofZPhi x = ofZPhi y) : x = y := by
  have ha : x.a = y.a := congrArg Zeta5.c0 h
  have hb : -x.b = -y.b := congrArg Zeta5.c2 h
  exact ZPhi.ext ha (by omega)

theorem ofZPhi_zero : ofZPhi 0 = 0 := rfl
theorem ofZPhi_one : ofZPhi 1 = 1 := rfl
theorem ofZPhi_ofInt (k : Int) : ofZPhi (ZPhi.ofInt k) = ofInt k := rfl
theorem ofZPhi_add (x y : ZPhi) : ofZPhi (x + y) = ofZPhi x + ofZPhi y := by apply ext <;> simp <;> omega
theorem ofZPhi_sub (x y : ZPhi) : ofZPhi (x - y) = ofZPhi x - ofZPhi y := by apply ext <;> simp <;> omega
theorem ofZPhi_mul (x y : ZPhi) : ofZPhi (x * y) = ofZPhi x * ofZPhi y := by apply ext <;> simp <;> grind
theorem ofInt_add (j k : Int) : ofInt (j + k) = ofInt j + ofInt k := by apply ext <;> simp
theorem ofInt_mul (j k : Int) : ofInt (j * k) = ofInt j * ofInt k := by apply ext <;> simp

/-- Exact norm-squared `|z|^2 = z * conj(z)` in `Z[phi]`. -/
def normSq (z : Zeta5) : ZPhi :=
  let p := z * conj z
  ⟨p.c0, -p.c2⟩

/-- Exact real part `2 * Re(z) = z + conj(z)` in `Z[phi]`. -/
def twoRe (z : Zeta5) : ZPhi := ⟨2 * z.c0 - z.c1, z.c1 - z.c2 - z.c3⟩

/-- Exact imaginary coordinate `I(z)` in `Z[phi]`. -/
def imagCoord (z : Zeta5) : ZPhi := ⟨z.c3 - z.c2 + z.c1, z.c2 - z.c3⟩

theorem mul_conj_eq_ofZPhi_normSq (z : Zeta5) : z * conj z = ofZPhi (normSq z) := by
  apply ext <;> simp [normSq] <;> grind

theorem add_conj_eq_ofZPhi_twoRe (z : Zeta5) : z + conj z = ofZPhi (twoRe z) := by
  apply ext <;> simp [twoRe] <;> omega

/-- Fundamental exact sum-of-squares identity in `Z[phi]`:
    `4 * |z|^2 = (2 Re z)^2 + (2 + phi) * I(z)^2`. -/
theorem four_mul_normSq_eq (z : Zeta5) :
    ZPhi.ofInt 4 * normSq z =
    twoRe z * twoRe z + ⟨2, 1⟩ * (imagCoord z * imagCoord z) := by
  apply ZPhi.ext <;> simp [normSq, twoRe, imagCoord] <;> grind

/-- Exact nonnegativity `0 ≤ |z|^2` in `Z[phi]`. -/
theorem normSq_nonneg (z : Zeta5) : (0 : ZPhi) ≤ normSq z := by
  apply ZPhi.le_of_ofInt_mul_le (by omega : (0 : Int) < 4)
  rw [ZPhi.mul_zero, four_mul_normSq_eq]
  have h1 : (0 : ZPhi) ≤ twoRe z * twoRe z := ZPhi.mul_self_nonneg _
  have h2 : (0 : ZPhi) ≤ ⟨2, 1⟩ * (imagCoord z * imagCoord z) :=
    ZPhi.mul_nonneg (ZPhi.zero_le_of_nonneg ZPhi.nonneg_two_add_phi) (ZPhi.mul_self_nonneg _)
  have h3 := ZPhi.add_le_add h1 h2
  rw [ZPhi.add_zero] at h3
  exact h3

theorem normSq_zero : normSq 0 = 0 := rfl
theorem normSq_one : normSq 1 = 1 := rfl

theorem normSq_ofInt (k : Int) : normSq (ofInt k) = ZPhi.ofInt (k * k) := by
  apply ofZPhi_injective
  rw [← mul_conj_eq_ofZPhi_normSq, conj_ofInt, ← ofInt_mul, ofZPhi_ofInt]

theorem normSq_ofZPhi (x : ZPhi) : normSq (ofZPhi x) = x * x := by
  apply ofZPhi_injective
  rw [← mul_conj_eq_ofZPhi_normSq, conj_ofZPhi, ofZPhi_mul]

theorem normSq_conj (z : Zeta5) : normSq (conj z) = normSq z := by
  apply ofZPhi_injective
  rw [← mul_conj_eq_ofZPhi_normSq, ← mul_conj_eq_ofZPhi_normSq, conj_conj, mul_comm]

theorem normSq_mul (x y : Zeta5) : normSq (x * y) = normSq x * normSq y := by
  apply ofZPhi_injective
  rw [ofZPhi_mul, ← mul_conj_eq_ofZPhi_normSq, ← mul_conj_eq_ofZPhi_normSq,
      ← mul_conj_eq_ofZPhi_normSq, conj_mul]
  rw [mul_assoc, mul_left_comm y (conj x) (conj y), ← mul_assoc]

theorem omega_zero : omega 0 = 1 := rfl

private theorem omega_add_all : ∀ r s : Fin 5, omega (r + s) = omega r * omega s := by decide
theorem omega_add (r s : Fin 5) : omega (r + s) = omega r * omega s := omega_add_all r s

private theorem omega_neg_all : ∀ r : Fin 5, omega (-r) = conj (omega r) := by decide
theorem omega_neg (r : Fin 5) : omega (-r) = conj (omega r) := omega_neg_all r

private theorem omega_sub_all : ∀ r s : Fin 5, omega (r - s) = omega r * conj (omega s) := by decide
theorem omega_sub (r s : Fin 5) : omega (r - s) = omega r * conj (omega s) := omega_sub_all r s

private theorem normSq_omega_all : ∀ r : Fin 5, normSq (omega r) = 1 := by decide
theorem normSq_omega (r : Fin 5) : normSq (omega r) = 1 := normSq_omega_all r

private theorem twoRe_omega_le_two_all : ∀ r : Fin 5, twoRe (omega r) ≤ ZPhi.ofInt 2 := by decide
theorem twoRe_omega_le_two (r : Fin 5) : twoRe (omega r) ≤ ZPhi.ofInt 2 := twoRe_omega_le_two_all r

private theorem neg_two_le_twoRe_omega_all : ∀ r : Fin 5, ZPhi.ofInt (-2) ≤ twoRe (omega r) := by decide
theorem neg_two_le_twoRe_omega (r : Fin 5) : ZPhi.ofInt (-2) ≤ twoRe (omega r) :=
  neg_two_le_twoRe_omega_all r

theorem sum_omega_fin5 :
    omega 0 + omega 1 + omega 2 + omega 3 + omega 4 = 0 := by decide

theorem ofInt_mul_twoRe_omega_le (k : Int) (r : Fin 5) :
    ZPhi.ofInt k * twoRe (omega r) ≤ ZPhi.ofInt (2 * Int.ofNat k.natAbs) := by
  by_cases hk : 0 ≤ k
  · have habs : Int.ofNat k.natAbs = k := Int.natAbs_of_nonneg hk
    rw [habs, ZPhi.ofInt_mul, ZPhi.mul_comm (ZPhi.ofInt 2)]
    exact ZPhi.mul_le_mul_of_nonneg_left (ZPhi.zero_le_of_nonneg (ZPhi.nonneg_ofInt hk))
      (twoRe_omega_le_two r)
  · have habs : Int.ofNat k.natAbs = -k := Int.ofNat_natAbs_of_nonpos (by omega)
    rw [habs]
    have h1 : ZPhi.ofInt (-k) * ZPhi.ofInt (-2) ≤ ZPhi.ofInt (-k) * twoRe (omega r) :=
      ZPhi.mul_le_mul_of_nonneg_left
        (ZPhi.zero_le_of_nonneg (ZPhi.nonneg_ofInt (by omega)))
        (neg_two_le_twoRe_omega r)
    show ZPhi.Nonneg (ZPhi.ofInt (2 * -k) - ZPhi.ofInt k * twoRe (omega r))
    have hEq : ZPhi.ofInt (2 * -k) - ZPhi.ofInt k * twoRe (omega r) =
        ZPhi.ofInt (-k) * twoRe (omega r) - ZPhi.ofInt (-k) * ZPhi.ofInt (-2) := by
      apply ZPhi.ext <;> simp <;> grind
    rw [hEq]; exact h1

/-- List sum in `Zeta5`. -/
def sum {α : Type} (l : List α) (f : α → Zeta5) : Zeta5 :=
  l.foldl (fun acc x => acc + f x) 0

private theorem sum_foldl_shift {α : Type} (l : List α) (f : α → Zeta5) (init : Zeta5) :
    l.foldl (fun acc x => acc + f x) init = init + sum l f := by
  induction l generalizing init with
  | nil => simp [sum, add_zero]
  | cons a t ih =>
    simp only [sum, List.foldl_cons]
    rw [ih (init + f a), ih (0 + f a), zero_add, add_assoc]

@[simp] theorem sum_nil {α : Type} (f : α → Zeta5) : sum [] f = 0 := rfl

theorem sum_cons {α : Type} (a : α) (t : List α) (f : α → Zeta5) :
    sum (a :: t) f = f a + sum t f := by
  simp only [sum, List.foldl_cons, zero_add]
  exact sum_foldl_shift t f (f a)

theorem sum_append {α : Type} (l1 l2 : List α) (f : α → Zeta5) :
    sum (l1 ++ l2) f = sum l1 f + sum l2 f := by
  induction l1 with
  | nil => simp [zero_add]
  | cons a t ih => rw [List.cons_append, sum_cons, sum_cons, ih, add_assoc]

theorem sum_congr {α : Type} {l : List α} {f g : α → Zeta5} (h : ∀ x ∈ l, f x = g x) :
    sum l f = sum l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [sum_cons, sum_cons, h a (List.mem_cons_self ..)]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sum_add {α : Type} (l : List α) (f g : α → Zeta5) :
    sum l (fun x => f x + g x) = sum l f + sum l g := by
  induction l with
  | nil => simp [add_zero]
  | cons a t ih =>
    rw [sum_cons, sum_cons, sum_cons, ih]
    rw [add_assoc, ← add_assoc (g a), add_comm (g a), add_assoc (sum t f), ← add_assoc]

theorem sum_sub {α : Type} (l : List α) (f g : α → Zeta5) :
    sum l (fun x => f x - g x) = sum l f - sum l g := by
  induction l with
  | nil => apply ext <;> simp
  | cons a t ih =>
    rw [sum_cons, sum_cons, sum_cons, ih]
    apply ext <;> simp <;> omega

theorem sum_mul_left {α : Type} (l : List α) (c : Zeta5) (f : α → Zeta5) :
    sum l (fun x => c * f x) = c * sum l f := by
  induction l with
  | nil => simp [mul_zero]
  | cons a t ih => rw [sum_cons, sum_cons, ih, left_distrib]

theorem sum_mul_right {α : Type} (l : List α) (f : α → Zeta5) (c : Zeta5) :
    sum l (fun x => f x * c) = sum l f * c := by
  induction l with
  | nil => simp [zero_mul]
  | cons a t ih => rw [sum_cons, sum_cons, ih, right_distrib]

theorem sum_conj {α : Type} (l : List α) (f : α → Zeta5) :
    conj (sum l f) = sum l (fun x => conj (f x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [sum_cons, sum_cons, conj_add, ih]

theorem sum_ofZPhi {α : Type} (l : List α) (f : α → ZPhi) :
    sum l (fun x => ofZPhi (f x)) = ofZPhi (ZPhi.sum l f) := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [sum_cons, ZPhi.sum_cons, ofZPhi_add, ih]

theorem sum_comm {α β : Type} (la : List α) (lb : List β) (f : α → β → Zeta5) :
    sum la (fun a => sum lb (fun b => f a b)) = sum lb (fun b => sum la (fun a => f a b)) := by
  induction la with
  | nil =>
    rw [sum_nil]
    induction lb with
    | nil => rfl
    | cons b tb ihb => rw [sum_cons, sum_nil, zero_add, ihb]
  | cons a ta iha =>
    rw [sum_cons, iha]
    have : sum lb (fun b => f a b + sum ta (fun a' => f a' b)) =
        sum lb (fun b => f a b) + sum lb (fun b => sum ta (fun a' => f a' b)) :=
      sum_add lb _ _
    rw [← this]
    exact sum_congr (fun b _ => (sum_cons a ta (fun a' => f a' b)).symm)

theorem sum_map {α β : Type} (l : List α) (g : α → β) (f : β → Zeta5) :
    sum (l.map g) f = sum l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.map_cons, sum_cons, sum_cons, ih]

theorem sum_zero {α : Type} (l : List α) : sum l (fun _ => (0 : Zeta5)) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [sum_cons, zero_add, ih]

theorem sum_const {α : Type} (l : List α) (c : Zeta5) :
    sum l (fun _ => c) = ofInt (Int.ofNat l.length) * c := by
  induction l with
  | nil => apply ext <;> simp
  | cons a t ih =>
    rw [sum_cons, ih, List.length_cons]
    have : ofInt (Int.ofNat (t.length + 1)) = 1 + ofInt (Int.ofNat t.length) := by
      apply ext <;> simp <;> omega
    rw [this, right_distrib, one_mul]

/-- Exact Cauchy-Schwarz in `Z[zeta_5]`. -/
theorem cauchy_schwarz {α : Type} (l : List α) (a b : α → Zeta5) :
    normSq (sum l (fun x => a x * conj (b x))) ≤
    ZPhi.sum l (fun x => normSq (a x)) * ZPhi.sum l (fun x => normSq (b x)) := by
  apply ZPhi.le_of_ofInt_mul_le (by omega : (0 : Int) < 2)
  apply ZPhi.le_of_sub_nonneg
  have hdouble :
      ZPhi.ofInt 2 * (ZPhi.sum l (fun x => normSq (a x)) * ZPhi.sum l (fun x => normSq (b x))) -
      ZPhi.ofInt 2 * normSq (sum l (fun x => a x * conj (b x))) =
      ZPhi.sum l (fun x => ZPhi.sum l (fun y => normSq (a x * b y - a y * b x))) := by
    apply ofZPhi_injective
    rw [ofZPhi_sub, ofZPhi_mul, ofZPhi_mul, ofZPhi_mul]
    rw [← sum_ofZPhi l (fun x => ZPhi.sum l (fun y => normSq (a x * b y - a y * b x)))]
    have hinner : ∀ x, ofZPhi (ZPhi.sum l (fun y => normSq (a x * b y - a y * b x))) =
        sum l (fun y => (a x * conj (a x)) * (b y * conj (b y)) +
                        (a y * conj (a y)) * (b x * conj (b x)) -
                        (a x * conj (b x)) * conj (a y * conj (b y)) -
                        (a y * conj (b y)) * conj (a x * conj (b x))) := by
      intro x
      rw [← sum_ofZPhi]
      apply sum_congr; intro y _
      rw [← mul_conj_eq_ofZPhi_normSq, conj_sub, conj_mul, conj_mul, mul_sub, sub_mul, sub_mul]
      have t1 : (a x * b y) * (conj (a x) * conj (b y)) = (a x * conj (a x)) * (b y * conj (b y)) := by
        rw [mul_assoc, mul_left_comm (b y) (conj (a x)) (conj (b y)), ← mul_assoc]
      have t2 : (a y * b x) * (conj (a y) * conj (b x)) = (a y * conj (a y)) * (b x * conj (b x)) := by
        rw [mul_assoc, mul_left_comm (b x) (conj (a y)) (conj (b x)), ← mul_assoc]
      have t3 : (a x * b y) * (conj (a y) * conj (b x)) = (a x * conj (b x)) * conj (a y * conj (b y)) := by
        rw [conj_mul, conj_conj, mul_assoc, mul_left_comm (b y) (conj (a y)) (conj (b x)),
            mul_comm (b y) (conj (b x)), mul_left_comm (conj (a y)) (conj (b x)) (b y), ← mul_assoc]
      have t4 : (a y * b x) * (conj (a x) * conj (b y)) = (a y * conj (b y)) * conj (a x * conj (b x)) := by
        rw [conj_mul, conj_conj, mul_assoc, mul_left_comm (b x) (conj (a x)) (conj (b y)),
            mul_comm (b x) (conj (b y)), mul_left_comm (conj (a x)) (conj (b y)) (b x), ← mul_assoc]
      rw [t1, t2, t3, t4]
      apply ext <;> simp <;> omega
    rw [sum_congr (fun x _ => hinner x)]
    have hsplit : ∀ x,
        sum l (fun y => (a x * conj (a x)) * (b y * conj (b y)) +
                        (a y * conj (a y)) * (b x * conj (b x)) -
                        (a x * conj (b x)) * conj (a y * conj (b y)) -
                        (a y * conj (b y)) * conj (a x * conj (b x))) =
        (a x * conj (a x)) * sum l (fun y => b y * conj (b y)) +
        sum l (fun y => a y * conj (a y)) * (b x * conj (b x)) -
        (a x * conj (b x)) * conj (sum l (fun y => a y * conj (b y))) -
        sum l (fun y => a y * conj (b y)) * conj (a x * conj (b x)) := by
      intro x
      rw [sum_sub, sum_sub, sum_add, sum_mul_left, sum_mul_right, sum_mul_left, sum_mul_right, ← sum_conj]
    rw [sum_congr (fun x _ => hsplit x), sum_sub, sum_sub, sum_add,
        sum_mul_right, sum_mul_left, sum_mul_right, sum_mul_left, ← sum_conj]
    have hA : ofZPhi (ZPhi.sum l (fun x => normSq (a x))) = sum l (fun x => a x * conj (a x)) := by
      rw [← sum_ofZPhi]; exact sum_congr (fun x _ => (mul_conj_eq_ofZPhi_normSq (a x)).symm)
    have hB : ofZPhi (ZPhi.sum l (fun x => normSq (b x))) = sum l (fun x => b x * conj (b x)) := by
      rw [← sum_ofZPhi]; exact sum_congr (fun x _ => (mul_conj_eq_ofZPhi_normSq (b x)).symm)
    rw [hA, hB, ← mul_conj_eq_ofZPhi_normSq, ofZPhi_ofInt]
    have h2 : ∀ z : Zeta5, ofInt 2 * z = z + z := by intro z; apply ext <;> simp <;> omega
    rw [h2, h2]
    apply ext <;> simp <;> omega
  rw [hdouble]
  apply ZPhi.sum_nonneg; intro x _
  apply ZPhi.sum_nonneg; intro y _
  exact normSq_nonneg _

theorem normSq_sum_le_len_mul_sum_normSq {α : Type} (l : List α) (f : α → Zeta5) :
    normSq (sum l f) ≤ ZPhi.ofNat l.length * ZPhi.sum l (fun x => normSq (f x)) := by
  have h := cauchy_schwarz l f (fun _ => 1)
  have h1 : sum l (fun x => f x * conj 1) = sum l f :=
    sum_congr (fun x _ => by rw [conj_one, mul_one])
  have h2 : ZPhi.sum l (fun _ => normSq 1) = ZPhi.ofNat l.length := by
    rw [normSq_one, ZPhi.sum_const, ZPhi.mul_one]
  rw [h1, h2, ZPhi.mul_comm] at h
  exact h

/-- Exact unit-modulus triangle bound for signed integer sums of 5th roots of unity. -/
theorem normSq_sum_int_omega_le {α : Type} (l : List α) (a : α → Int) (q : α → Fin 5) :
    normSq (sum l (fun x => ofInt (a x) * omega (q x))) ≤
    ZPhi.sum l (fun x => ZPhi.ofInt (Int.ofNat (a x).natAbs)) *
    ZPhi.sum l (fun x => ZPhi.ofInt (Int.ofNat (a x).natAbs)) := by
  apply ZPhi.le_of_ofInt_mul_le (by omega : (0 : Int) < 2)
  have hexp :
      ZPhi.ofInt 2 * normSq (sum l (fun x => ofInt (a x) * omega (q x))) =
      ZPhi.sum l (fun x => ZPhi.sum l (fun y =>
        ZPhi.ofInt (a x * a y) * twoRe (omega (q x - q y)))) := by
    apply ofZPhi_injective
    rw [ofZPhi_mul, ← mul_conj_eq_ofZPhi_normSq, ← sum_ofZPhi, sum_conj]
    have hinner : ∀ x,
        ofZPhi (ZPhi.sum l (fun y => ZPhi.ofInt (a x * a y) * twoRe (omega (q x - q y)))) =
        sum l (fun y =>
          (ofInt (a x) * omega (q x)) * conj (ofInt (a y) * omega (q y)) +
          (ofInt (a y) * omega (q y)) * conj (ofInt (a x) * omega (q x))) := by
      intro x
      rw [← sum_ofZPhi]
      apply sum_congr; intro y _
      rw [ofZPhi_mul, ofZPhi_ofInt, ← add_conj_eq_ofZPhi_twoRe,
          omega_sub, conj_mul, conj_conj, left_distrib,
          conj_mul, conj_mul, conj_ofInt, conj_ofInt, ofInt_mul]
      have t1 : (ofInt (a x) * ofInt (a y)) * (omega (q x) * conj (omega (q y))) =
          (ofInt (a x) * omega (q x)) * (ofInt (a y) * conj (omega (q y))) := by
        rw [mul_assoc, mul_left_comm (ofInt (a y)) (omega (q x)), ← mul_assoc]
      have t2 : (ofInt (a x) * ofInt (a y)) * (conj (omega (q x)) * omega (q y)) =
          (ofInt (a y) * omega (q y)) * (ofInt (a x) * conj (omega (q x))) := by
        rw [mul_comm (ofInt (a x)) (ofInt (a y)), mul_comm (conj (omega (q x))) (omega (q y)),
            mul_assoc, mul_left_comm (ofInt (a x)) (omega (q y)), ← mul_assoc]
      rw [t1, t2]
    rw [sum_congr (fun x _ => hinner x)]
    have hsplit : ∀ x,
        sum l (fun y =>
          (ofInt (a x) * omega (q x)) * conj (ofInt (a y) * omega (q y)) +
          (ofInt (a y) * omega (q y)) * conj (ofInt (a x) * omega (q x))) =
        (ofInt (a x) * omega (q x)) * sum l (fun y => conj (ofInt (a y) * omega (q y))) +
        sum l (fun y => ofInt (a y) * omega (q y)) * conj (ofInt (a x) * omega (q x)) := by
      intro x
      rw [sum_add, sum_mul_left, sum_mul_right]
    rw [sum_congr (fun x _ => hsplit x), sum_add, sum_mul_right, sum_mul_left, ofZPhi_ofInt]
    have h2 : ∀ z : Zeta5, ofInt 2 * z = z + z := by intro z; apply ext <;> simp <;> omega
    rw [h2]
  rw [hexp]
  have hrhs :
      ZPhi.ofInt 2 * (ZPhi.sum l (fun x => ZPhi.ofInt (Int.ofNat (a x).natAbs)) *
                      ZPhi.sum l (fun x => ZPhi.ofInt (Int.ofNat (a x).natAbs))) =
      ZPhi.sum l (fun x => ZPhi.sum l (fun y =>
        ZPhi.ofInt (2 * Int.ofNat (a x * a y).natAbs))) := by
    rw [← ZPhi.sum_mul_right, ← ZPhi.sum_mul_left]
    apply ZPhi.sum_congr; intro x _
    rw [ZPhi.mul_left_comm, ← ZPhi.sum_mul_left, ← ZPhi.sum_mul_left]
    apply ZPhi.sum_congr; intro y _
    rw [← ZPhi.ofInt_mul, ← ZPhi.ofInt_mul, Int.natAbs_mul]
    apply ZPhi.ext <;> simp <;> grind
  rw [hrhs]
  apply ZPhi.sum_le_sum; intro x _
  apply ZPhi.sum_le_sum; intro y _
  exact ofInt_mul_twoRe_omega_le (a x * a y) (q x - q y)

end Zeta5
end M03Effective
