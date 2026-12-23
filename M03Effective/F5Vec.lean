/-
  M03Effective/F5Vec.lean
  Vector spaces F_5^n, exact enumeration, sum-reindexing bijections,
  exact Z[zeta_5] character orthogonality, DFT & Parseval, matrices,
  affine hyperplane/coset partitions, linear sections, and the exact
  Witt / Chevalley-Warning maximal isotropic subspace theorem over F_5^n.
-/
import M03Effective.ZPhiZeta5

namespace M03Effective

/-- Multiplicative inverse in `Fin 5` (`0⁻¹ = 0`). -/
def inv5 (a : Fin 5) : Fin 5 :=
  match a.val with
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | 4 => 4
  | _ => 0

theorem mul_inv5 (a : Fin 5) (ha : a ≠ 0) : a * inv5 a = 1 := by
  revert a ha; decide

theorem inv5_mul (a : Fin 5) (ha : a ≠ 0) : inv5 a * a = 1 := by
  revert a ha; decide

theorem f5_add_comm (a b : Fin 5) : a + b = b + a := by revert a b; decide
theorem f5_add_assoc (a b c : Fin 5) : (a + b) + c = a + (b + c) := by revert a b c; decide
theorem f5_add_zero (a : Fin 5) : a + 0 = a := by revert a; decide
theorem f5_zero_add (a : Fin 5) : 0 + a = a := by revert a; decide
theorem f5_add_neg (a : Fin 5) : a + (-a) = 0 := by revert a; decide
theorem f5_neg_add (a b : Fin 5) : -(a + b) = -a + (-b) := by revert a b; decide
theorem f5_neg_neg (a : Fin 5) : -(-a) = a := by revert a; decide
theorem f5_sub_eq_add_neg (a b : Fin 5) : a - b = a + (-b) := by revert a b; decide
theorem f5_mul_comm (a b : Fin 5) : a * b = b * a := by revert a b; decide
theorem f5_mul_assoc (a b c : Fin 5) : (a * b) * c = a * (b * c) := by revert a b c; decide
theorem f5_one_mul (a : Fin 5) : 1 * a = a := by revert a; decide
theorem f5_mul_one (a : Fin 5) : a * 1 = a := by revert a; decide
theorem f5_zero_mul (a : Fin 5) : 0 * a = 0 := by revert a; decide
theorem f5_mul_zero (a : Fin 5) : a * 0 = 0 := by revert a; decide
theorem f5_left_distrib (a b c : Fin 5) : a * (b + c) = a * b + a * c := by revert a b c; decide
theorem f5_right_distrib (a b c : Fin 5) : (a + b) * c = a * c + b * c := by revert a b c; decide
theorem f5_mul_neg (a b : Fin 5) : a * (-b) = -(a * b) := by revert a b; decide
theorem f5_neg_mul (a b : Fin 5) : (-a) * b = -(a * b) := by revert a b; decide
theorem f5_mul_sub (a b c : Fin 5) : a * (b - c) = a * b - a * c := by revert a b c; decide
theorem f5_sub_mul (a b c : Fin 5) : (a - b) * c = a * c - b * c := by revert a b c; decide

/-- List of all 5 elements of `Fin 5`. -/
def allF5 : List (Fin 5) := [0, 1, 2, 3, 4]

theorem mem_allF5 (a : Fin 5) : a ∈ allF5 := by revert a; decide
theorem allF5_nodup : allF5.Nodup := by decide
theorem allF5_length : allF5.length = 5 := rfl

/-- Vectors in `F_5^n`. -/
abbrev Vec5 (n : Nat) := Fin n → Fin 5

/-- Decidable equality on `Vec5 n` via `List.finRange n`. -/
instance instDecidableEqVec5 (n : Nat) : DecidableEq (Vec5 n) := fun u v =>
  if h : (List.finRange n).all (fun i => decide (u i = v i)) then
    isTrue (by
      funext i
      have hi : i ∈ List.finRange n := List.mem_finRange i
      have h1 := List.all_eq_true.mp h i hi
      exact of_decide_eq_true h1)
  else
    isFalse (by
      intro heq
      apply h
      rw [List.all_eq_true]
      intro i _
      exact decide_eq_true (congrFun heq i))

def vZero {n : Nat} : Vec5 n := fun _ => 0
def vAdd {n : Nat} (u v : Vec5 n) : Vec5 n := fun i => u i + v i
def vNeg {n : Nat} (u : Vec5 n) : Vec5 n := fun i => -(u i)
def vSub {n : Nat} (u v : Vec5 n) : Vec5 n := fun i => u i - v i
def vSmul {n : Nat} (c : Fin 5) (u : Vec5 n) : Vec5 n := fun i => c * u i

instance {n : Nat} : Zero (Vec5 n) := ⟨vZero⟩
instance {n : Nat} : Add (Vec5 n) := ⟨vAdd⟩
instance {n : Nat} : Neg (Vec5 n) := ⟨vNeg⟩
instance {n : Nat} : Sub (Vec5 n) := ⟨vSub⟩

@[simp] theorem vZero_apply {n : Nat} (i : Fin n) : (0 : Vec5 n) i = 0 := rfl
@[simp] theorem vAdd_apply {n : Nat} (u v : Vec5 n) (i : Fin n) : (u + v) i = u i + v i := rfl
@[simp] theorem vNeg_apply {n : Nat} (u : Vec5 n) (i : Fin n) : (-u) i = -(u i) := rfl
@[simp] theorem vSub_apply {n : Nat} (u v : Vec5 n) (i : Fin n) : (u - v) i = u i - v i := rfl
@[simp] theorem vSmul_apply {n : Nat} (c : Fin 5) (u : Vec5 n) (i : Fin n) :
    (vSmul c u) i = c * u i := rfl

theorem vAdd_comm {n : Nat} (u v : Vec5 n) : u + v = v + u := by
  funext i; exact f5_add_comm (u i) (v i)
theorem vAdd_assoc {n : Nat} (u v w : Vec5 n) : (u + v) + w = u + (v + w) := by
  funext i; exact f5_add_assoc (u i) (v i) (w i)
theorem vAdd_zero {n : Nat} (u : Vec5 n) : u + 0 = u := by
  funext i; exact f5_add_zero (u i)
theorem vZero_add {n : Nat} (u : Vec5 n) : 0 + u = u := by
  funext i; exact f5_zero_add (u i)
theorem vAdd_neg {n : Nat} (u : Vec5 n) : u + (-u) = 0 := by
  funext i; exact f5_add_neg (u i)
theorem vNeg_add {n : Nat} (u v : Vec5 n) : -(u + v) = -u + (-v) := by
  funext i; exact f5_neg_add (u i) (v i)
theorem vNeg_neg {n : Nat} (u : Vec5 n) : -(-u) = u := by
  funext i; exact f5_neg_neg (u i)
theorem vSub_eq_add_neg {n : Nat} (u v : Vec5 n) : u - v = u + (-v) := by
  funext i; exact f5_sub_eq_add_neg (u i) (v i)
theorem vAdd_sub_cancel {n : Nat} (u v : Vec5 n) : (u + v) - v = u := by
  funext i; rw [vSub_apply, vAdd_apply, f5_sub_eq_add_neg, f5_add_assoc, f5_add_neg, f5_add_zero]
theorem vSub_add_cancel {n : Nat} (u v : Vec5 n) : (u - v) + v = u := by
  funext i; rw [vAdd_apply, vSub_apply, f5_sub_eq_add_neg, f5_add_assoc, f5_add_comm (-v i), f5_add_neg, f5_add_zero]
theorem vSmul_zero {n : Nat} (c : Fin 5) : vSmul c (0 : Vec5 n) = 0 := by
  funext i; exact f5_mul_zero c
theorem vZero_smul {n : Nat} (u : Vec5 n) : vSmul 0 u = 0 := by
  funext i; exact f5_zero_mul (u i)
theorem vOne_smul {n : Nat} (u : Vec5 n) : vSmul 1 u = u := by
  funext i; exact f5_one_mul (u i)
theorem vSmul_add {n : Nat} (c : Fin 5) (u v : Vec5 n) :
    vSmul c (u + v) = vSmul c u + vSmul c v := by
  funext i; exact f5_left_distrib c (u i) (v i)
theorem vAdd_smul {n : Nat} (a b : Fin 5) (u : Vec5 n) :
    vSmul (a + b) u = vSmul a u + vSmul b u := by
  funext i; exact f5_right_distrib a b (u i)
theorem vSmul_smul {n : Nat} (a b : Fin 5) (u : Vec5 n) :
    vSmul a (vSmul b u) = vSmul (a * b) u := by
  funext i; exact (f5_mul_assoc a b (u i)).symm
theorem vSmul_neg {n : Nat} (c : Fin 5) (u : Vec5 n) : vSmul c (-u) = -(vSmul c u) := by
  funext i; exact f5_mul_neg c (u i)
theorem vNeg_smul {n : Nat} (c : Fin 5) (u : Vec5 n) : vSmul (-c) u = -(vSmul c u) := by
  funext i; exact f5_neg_mul c (u i)

/-- Standard basis vector `e_k` in `F_5^n`. -/
def stdBasis {n : Nat} (k : Fin n) : Vec5 n := fun i => if i = k then 1 else 0

/-- Prepend a head coordinate to a `Vec5 n` to obtain a `Vec5 (n + 1)`. -/
def vCons {n : Nat} (a : Fin 5) (u : Vec5 n) : Vec5 (n + 1) :=
  fun i => if h : i.val = 0 then a else u ⟨i.val - 1, by omega⟩

def vHead {n : Nat} (u : Vec5 (n + 1)) : Fin 5 := u ⟨0, Nat.zero_lt_succ n⟩
def vTail {n : Nat} (u : Vec5 (n + 1)) : Vec5 n := fun i => u ⟨i.val + 1, by omega⟩

theorem vHead_vCons {n : Nat} (a : Fin 5) (u : Vec5 n) : vHead (vCons a u) = a := by
  simp [vHead, vCons]

theorem vTail_vCons {n : Nat} (a : Fin 5) (u : Vec5 n) : vTail (vCons a u) = u := by
  funext i; simp [vTail, vCons]

theorem vCons_vHead_vTail {n : Nat} (u : Vec5 (n + 1)) : vCons (vHead u) (vTail u) = u := by
  funext ⟨k, hk⟩
  cases k with
  | zero => simp [vCons, vHead]
  | succ j => simp [vCons, vTail]

theorem vCons_inj {n : Nat} {a b : Fin 5} {u v : Vec5 n} (h : vCons a u = vCons b v) :
    a = b ∧ u = v := by
  constructor
  · have := congrArg vHead h; simpa [vHead_vCons] using this
  · have := congrArg vTail h; simpa [vTail_vCons] using this

/-- Canonical duplicate-free enumeration of all `5^n` elements of `F_5^n`. -/
def allVec5 : (n : Nat) → List (Vec5 n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => allF5.flatMap (fun a => (allVec5 n).map (vCons a))

theorem mem_allVec5 : ∀ (n : Nat) (v : Vec5 n), v ∈ allVec5 n
  | 0, v => by
    have hv : v = fun i => Fin.elim0 i := by funext i; exact Fin.elim0 i
    subst hv; simp [allVec5]
  | n + 1, v => by
    simp only [allVec5, List.mem_flatMap, List.mem_map]
    exact ⟨vHead v, mem_allF5 _, vTail v, mem_allVec5 n _, vCons_vHead_vTail v⟩

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ a ∈ l, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx)),
        Nat.succ_mul, Nat.add_comm]

theorem allVec5_length : ∀ n : Nat, (allVec5 n).length = 5 ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [allVec5]
    rw [length_flatMap_const allF5 _ (5 ^ n) (fun _ _ => by rw [List.length_map, allVec5_length n])]
    rw [allF5_length, Nat.pow_succ, Nat.mul_comm]

theorem allVec5_ne_nil (n : Nat) : allVec5 n ≠ [] := by
  intro h
  have hl := allVec5_length n
  rw [h, List.length_nil] at hl
  have hp : 0 < 5 ^ n := Nat.pow_pos (by omega)
  omega

private theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨x, hx, hfx⟩
    exact hl.1 (hf x a hfx ▸ hx)

private theorem nodup_flatMap_disjoint {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ y, y ∈ f a → y ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (List.mem_cons_self ..),
      ih hl.2 (fun x hx => hf x (List.mem_cons_of_mem a hx))
        (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne),
      ?_⟩
    intro y hy1 z hz heq
    subst heq
    rcases List.mem_flatMap.mp hz with ⟨b, hb, hyb⟩
    have hne : a ≠ b := fun h => hl.1 (h ▸ hb)
    exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hne y hy1 hyb

theorem allVec5_nodup : ∀ n : Nat, (allVec5 n).Nodup
  | 0 => by simp [allVec5]
  | n + 1 => by
    apply nodup_flatMap_disjoint allF5_nodup
    · intro a _
      exact nodup_map_of_inj (fun x y h => (vCons_inj h).2) (allVec5_nodup n)
    · intro a _ b _ hab y hy1 hy2
      rcases List.mem_map.mp hy1 with ⟨u, _, rfl⟩
      rcases List.mem_map.mp hy2 with ⟨v, _, hv⟩
      exact hab (vCons_inj hv).1.symm

/-- Exact dot product on `F_5^n`. -/
def dot {n : Nat} (u v : Vec5 n) : Fin 5 :=
  (List.finRange n).foldl (fun acc i => acc + u i * v i) 0

private theorem foldl_f5_shift {α : Type} (l : List α) (f : α → Fin 5) (init : Fin 5) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (init + f a), ih (0 + f a), f5_zero_add, f5_add_assoc]

private theorem foldl_f5_congr {α : Type} {l : List α} {f g : α → Fin 5}
    (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, f5_zero_add]
    rw [foldl_f5_shift t f (f a), foldl_f5_shift t g (g a),
        h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem foldl_f5_add {α : Type} (l : List α) (f g : α → Fin 5) :
    l.foldl (fun acc x => acc + (f x + g x)) 0 =
    l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, f5_zero_add]
    rw [foldl_f5_shift t _ (f a + g a), foldl_f5_shift t f (f a), foldl_f5_shift t g (g a), ih]
    rw [f5_add_assoc, ← f5_add_assoc (g a), f5_add_comm (g a), f5_add_assoc, ← f5_add_assoc]

private theorem foldl_f5_mul_left {α : Type} (l : List α) (c : Fin 5) (f : α → Fin 5) :
    l.foldl (fun acc x => acc + c * f x) 0 = c * l.foldl (fun acc x => acc + f x) 0 := by
  induction l with
  | nil => simp [f5_mul_zero]
  | cons a t ih =>
    simp only [List.foldl_cons, f5_zero_add]
    rw [foldl_f5_shift t _ (c * f a), foldl_f5_shift t f (f a), ih, f5_left_distrib]

private theorem foldl_f5_zero {α : Type} (l : List α) :
    l.foldl (fun acc (_ : α) => acc + (0 : Fin 5)) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.foldl_cons, f5_zero_add]; exact ih

theorem dot_comm {n : Nat} (u v : Vec5 n) : dot u v = dot v u :=
  foldl_f5_congr (fun i _ => f5_mul_comm (u i) (v i))

theorem dot_add_left {n : Nat} (u v w : Vec5 n) : dot (u + v) w = dot u w + dot v w := by
  unfold dot
  rw [foldl_f5_congr (fun i _ => by simp only [vAdd_apply]; exact f5_right_distrib (u i) (v i) (w i))]
  exact foldl_f5_add _ _ _

theorem dot_add_right {n : Nat} (u v w : Vec5 n) : dot u (v + w) = dot u v + dot u w := by
  rw [dot_comm, dot_add_left, dot_comm v u, dot_comm w u]

theorem dot_smul_left {n : Nat} (c : Fin 5) (u v : Vec5 n) : dot (vSmul c u) v = c * dot u v := by
  unfold dot
  rw [foldl_f5_congr (fun i _ => by simp only [vSmul_apply]; exact f5_mul_assoc c (u i) (v i))]
  exact foldl_f5_mul_left _ c _

theorem dot_smul_right {n : Nat} (c : Fin 5) (u v : Vec5 n) : dot u (vSmul c v) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

theorem dot_zero_left {n : Nat} (u : Vec5 n) : dot 0 u = 0 := by
  unfold dot
  rw [foldl_f5_congr (fun i _ => by simp only [vZero_apply]; exact f5_zero_mul (u i))]
  exact foldl_f5_zero _

theorem dot_zero_right {n : Nat} (u : Vec5 n) : dot u 0 = 0 := by
  rw [dot_comm, dot_zero_left]

theorem dot_neg_left {n : Nat} (u v : Vec5 n) : dot (-u) v = -dot u v := by
  have h : -u = vSmul (-1) u := by funext i; simp; revert u; intro u; generalize u i = x; revert x; decide
  rw [h, dot_smul_left]
  generalize dot u v = y; revert y; decide

theorem dot_neg_right {n : Nat} (u v : Vec5 n) : dot u (-v) = -dot u v := by
  rw [dot_comm, dot_neg_left, dot_comm]

theorem dot_sub_left {n : Nat} (u v w : Vec5 n) : dot (u - v) w = dot u w - dot v w := by
  rw [vSub_eq_add_neg, dot_add_left, dot_neg_left, f5_sub_eq_add_neg]

theorem dot_sub_right {n : Nat} (u v w : Vec5 n) : dot u (v - w) = dot u v - dot u w := by
  rw [dot_comm, dot_sub_left, dot_comm v u, dot_comm w u]

theorem dot_stdBasis_right {n : Nat} (u : Vec5 n) (k : Fin n) : dot u (stdBasis k) = u k := by
  unfold dot stdBasis
  have h : ∀ (l : List (Fin n)), l.Nodup →
      l.foldl (fun acc i => acc + u i * (if i = k then (1 : Fin 5) else 0)) 0 =
      if k ∈ l then u k else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hl
      simp only [List.foldl_cons, f5_zero_add]
      rw [foldl_f5_shift t _ _, ih hl.2]
      by_cases hak : a = k
      · subst hak
        simp [hl.1, f5_mul_one]
      · have hne : (k = a) = False := eq_false (fun h => hak h.symm)
        simp [hak, hne, f5_mul_zero]
  rw [h (List.finRange n) (List.nodup_finRange n)]
  simp [List.mem_finRange]

theorem dot_stdBasis_left {n : Nat} (k : Fin n) (u : Vec5 n) : dot (stdBasis k) u = u k := by
  rw [dot_comm, dot_stdBasis_right]

theorem dot_vCons {n : Nat} (a b : Fin 5) (u v : Vec5 n) :
    dot (vCons a u) (vCons b v) = a * b + dot u v := by
  unfold dot
  have hfr : List.finRange (n + 1) = ⟨0, Nat.zero_lt_succ n⟩ :: (List.finRange n).map Fin.succ :=
    List.finRange_succ
  rw [hfr, List.foldl_cons, f5_zero_add, foldl_f5_shift]
  have h0 : vCons a u ⟨0, Nat.zero_lt_succ n⟩ * vCons b v ⟨0, Nat.zero_lt_succ n⟩ = a * b := by
    simp [vCons]
  rw [h0]
  congr 1
  rw [List.foldl_map]
  exact foldl_f5_congr (fun i _ => by simp [vCons, Fin.succ])

/-- Exact integer list sum (used for Gowers norms and counting). -/
def sumInt {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldl (fun acc x => acc + f x) 0

private theorem sumInt_foldl_shift {α : Type} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + sumInt l f := by
  induction l generalizing init with
  | nil => simp [sumInt]
  | cons a t ih =>
    simp only [sumInt, List.foldl_cons]
    rw [ih (init + f a), ih (0 + f a)]; omega

@[simp] theorem sumInt_nil {α : Type} (f : α → Int) : sumInt [] f = 0 := rfl

theorem sumInt_cons {α : Type} (a : α) (t : List α) (f : α → Int) :
    sumInt (a :: t) f = f a + sumInt t f := by
  simp only [sumInt, List.foldl_cons, Int.zero_add]
  exact sumInt_foldl_shift t f (f a)

theorem sumInt_append {α : Type} (l1 l2 : List α) (f : α → Int) :
    sumInt (l1 ++ l2) f = sumInt l1 f + sumInt l2 f := by
  induction l1 with
  | nil => simp
  | cons a t ih => rw [List.cons_append, sumInt_cons, sumInt_cons, ih]; omega

theorem sumInt_congr {α : Type} {l : List α} {f g : α → Int} (h : ∀ x ∈ l, f x = g x) :
    sumInt l f = sumInt l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [sumInt_cons, sumInt_cons, h a (List.mem_cons_self ..),
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumInt_add {α : Type} (l : List α) (f g : α → Int) :
    sumInt l (fun x => f x + g x) = sumInt l f + sumInt l g := by
  induction l with
  | nil => simp
  | cons a t ih => rw [sumInt_cons, sumInt_cons, sumInt_cons, ih]; omega

theorem sumInt_sub {α : Type} (l : List α) (f g : α → Int) :
    sumInt l (fun x => f x - g x) = sumInt l f - sumInt l g := by
  induction l with
  | nil => simp
  | cons a t ih => rw [sumInt_cons, sumInt_cons, sumInt_cons, ih]; omega

theorem sumInt_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumInt l (fun x => c * f x) = c * sumInt l f := by
  induction l with
  | nil => simp
  | cons a t ih => rw [sumInt_cons, sumInt_cons, ih, Int.mul_add]

theorem sumInt_mul_right {α : Type} (l : List α) (f : α → Int) (c : Int) :
    sumInt l (fun x => f x * c) = sumInt l f * c := by
  induction l with
  | nil => simp
  | cons a t ih => rw [sumInt_cons, sumInt_cons, ih, Int.add_mul]

theorem sumInt_const {α : Type} (l : List α) (c : Int) :
    sumInt l (fun _ => c) = Int.ofNat l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [sumInt_cons, ih, List.length_cons]
    have hlen : Int.ofNat (t.length + 1) = 1 + Int.ofNat t.length := by grind
    rw [hlen, Int.add_mul, Int.one_mul]

theorem sumInt_comm {α β : Type} (la : List α) (lb : List β) (f : α → β → Int) :
    sumInt la (fun a => sumInt lb (fun b => f a b)) =
    sumInt lb (fun b => sumInt la (fun a => f a b)) := by
  induction la with
  | nil =>
    rw [sumInt_nil]
    induction lb with
    | nil => rfl
    | cons b tb ihb => rw [sumInt_cons, sumInt_nil, Int.zero_add, ihb]
  | cons a ta iha =>
    rw [sumInt_cons, iha]
    have : sumInt lb (fun b => f a b + sumInt ta (fun a' => f a' b)) =
        sumInt lb (fun b => f a b) + sumInt lb (fun b => sumInt ta (fun a' => f a' b)) :=
      sumInt_add lb _ _
    rw [← this]
    exact sumInt_congr (fun b _ => (sumInt_cons a ta (fun a' => f a' b)).symm)

theorem sumInt_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    sumInt (l.map g) f = sumInt l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.map_cons, sumInt_cons, sumInt_cons, ih]

theorem sumInt_le_sumInt {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ x ∈ l, f x ≤ g x) : sumInt l f ≤ sumInt l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a t ih =>
    rw [sumInt_cons, sumInt_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sumInt_nonneg {α : Type} {l : List α} {f : α → Int}
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ sumInt l f := by
  have hz : sumInt l (fun _ => (0 : Int)) = 0 := by rw [sumInt_const]; simp
  rw [← hz]; exact sumInt_le_sumInt h

theorem sumInt_cauchy_schwarz {α : Type} (l : List α) (a b : α → Int) :
    sumInt l (fun x => a x * b x) * sumInt l (fun x => a x * b x) ≤
    sumInt l (fun x => a x * a x) * sumInt l (fun x => b x * b x) := by
  have hL : ∀ g : α → Int, ZPhi.sum l (fun x => ZPhi.ofInt (g x)) = ZPhi.ofInt (sumInt l g) := by
    intro g
    induction l with
    | nil => rfl
    | cons x t ih => rw [ZPhi.sum_cons, sumInt_cons, ih, ZPhi.ofInt_add]
  have h := ZPhi.cauchy_schwarz l (fun x => ZPhi.ofInt (a x)) (fun x => ZPhi.ofInt (b x))
  have e1 : ZPhi.sum l (fun x => ZPhi.ofInt (a x) * ZPhi.ofInt (b x)) =
      ZPhi.ofInt (sumInt l (fun x => a x * b x)) := by
    rw [ZPhi.sum_congr (fun x _ => (ZPhi.ofInt_mul (a x) (b x)).symm), hL]
  have e2 : ZPhi.sum l (fun x => ZPhi.ofInt (a x) * ZPhi.ofInt (a x)) =
      ZPhi.ofInt (sumInt l (fun x => a x * a x)) := by
    rw [ZPhi.sum_congr (fun x _ => (ZPhi.ofInt_mul (a x) (a x)).symm), hL]
  have e3 : ZPhi.sum l (fun x => ZPhi.ofInt (b x) * ZPhi.ofInt (b x)) =
      ZPhi.ofInt (sumInt l (fun x => b x * b x)) := by
    rw [ZPhi.sum_congr (fun x _ => (ZPhi.ofInt_mul (b x) (b x)).symm), hL]
  rw [e1, e2, e3, ← ZPhi.ofInt_mul, ← ZPhi.ofInt_mul, ZPhi.ofInt_le_ofInt_iff] at h
  exact h

theorem sumInt_sq_le_len_mul_sum_sq {α : Type} (l : List α) (a : α → Int) :
    sumInt l a * sumInt l a ≤ Int.ofNat l.length * sumInt l (fun x => a x * a x) := by
  have h := sumInt_cauchy_schwarz l a (fun _ => 1)
  have e1 : sumInt l (fun x => a x * 1) = sumInt l a := sumInt_congr (fun x _ => Int.mul_one (a x))
  have e2 : sumInt l (fun _ => (1 : Int) * 1) = Int.ofNat l.length := by rw [sumInt_const]; simp
  rw [e1, e2] at h
  rw [Int.mul_comm (Int.ofNat l.length)]
  exact h

theorem sumZPhi_ofInt {α : Type} (l : List α) (f : α → Int) :
    ZPhi.sum l (fun x => ZPhi.ofInt (f x)) = ZPhi.ofInt (sumInt l f) := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [ZPhi.sum_cons, sumInt_cons, ih, ZPhi.ofInt_add]

theorem sumZeta5_ofInt {α : Type} (l : List α) (f : α → Int) :
    Zeta5.sum l (fun x => Zeta5.ofInt (f x)) = Zeta5.ofInt (sumInt l f) := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [Zeta5.sum_cons, sumInt_cons, ih, Zeta5.ofInt_add]

/-- Generic permutation-invariance of list sums (works for `Int`, `ZPhi`, `Zeta5`). -/
theorem sumInt_perm {α : Type} {l1 l2 : List α} (hp : l1.Perm l2) (f : α → Int) :
    sumInt l1 f = sumInt l2 f := by
  induction hp with
  | nil => rfl
  | cons x _ ih => rw [sumInt_cons, sumInt_cons, ih]
  | swap x y l => rw [sumInt_cons, sumInt_cons, sumInt_cons, sumInt_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sumZPhi_perm {α : Type} {l1 l2 : List α} (hp : l1.Perm l2) (f : α → ZPhi) :
    ZPhi.sum l1 f = ZPhi.sum l2 f := by
  induction hp with
  | nil => rfl
  | cons x _ ih => rw [ZPhi.sum_cons, ZPhi.sum_cons, ih]
  | swap x y l =>
    rw [ZPhi.sum_cons, ZPhi.sum_cons, ZPhi.sum_cons, ZPhi.sum_cons,
        ← ZPhi.add_assoc, ZPhi.add_comm (f y) (f x), ZPhi.add_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sumZeta5_perm {α : Type} {l1 l2 : List α} (hp : l1.Perm l2) (f : α → Zeta5) :
    Zeta5.sum l1 f = Zeta5.sum l2 f := by
  induction hp with
  | nil => rfl
  | cons x _ ih => rw [Zeta5.sum_cons, Zeta5.sum_cons, ih]
  | swap x y l =>
    rw [Zeta5.sum_cons, Zeta5.sum_cons, Zeta5.sum_cons, Zeta5.sum_cons,
        ← Zeta5.add_assoc, Zeta5.add_comm (f y) (f x), Zeta5.add_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Any two `Nodup` lists with the same membership are permutations. -/
theorem perm_of_nodup_iff {α : Type} [DecidableEq α] {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1.Perm l2 :=
  (List.perm_ext_iff_of_nodup h1 h2).mpr heq

/-- Any bijection `g : Vec5 n → Vec5 n` induces a permutation of `allVec5 n`. -/
theorem perm_map_allVec5_of_bij {n : Nat} (g ginv : Vec5 n → Vec5 n)
    (h1 : ∀ x, ginv (g x) = x) (h2 : ∀ y, g (ginv y) = y) :
    ((allVec5 n).map g).Perm (allVec5 n) := by
  apply perm_of_nodup_iff
  · exact nodup_map_of_inj (fun x y hxy => by rw [← h1 x, ← h1 y, hxy]) (allVec5_nodup n)
  · exact allVec5_nodup n
  · intro y
    constructor
    · intro _; exact mem_allVec5 n y
    · intro _; exact List.mem_map.mpr ⟨ginv y, mem_allVec5 n _, h2 y⟩

theorem sumInt_bij {n : Nat} (g ginv : Vec5 n → Vec5 n)
    (h1 : ∀ x, ginv (g x) = x) (h2 : ∀ y, g (ginv y) = y) (f : Vec5 n → Int) :
    sumInt (allVec5 n) (fun x => f (g x)) = sumInt (allVec5 n) f := by
  rw [← sumInt_map]
  exact sumInt_perm (perm_map_allVec5_of_bij g ginv h1 h2) f

theorem sumZPhi_bij {n : Nat} (g ginv : Vec5 n → Vec5 n)
    (h1 : ∀ x, ginv (g x) = x) (h2 : ∀ y, g (ginv y) = y) (f : Vec5 n → ZPhi) :
    ZPhi.sum (allVec5 n) (fun x => f (g x)) = ZPhi.sum (allVec5 n) f := by
  rw [← ZPhi.sum_map]
  exact sumZPhi_perm (perm_map_allVec5_of_bij g ginv h1 h2) f

theorem sumZeta5_bij {n : Nat} (g ginv : Vec5 n → Vec5 n)
    (h1 : ∀ x, ginv (g x) = x) (h2 : ∀ y, g (ginv y) = y) (f : Vec5 n → Zeta5) :
    Zeta5.sum (allVec5 n) (fun x => f (g x)) = Zeta5.sum (allVec5 n) f := by
  rw [← Zeta5.sum_map]
  exact sumZeta5_perm (perm_map_allVec5_of_bij g ginv h1 h2) f

theorem sumInt_add_right {n : Nat} (s : Vec5 n) (f : Vec5 n → Int) :
    sumInt (allVec5 n) (fun x => f (x + s)) = sumInt (allVec5 n) f :=
  sumInt_bij (fun x => x + s) (fun y => y - s) (fun x => vAdd_sub_cancel x s)
    (fun y => vSub_add_cancel y s) f

theorem sumZPhi_add_right {n : Nat} (s : Vec5 n) (f : Vec5 n → ZPhi) :
    ZPhi.sum (allVec5 n) (fun x => f (x + s)) = ZPhi.sum (allVec5 n) f :=
  sumZPhi_bij (fun x => x + s) (fun y => y - s) (fun x => vAdd_sub_cancel x s)
    (fun y => vSub_add_cancel y s) f

theorem sumZeta5_add_right {n : Nat} (s : Vec5 n) (f : Vec5 n → Zeta5) :
    Zeta5.sum (allVec5 n) (fun x => f (x + s)) = Zeta5.sum (allVec5 n) f :=
  sumZeta5_bij (fun x => x + s) (fun y => y - s) (fun x => vAdd_sub_cancel x s)
    (fun y => vSub_add_cancel y s) f

theorem sumInt_smul {n : Nat} (c : Fin 5) (hc : c ≠ 0) (f : Vec5 n → Int) :
    sumInt (allVec5 n) (fun x => f (vSmul c x)) = sumInt (allVec5 n) f :=
  sumInt_bij (vSmul c) (vSmul (inv5 c))
    (fun x => by rw [vSmul_smul, inv5_mul c hc, vOne_smul])
    (fun y => by rw [vSmul_smul, mul_inv5 c hc, vOne_smul]) f

theorem sumZeta5_smul {n : Nat} (c : Fin 5) (hc : c ≠ 0) (f : Vec5 n → Zeta5) :
    Zeta5.sum (allVec5 n) (fun x => f (vSmul c x)) = Zeta5.sum (allVec5 n) f :=
  sumZeta5_bij (vSmul c) (vSmul (inv5 c))
    (fun x => by rw [vSmul_smul, inv5_mul c hc, vOne_smul])
    (fun y => by rw [vSmul_smul, mul_inv5 c hc, vOne_smul]) f

/-- Any nonzero vector in `F_5^n` has at least one nonzero coordinate. -/
theorem exists_nonzero_coord {n : Nat} (v : Vec5 n) (hv : v ≠ 0) :
    ∃ k : Fin n, v k ≠ 0 := by
  have haux : ∀ l : List (Fin n), (∀ k ∈ l, v k = 0) ∨ (∃ k ∈ l, v k ≠ 0) := by
    intro l
    induction l with
    | nil => left; intro k hk; cases hk
    | cons a t ih =>
      by_cases ha : v a = 0
      · rcases ih with ht | ⟨k, hk, hvk⟩
        · left; intro k hk
          rcases List.mem_cons.mp hk with rfl | hkt
          · exact ha
          · exact ht k hkt
        · right; exact ⟨k, List.mem_cons_of_mem a hk, hvk⟩
      · right; exact ⟨a, List.mem_cons_self .., ha⟩
  rcases haux (List.finRange n) with hall | ⟨k, _, hk⟩
  · exfalso; apply hv; funext k; exact hall k (List.mem_finRange k)
  · exact ⟨k, hk⟩

/-- Exact character orthogonality over `F_5^n` in `Z[zeta_5]`. -/
theorem char_orthog {n : Nat} (ξ : Vec5 n) :
    Zeta5.sum (allVec5 n) (fun x => Zeta5.omega (dot ξ x)) =
    if ξ = 0 then Zeta5.ofInt (Int.ofNat (5 ^ n)) else 0 := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [ite_true]
    rw [Zeta5.sum_congr (fun x _ => by rw [dot_zero_left, Zeta5.omega_zero]),
        Zeta5.sum_const, allVec5_length, Zeta5.mul_one]
  · simp only [hξ, ite_false]
    rcases exists_nonzero_coord ξ hξ with ⟨k, hk⟩
    let S := Zeta5.sum (allVec5 n) (fun x => Zeta5.omega (dot ξ x))
    have hshift : ∀ c : Fin 5, Zeta5.omega (c * ξ k) * S = S := by
      intro c
      dsimp only [S]
      rw [← Zeta5.sum_mul_left]
      have h1 := sumZeta5_add_right (vSmul c (stdBasis k)) (fun x => Zeta5.omega (dot ξ x))
      rw [← h1]
      apply Zeta5.sum_congr; intro x _
      rw [dot_add_right, dot_smul_right, dot_stdBasis_right, Zeta5.omega_add, Zeta5.mul_comm]
    have hsum5 : Zeta5.sum allF5 (fun c => Zeta5.omega (c * ξ k)) = 0 := by
      revert hk
      generalize ξ k = a
      intro ha
      revert a ha
      decide
    have hmul : Zeta5.sum allF5 (fun c => Zeta5.omega (c * ξ k)) * S = Zeta5.ofInt 5 * S := by
      rw [← Zeta5.sum_mul_right, Zeta5.sum_congr (fun c _ => hshift c), Zeta5.sum_const, allF5_length]
      rfl
    rw [hsum5, Zeta5.zero_mul] at hmul
    apply Zeta5.ext
    · have h0 := congrArg Zeta5.c0 hmul; change (0 : Int) = (Zeta5.ofInt 5 * S).c0 at h0; simp [Zeta5.ofInt] at h0; change S.c0 = 0; omega
    · have h1 := congrArg Zeta5.c1 hmul; change (0 : Int) = (Zeta5.ofInt 5 * S).c1 at h1; simp [Zeta5.ofInt] at h1; change S.c1 = 0; omega
    · have h2 := congrArg Zeta5.c2 hmul; change (0 : Int) = (Zeta5.ofInt 5 * S).c2 at h2; simp [Zeta5.ofInt] at h2; change S.c2 = 0; omega
    · have h3 := congrArg Zeta5.c3 hmul; change (0 : Int) = (Zeta5.ofInt 5 * S).c3 at h3; simp [Zeta5.ofInt] at h3; change S.c3 = 0; omega

/-- Exact discrete Fourier transform on `F_5^n` valued in `Z[zeta_5]`. -/
def dft {n : Nat} (f : Vec5 n → Zeta5) (ξ : Vec5 n) : Zeta5 :=
  Zeta5.sum (allVec5 n) (fun x => f x * Zeta5.omega (-(dot ξ x)))

/-- Exact Parseval identity on `F_5^n` in `Z[phi]`:
    `∑_ξ |dft f ξ|^2 = 5^n * ∑_x |f x|^2`. -/
theorem parseval_f5 {n : Nat} (f : Vec5 n → Zeta5) :
    ZPhi.sum (allVec5 n) (fun ξ => Zeta5.normSq (dft f ξ)) =
    ZPhi.ofNat (5 ^ n) * ZPhi.sum (allVec5 n) (fun x => Zeta5.normSq (f x)) := by
  apply Zeta5.ofZPhi_injective
  rw [← Zeta5.sum_ofZPhi, Zeta5.ofZPhi_mul, ← Zeta5.sum_ofZPhi]
  have hL : Zeta5.sum (allVec5 n) (fun ξ => Zeta5.ofZPhi (Zeta5.normSq (dft f ξ))) =
      Zeta5.sum (allVec5 n) (fun x => Zeta5.sum (allVec5 n) (fun y =>
        (f x * Zeta5.conj (f y)) *
        Zeta5.sum (allVec5 n) (fun ξ => Zeta5.omega (dot (y - x) ξ)))) := by
    have step1 : Zeta5.sum (allVec5 n) (fun ξ => Zeta5.ofZPhi (Zeta5.normSq (dft f ξ))) =
        Zeta5.sum (allVec5 n) (fun ξ => Zeta5.sum (allVec5 n) (fun x =>
          Zeta5.sum (allVec5 n) (fun y =>
            (f x * Zeta5.conj (f y)) * Zeta5.omega (dot (y - x) ξ)))) := by
      apply Zeta5.sum_congr; intro ξ _
      rw [← Zeta5.mul_conj_eq_ofZPhi_normSq]
      unfold dft
      rw [Zeta5.sum_conj, ← Zeta5.sum_mul_right]
      apply Zeta5.sum_congr; intro x _
      rw [← Zeta5.sum_mul_left]
      apply Zeta5.sum_congr; intro y _
      rw [Zeta5.conj_mul, ← Zeta5.omega_neg, f5_neg_neg]
      have hph : Zeta5.omega (-(dot ξ x)) * Zeta5.omega (dot ξ y) = Zeta5.omega (dot (y - x) ξ) := by
        rw [← Zeta5.omega_add, dot_sub_left, dot_comm y ξ, dot_comm x ξ, f5_sub_eq_add_neg, f5_add_comm]
      rw [← hph, Zeta5.mul_assoc, Zeta5.mul_left_comm (Zeta5.omega (-(dot ξ x))) (Zeta5.conj (f y)),
          ← Zeta5.mul_assoc]
    rw [step1, Zeta5.sum_comm]
    apply Zeta5.sum_congr; intro x _
    rw [Zeta5.sum_comm]
    apply Zeta5.sum_congr; intro y _
    rw [Zeta5.sum_mul_left]
  rw [hL]
  rw [← Zeta5.sum_mul_left]
  apply Zeta5.sum_congr; intro x _
  have hinner : Zeta5.sum (allVec5 n) (fun y =>
      (f x * Zeta5.conj (f y)) * Zeta5.sum (allVec5 n) (fun ξ => Zeta5.omega (dot (y - x) ξ))) =
      Zeta5.ofZPhi (ZPhi.ofNat (5 ^ n)) * Zeta5.ofZPhi (Zeta5.normSq (f x)) := by
    have hshift := sumZeta5_add_right x (fun z =>
      (f x * Zeta5.conj (f z)) * Zeta5.sum (allVec5 n) (fun ξ => Zeta5.omega (dot (z - x) ξ)))
    rw [← hshift]
    have hsimp : Zeta5.sum (allVec5 n) (fun z =>
        (f x * Zeta5.conj (f (z + x))) *
        Zeta5.sum (allVec5 n) (fun ξ => Zeta5.omega (dot ((z + x) - x) ξ))) =
        Zeta5.sum (allVec5 n) (fun z =>
          if z = 0 then (f x * Zeta5.conj (f (0 + x))) * Zeta5.ofInt (Int.ofNat (5 ^ n)) else 0) := by
      apply Zeta5.sum_congr; intro z _
      rw [vAdd_sub_cancel, char_orthog]
      by_cases hz : z = 0
      · subst hz; simp
      · simp [hz, Zeta5.mul_zero]
    rw [hsimp]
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
    simp [mem_allVec5, vZero_add, Zeta5.mul_conj_eq_ofZPhi_normSq, ZPhi.ofNat_eq_ofInt,
          Zeta5.ofZPhi_ofInt, Zeta5.mul_comm]
  exact hinner

/-- Exact Fourier inversion on `F_5^n` in `Z[zeta_5]`. -/
theorem fourier_inversion_f5 {n : Nat} (f : Vec5 n → Zeta5) (x : Vec5 n) :
    Zeta5.sum (allVec5 n) (fun ξ => dft f ξ * Zeta5.omega (dot ξ x)) =
    Zeta5.ofInt (Int.ofNat (5 ^ n)) * f x := by
  have h1 : Zeta5.sum (allVec5 n) (fun ξ => dft f ξ * Zeta5.omega (dot ξ x)) =
      Zeta5.sum (allVec5 n) (fun y => f y * Zeta5.sum (allVec5 n) (fun ξ => Zeta5.omega (dot (x - y) ξ))) := by
    have h0 : Zeta5.sum (allVec5 n) (fun ξ => dft f ξ * Zeta5.omega (dot ξ x)) =
        Zeta5.sum (allVec5 n) (fun ξ => Zeta5.sum (allVec5 n) (fun y =>
          f y * Zeta5.omega (dot (x - y) ξ))) := by
      apply Zeta5.sum_congr; intro ξ _
      unfold dft
      rw [← Zeta5.sum_mul_right]
      apply Zeta5.sum_congr; intro y _
      rw [Zeta5.mul_assoc, ← Zeta5.omega_add, dot_sub_left, dot_comm x ξ, dot_comm y ξ,
          f5_sub_eq_add_neg, f5_add_comm]
    rw [h0, Zeta5.sum_comm]
    apply Zeta5.sum_congr; intro y _
    rw [Zeta5.sum_mul_left]
  rw [h1]
  have hshift := sumZeta5_add_right x (fun y =>
    f y * Zeta5.sum (allVec5 n) (fun ξ => Zeta5.omega (dot (x - y) ξ)))
  rw [← hshift]
  have hsimp : Zeta5.sum (allVec5 n) (fun z =>
      f (z + x) * Zeta5.sum (allVec5 n) (fun ξ => Zeta5.omega (dot (x - (z + x)) ξ))) =
      Zeta5.sum (allVec5 n) (fun z => if z = 0 then f (0 + x) * Zeta5.ofInt (Int.ofNat (5 ^ n)) else 0) := by
    apply Zeta5.sum_congr; intro z _
    have hsub : x - (z + x) = -z := by
      funext i; simp only [vSub_apply, vAdd_apply, vNeg_apply]
      generalize x i = a; generalize z i = b; revert a b; decide
    rw [hsub, char_orthog]
    by_cases hz : z = 0
    · subst hz; have hz0 : -(0 : Vec5 n) = 0 := by funext i; simp only [vNeg_apply, vZero_apply]; decide
      simp [hz0]
    · have hnz : -z ≠ 0 := fun h => hz (by rw [← vNeg_neg z, h]; funext i; simp only [vNeg_apply, vZero_apply]; decide)
      simp [hz, hnz, Zeta5.mul_zero]
  rw [hsimp]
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

/-- `n × n` matrices over `F_5`. -/
abbrev Mat5 (n : Nat) := Fin n → Fin n → Fin 5

def mulVec {n : Nat} (M : Mat5 n) (v : Vec5 n) : Vec5 n :=
  fun i => dot (M i) v

def transpose {n : Nat} (M : Mat5 n) : Mat5 n := fun i j => M j i

def IsSym {n : Nat} (M : Mat5 n) : Prop := ∀ i j : Fin n, M i j = M j i
def IsSkew {n : Nat} (M : Mat5 n) : Prop := ∀ i j : Fin n, M i j = -(M j i)

def quadForm {n : Nat} (S : Mat5 n) (x : Vec5 n) : Fin 5 := dot x (mulVec S x)

theorem mulVec_add {n : Nat} (M : Mat5 n) (u v : Vec5 n) :
    mulVec M (u + v) = mulVec M u + mulVec M v := by
  funext i; exact dot_add_right (M i) u v

theorem mulVec_smul {n : Nat} (M : Mat5 n) (c : Fin 5) (u : Vec5 n) :
    mulVec M (vSmul c u) = vSmul c (mulVec M u) := by
  funext i; exact dot_smul_right c (M i) u

theorem mulVec_zero {n : Nat} (M : Mat5 n) : mulVec M 0 = 0 := by
  funext i; exact dot_zero_right (M i)

theorem mulVec_neg {n : Nat} (M : Mat5 n) (u : Vec5 n) : mulVec M (-u) = -(mulVec M u) := by
  funext i; exact dot_neg_right (M i) u

theorem dot_mulVec_transpose {n : Nat} (M : Mat5 n) (u v : Vec5 n) :
    dot u (mulVec M v) = dot (mulVec (transpose M) u) v := by
  simp only [dot, mulVec, transpose]
  have hcomm : ∀ (l1 l2 : List (Fin n)) (g : Fin n → Fin n → Fin 5),
      l1.foldl (fun acc i => acc + l2.foldl (fun a j => a + g i j) 0) 0 =
      l2.foldl (fun acc j => acc + l1.foldl (fun a i => a + g i j) 0) 0 := by
    intro l1 l2 g
    induction l1 with
    | nil =>
      simp only [List.foldl_nil]
      induction l2 with
      | nil => rfl
      | cons b tb ihb =>
        simp only [List.foldl_cons, f5_zero_add]
        rw [foldl_f5_shift tb _ 0, f5_zero_add, ← ihb]
    | cons a ta iha =>
      simp only [List.foldl_cons, f5_zero_add]
      rw [foldl_f5_shift ta _ _, iha, ← foldl_f5_add]
      apply foldl_f5_congr; intro j _
      rw [foldl_f5_shift ta (fun i => g i j) (g a j)]
  have h1 : (List.finRange n).foldl (fun acc i => acc + u i * (List.finRange n).foldl (fun a j => a + M i j * v j) 0) 0 =
      (List.finRange n).foldl (fun acc i => acc + (List.finRange n).foldl (fun a j => a + u i * (M i j * v j)) 0) 0 :=
    foldl_f5_congr (fun i _ => (foldl_f5_mul_left _ (u i) _).symm)
  have h2 : (List.finRange n).foldl (fun acc j => acc + (List.finRange n).foldl (fun a i => a + M i j * u i) 0 * v j) 0 =
      (List.finRange n).foldl (fun acc j => acc + (List.finRange n).foldl (fun a i => a + u i * (M i j * v j)) 0) 0 := by
    apply foldl_f5_congr; intro j _
    rw [f5_mul_comm, ← foldl_f5_mul_left]
    apply foldl_f5_congr; intro i _
    generalize u i = a; generalize M i j = b; generalize v j = c; revert a b c; decide
  rw [h1, h2]
  exact hcomm (List.finRange n) (List.finRange n) (fun i j => u i * (M i j * v j))

theorem dot_mulVec_sym {n : Nat} {S : Mat5 n} (hS : IsSym S) (u v : Vec5 n) :
    dot u (mulVec S v) = dot v (mulVec S u) := by
  rw [dot_mulVec_transpose, dot_comm]
  have ht : transpose S = S := by funext i j; exact (hS i j).symm
  rw [ht]

theorem quadForm_add {n : Nat} {S : Mat5 n} (hS : IsSym S) (u v : Vec5 n) :
    quadForm S (u + v) = quadForm S u + 2 * dot u (mulVec S v) + quadForm S v := by
  unfold quadForm
  rw [mulVec_add, dot_add_left, dot_add_right, dot_add_right, dot_mulVec_sym hS v u]
  generalize dot u (mulVec S u) = a
  generalize dot u (mulVec S v) = b
  generalize dot v (mulVec S v) = c
  revert a b c; decide

/-- Structure bundling an injective `F_5`-linear map `Vec5 m → Vec5 n`. -/
structure LinEmb (m n : Nat) where
  fn : Vec5 m → Vec5 n
  map_zero : fn 0 = 0
  map_add : ∀ u v, fn (u + v) = fn u + fn v
  map_smul : ∀ c u, fn (vSmul c u) = vSmul c (fn u)
  inj : ∀ u v, fn u = fn v → u = v

namespace LinEmb

def id (n : Nat) : LinEmb n n where
  fn := fun x => x
  map_zero := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl
  inj _ _ h := h

def comp {k m n : Nat} (g : LinEmb m n) (f : LinEmb k m) : LinEmb k n where
  fn := fun x => g.fn (f.fn x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add u v := by rw [f.map_add, g.map_add]
  map_smul c u := by rw [f.map_smul, g.map_smul]
  inj u v h := f.inj u v (g.inj _ _ h)

def empty (n : Nat) : LinEmb 0 n where
  fn := fun _ => 0
  map_zero := rfl
  map_add _ _ := (vAdd_zero 0).symm
  map_smul c _ := (vSmul_zero c).symm
  inj u v _ := by funext i; exact Fin.elim0 i

/-- Pull back a symmetric matrix along a linear embedding `Φ : Vec5 m → Vec5 n`. -/
def pullbackMat {m n : Nat} (Φ : LinEmb m n) (S : Mat5 n) : Mat5 m :=
  fun i j => dot (Φ.fn (stdBasis i)) (mulVec S (Φ.fn (stdBasis j)))

theorem vec_eq_sum_stdBasis {m : Nat} (u : Vec5 m) :
    u = (List.finRange m).foldl (fun acc i => acc + vSmul (u i) (stdBasis i)) 0 := by
  funext k
  have hshift : ∀ (l' : List (Fin m)) (init : Vec5 m),
      (l'.foldl (fun acc i => acc + vSmul (u i) (stdBasis i)) init) k =
      init k + (l'.foldl (fun acc i => acc + vSmul (u i) (stdBasis i)) 0) k := by
    intro l'
    induction l' with
    | nil => intro init; simp
    | cons b tb iht =>
      intro init
      simp only [List.foldl_cons]
      rw [iht (init + vSmul (u b) (stdBasis b)), iht (0 + vSmul (u b) (stdBasis b)),
          vAdd_apply, vZero_add, f5_add_assoc]
  have h : ∀ (l : List (Fin m)), l.Nodup →
      (l.foldl (fun acc i => acc + vSmul (u i) (stdBasis i)) (0 : Vec5 m)) k =
      if k ∈ l then u k else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hl
      simp only [List.foldl_cons, vZero_add]
      rw [hshift t, ih hl.2]
      by_cases hak : a = k
      · subst hak; simp [stdBasis, hl.1, f5_mul_one]
      · have hne : (k = a) = False := eq_false (fun h => hak h.symm)
        simp [stdBasis, hne, f5_mul_zero]
  rw [h (List.finRange m) (List.nodup_finRange m)]
  simp [List.mem_finRange]

theorem apply_foldl_add {m n : Nat} (Φ : LinEmb m n) {α : Type} (l : List α) (g : α → Vec5 m) :
    Φ.fn (l.foldl (fun acc x => acc + g x) 0) = l.foldl (fun acc x => acc + Φ.fn (g x)) 0 := by
  have hgen : ∀ init : Vec5 m,
      Φ.fn (l.foldl (fun acc x => acc + g x) init) =
      l.foldl (fun acc x => acc + Φ.fn (g x)) (Φ.fn init) := by
    induction l with
    | nil => intro init; rfl
    | cons a t ih =>
      intro init; simp only [List.foldl_cons]; rw [ih, Φ.map_add]
  rw [hgen 0, Φ.map_zero]

theorem pullbackMat_sym {m n : Nat} (Φ : LinEmb m n) {S : Mat5 n} (hS : IsSym S) :
    IsSym (pullbackMat Φ S) := by
  intro i j; unfold pullbackMat; exact dot_mulVec_sym hS _ _

theorem pullbackMat_quadForm {m n : Nat} (Φ : LinEmb m n) (S : Mat5 n) (u v : Vec5 m) :
    dot u (mulVec (pullbackMat Φ S) v) = dot (Φ.fn u) (mulVec S (Φ.fn v)) := by
  have hcongr : ∀ {α : Type} (l : List α) (f1 f2 : α → Vec5 n) (init : Vec5 n),
      (∀ x ∈ l, f1 x = f2 x) → l.foldl (fun acc x => acc + f1 x) init = l.foldl (fun acc x => acc + f2 x) init := by
    intro α l f1 f2 init h
    induction l generalizing init with
    | nil => rfl
    | cons a t ih =>
      simp only [List.foldl_cons]
      rw [h a (List.mem_cons_self ..)]
      exact ih _ (fun x hx => h x (List.mem_cons_of_mem a hx))
  have hΦsum : ∀ w : Vec5 m, Φ.fn w = (List.finRange m).foldl (fun acc i => acc + vSmul (w i) (Φ.fn (stdBasis i))) 0 := by
    intro w
    calc Φ.fn w
      _ = Φ.fn ((List.finRange m).foldl (fun acc i => acc + vSmul (w i) (stdBasis i)) 0) :=
          congrArg Φ.fn (vec_eq_sum_stdBasis w)
      _ = (List.finRange m).foldl (fun acc i => acc + Φ.fn (vSmul (w i) (stdBasis i))) 0 :=
          apply_foldl_add Φ _ _
      _ = (List.finRange m).foldl (fun acc i => acc + vSmul (w i) (Φ.fn (stdBasis i))) 0 :=
          hcongr (List.finRange m) _ _ 0 (fun i _ => Φ.map_smul (w i) (stdBasis i))
  have hu := hΦsum u
  have hv := hΦsum v
  have hdot_foldl_left : ∀ {α : Type} (l : List α) (g : α → Vec5 n) (w : Vec5 n),
      dot (l.foldl (fun acc x => acc + g x) 0) w = l.foldl (fun acc x => acc + dot (g x) w) 0 := by
    intro α l g w
    have hgen : ∀ init, dot (l.foldl (fun acc x => acc + g x) init) w =
        l.foldl (fun acc x => acc + dot (g x) w) (dot init w) := by
      induction l with
      | nil => intro init; rfl
      | cons a t ih => intro init; simp only [List.foldl_cons]; rw [ih, dot_add_left]
    rw [hgen 0, dot_zero_left]
  have hdot_foldl_right : ∀ {α : Type} (l : List α) (w : Vec5 n) (g : α → Vec5 n),
      dot w (mulVec S (l.foldl (fun acc x => acc + g x) 0)) =
      l.foldl (fun acc x => acc + dot w (mulVec S (g x))) 0 := by
    intro α l w g
    have hgen : ∀ init, dot w (mulVec S (l.foldl (fun acc x => acc + g x) init)) =
        l.foldl (fun acc x => acc + dot w (mulVec S (g x))) (dot w (mulVec S init)) := by
      induction l with
      | nil => intro init; rfl
      | cons a t ih => intro init; simp only [List.foldl_cons]; rw [ih, mulVec_add, dot_add_right]
    rw [hgen 0, mulVec_zero, dot_zero_right]
  rw [hu, hv, hdot_foldl_left]
  change (List.finRange m).foldl (fun acc i => acc + u i * mulVec (pullbackMat Φ S) v i) 0 = _
  apply foldl_f5_congr; intro i _
  rw [dot_smul_left, hdot_foldl_right]
  congr 1
  change (List.finRange m).foldl (fun acc j => acc + dot (Φ.fn (stdBasis i)) (mulVec S (Φ.fn (stdBasis j))) * v j) 0 = _
  apply foldl_f5_congr; intro j _
  rw [mulVec_smul, dot_smul_right, f5_mul_comm]

end LinEmb

/-- Coordinate insertion: insert scalar `a` at index `k : Fin (m + 1)` into a `Vec5 m`. -/
def insertCoord {m : Nat} (k : Fin (m + 1)) (a : Fin 5) (u : Vec5 m) : Vec5 (m + 1) :=
  fun i =>
    if h1 : i.val < k.val then u ⟨i.val, by omega⟩
    else if h2 : i.val = k.val then a
    else u ⟨i.val - 1, by omega⟩

/-- Coordinate deletion: drop index `k : Fin (m + 1)` from a `Vec5 (m + 1)`. -/
def dropCoord {m : Nat} (k : Fin (m + 1)) (v : Vec5 (m + 1)) : Vec5 m :=
  fun j => if h : j.val < k.val then v ⟨j.val, by omega⟩ else v ⟨j.val + 1, by omega⟩

theorem insertCoord_at {m : Nat} (k : Fin (m + 1)) (a : Fin 5) (u : Vec5 m) :
    insertCoord k a u k = a := by
  simp [insertCoord]

theorem dropCoord_insertCoord {m : Nat} (k : Fin (m + 1)) (a : Fin 5) (u : Vec5 m) :
    dropCoord k (insertCoord k a u) = u := by
  funext ⟨j, hj⟩
  by_cases h : j < k.val
  · simp [dropCoord, insertCoord, h]
  · have h1 : ¬(j + 1 < k.val) := by omega
    have h2 : ¬(j + 1 = k.val) := by omega
    simp [dropCoord, insertCoord, h, h1, h2]

theorem insertCoord_dropCoord {m : Nat} (k : Fin (m + 1)) (v : Vec5 (m + 1)) :
    insertCoord k (v k) (dropCoord k v) = v := by
  funext ⟨i, hi⟩
  by_cases h1 : i < k.val
  · simp [insertCoord, dropCoord, h1]
  · by_cases h2 : i = k.val
    · have hk : (⟨i, hi⟩ : Fin (m + 1)) = k := Fin.ext h2
      subst hk; simp [insertCoord]
    · have h3 : ¬(i - 1 < k.val) := by omega
      have h4 : i - 1 + 1 = i := by omega
      simp [insertCoord, dropCoord, h1, h2, h3, h4]

theorem insertCoord_add {m : Nat} (k : Fin (m + 1)) (a b : Fin 5) (u v : Vec5 m) :
    insertCoord k (a + b) (u + v) = insertCoord k a u + insertCoord k b v := by
  funext ⟨i, hi⟩
  by_cases h1 : i < k.val
  · simp [insertCoord, h1]
  · by_cases h2 : i = k.val
    · simp [insertCoord, h2]
    · simp [insertCoord, h1, h2]

theorem insertCoord_smul {m : Nat} (k : Fin (m + 1)) (c a : Fin 5) (u : Vec5 m) :
    insertCoord k (c * a) (vSmul c u) = vSmul c (insertCoord k a u) := by
  funext ⟨i, hi⟩
  by_cases h1 : i < k.val
  · simp [insertCoord, h1]
  · by_cases h2 : i = k.val
    · simp [insertCoord, h2]
    · simp [insertCoord, h1, h2]

theorem insertCoord_zero {m : Nat} (k : Fin (m + 1)) :
    insertCoord k 0 (0 : Vec5 m) = 0 := by
  funext ⟨i, hi⟩
  by_cases h1 : i < k.val
  · simp [insertCoord, h1]
  · by_cases h2 : i = k.val
    · simp [insertCoord, h2]
    · simp [insertCoord, h1, h2]

theorem dot_insertCoord {m : Nat} (k : Fin (m + 1)) (w : Vec5 (m + 1)) (a : Fin 5) (u : Vec5 m) :
    dot w (insertCoord k a u) = w k * a + dot (dropCoord k w) u := by
  have hv : insertCoord k a u = vSmul a (stdBasis k) + insertCoord k 0 u := by
    funext ⟨i, hi⟩
    by_cases h1 : i < k.val
    · have hne : (⟨i, hi⟩ : Fin (m + 1)) ≠ k := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [insertCoord, stdBasis, h1, hne, f5_mul_zero]
    · by_cases h2 : i = k.val
      · have hk : (⟨i, hi⟩ : Fin (m + 1)) = k := Fin.ext h2
        rw [hk]; simp [insertCoord, stdBasis, f5_mul_one]
      · have hne : (⟨i, hi⟩ : Fin (m + 1)) ≠ k := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [insertCoord, stdBasis, h1, h2, hne, f5_mul_zero]
  rw [hv, dot_add_right, dot_smul_right, dot_stdBasis_right, f5_mul_comm a (w k)]
  congr 1
  unfold dot
  have hstep : ∀ (t : Nat) (ht : t ≤ m + 1),
      ((List.finRange (m + 1)).take t).foldl (fun acc i => acc + w i * insertCoord k 0 u i) 0 =
      ((List.finRange m).take (if t ≤ k.val then t else t - 1)).foldl
        (fun acc j => acc + dropCoord k w j * u j) 0 := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have htk : (List.finRange (m + 1)).take (t + 1) =
          (List.finRange (m + 1)).take t ++ [⟨t, by omega⟩] := by
        rw [List.take_succ_eq_append_getElem (by rw [List.length_finRange]; omega)]
        simp
      rw [htk, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      by_cases hlt : t < k.val
      · have h1 : t ≤ k.val := by omega
        have h2 : t + 1 ≤ k.val := by omega
        simp only [h1, h2, ite_true]
        have htk2 : (List.finRange m).take (t + 1) =
            (List.finRange m).take t ++ [⟨t, by omega⟩] := by
          rw [List.take_succ_eq_append_getElem (by rw [List.length_finRange]; omega)]
          simp
        rw [htk2, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp [insertCoord, dropCoord, hlt]
      · by_cases heq : t = k.val
        · have h1 : t ≤ k.val := by omega
          have h2 : ¬(t + 1 ≤ k.val) := by omega
          simp only [h1, h2, ite_true, ite_false, Nat.add_sub_cancel]
          simp [insertCoord, heq, f5_mul_zero]
        · have h1 : ¬(t ≤ k.val) := by omega
          have h2 : ¬(t + 1 ≤ k.val) := by omega
          simp only [h1, h2, ite_false, Nat.add_sub_cancel]
          have htk2 : (List.finRange m).take t =
              (List.finRange m).take (t - 1) ++ [⟨t - 1, by omega⟩] := by
            have hts : t = (t - 1) + 1 := by omega
            calc (List.finRange m).take t
              _ = (List.finRange m).take ((t - 1) + 1) := by rw [← hts]
              _ = (List.finRange m).take (t - 1) ++ [⟨t - 1, by omega⟩] := by
                  rw [List.take_succ_eq_append_getElem (by rw [List.length_finRange]; omega)]; simp
          rw [htk2, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hlt2 : ¬(t - 1 < k.val) := by omega
          have hadd1 : t - 1 + 1 = t := by omega
          simp [insertCoord, dropCoord, hlt, heq, hlt2, hadd1]
  have hfull := hstep (m + 1) (Nat.le_refl _)
  have h1 : (List.finRange (m + 1)).take (m + 1) = List.finRange (m + 1) := by
    rw [List.take_of_length_le]; rw [List.length_finRange]; exact Nat.le_refl _
  have h2 : ¬(m + 1 ≤ k.val) := by omega
  have h3 : (List.finRange m).take m = List.finRange m := by
    rw [List.take_of_length_le]; rw [List.length_finRange]; exact Nat.le_refl _
  simpa [h1, h2, h3] using hfull

/-- Given any linear functional `w : Vec5 (m + 1)` (even `w = 0`), produces a hyperplane
    embedding `Ψ : LinEmb m (m + 1)` and a complementary vector `r : Vec5 (m + 1)` such that:
    1. `∀ u, dot w (Ψ.fn u) = 0`,
    2. `(c, u) ↦ c • r + Ψ.fn u` is a bijection `Fin 5 × Vec5 m → Vec5 (m + 1)`. -/
theorem hyperplane_decomposition {m : Nat} (w : Vec5 (m + 1)) :
    ∃ (Ψ : LinEmb m (m + 1)) (r : Vec5 (m + 1)),
      (∀ u, dot w (Ψ.fn u) = 0) ∧
      (w ≠ 0 → dot w r ≠ 0) ∧
      (∀ x : Vec5 (m + 1), ∃ (c : Fin 5) (u : Vec5 m), x = vSmul c r + Ψ.fn u) ∧
      (∀ c1 c2 u1 u2, vSmul c1 r + Ψ.fn u1 = vSmul c2 r + Ψ.fn u2 → c1 = c2 ∧ u1 = u2) := by
  by_cases hw : w = 0
  · subst hw
    let k0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
    let Ψ : LinEmb m (m + 1) := {
      fn := fun u => insertCoord k0 0 u
      map_zero := insertCoord_zero k0
      map_add := fun u v => by simpa [f5_add_zero] using insertCoord_add k0 0 0 u v
      map_smul := fun c u => by simpa [f5_mul_zero] using insertCoord_smul k0 c 0 u
      inj := fun u v h => by have := congrArg (dropCoord k0) h; simpa [dropCoord_insertCoord] using this
    }
    refine ⟨Ψ, stdBasis k0, fun u => dot_zero_left _, fun h => absurd rfl h, ?_, ?_⟩
    · intro x
      refine ⟨x k0, dropCoord k0 x, ?_⟩
      funext ⟨i, hi⟩
      cases i with
      | zero => simp [Ψ, stdBasis, k0, insertCoord, f5_mul_one]
      | succ j => simp [Ψ, stdBasis, k0, insertCoord, dropCoord, f5_mul_zero]
    · intro c1 c2 u1 u2 h
      have hc : c1 = c2 := by
        have h0 := congrFun h k0
        simpa [Ψ, stdBasis, k0, insertCoord, f5_mul_one, f5_add_zero] using h0
      subst hc
      have hu : Ψ.fn u1 = Ψ.fn u2 := by
        have := congrArg (fun z => z - vSmul c1 (stdBasis k0)) h
        simpa [vAdd_comm (vSmul c1 (stdBasis k0)), vAdd_sub_cancel] using this
      exact ⟨rfl, Ψ.inj u1 u2 hu⟩
  · rcases exists_nonzero_coord w hw with ⟨k, hk⟩
    let α := -(inv5 (w k))
    let Ψ : LinEmb m (m + 1) := {
      fn := fun u => insertCoord k (α * dot (dropCoord k w) u) u
      map_zero := by rw [dot_zero_right, f5_mul_zero]; exact insertCoord_zero k
      map_add := fun u v => by
        rw [dot_add_right, f5_left_distrib, insertCoord_add]
      map_smul := fun c u => by
        rw [dot_smul_right, ← f5_mul_assoc, f5_mul_comm α c, f5_mul_assoc, insertCoord_smul]
      inj := fun u v h => by
        have := congrArg (dropCoord k) h; simpa [dropCoord_insertCoord] using this
    }
    have hker : ∀ u, dot w (Ψ.fn u) = 0 := by
      intro u
      change dot w (insertCoord k (α * dot (dropCoord k w) u) u) = 0
      rw [dot_insertCoord, ← f5_mul_assoc]
      have hα : w k * α = -1 := by
        dsimp only [α]; rw [f5_mul_neg, mul_inv5 (w k) hk]
      rw [hα, f5_neg_mul, f5_one_mul, f5_add_comm, f5_add_neg]
    refine ⟨Ψ, stdBasis k, hker, fun _ => by rw [dot_stdBasis_right]; exact hk, ?_, ?_⟩
    · intro x
      let u := dropCoord k x
      let c := x k - α * dot (dropCoord k w) u
      refine ⟨c, u, ?_⟩
      funext ⟨i, hi⟩
      by_cases h1 : i < k.val
      · have hne : (⟨i, hi⟩ : Fin (m + 1)) ≠ k := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [Ψ, stdBasis, u, insertCoord, dropCoord, h1, hne, f5_mul_zero]
      · by_cases h2 : i = k.val
        · have heq : (⟨i, hi⟩ : Fin (m + 1)) = k := Fin.ext h2
          rw [heq]
          simp only [vAdd_apply, vSmul_apply, stdBasis, ite_true, f5_mul_one, Ψ, insertCoord_at, c]
          rw [f5_sub_eq_add_neg, f5_add_assoc, f5_add_comm (-(α * dot (dropCoord k w) u)), f5_add_neg, f5_add_zero]
        · have hne : (⟨i, hi⟩ : Fin (m + 1)) ≠ k := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hlt2 : ¬(i - 1 < k.val) := by omega
          have hadd1 : i - 1 + 1 = i := by omega
          simp [Ψ, stdBasis, u, insertCoord, dropCoord, h1, h2, hne, hlt2, hadd1, f5_mul_zero]
    · intro c1 c2 u1 u2 h
      have hd : dot w (vSmul c1 (stdBasis k) + Ψ.fn u1) = dot w (vSmul c2 (stdBasis k) + Ψ.fn u2) :=
        congrArg (dot w) h
      rw [dot_add_right, dot_add_right, hker u1, hker u2, f5_add_zero, f5_add_zero,
          dot_smul_right, dot_smul_right, dot_stdBasis_right] at hd
      have hc : c1 = c2 := by
        have := congrArg (fun t => t * inv5 (w k)) hd
        simpa [f5_mul_assoc, mul_inv5 (w k) hk, f5_mul_one] using this
      subst hc
      have hu : Ψ.fn u1 = Ψ.fn u2 := by
        have := congrArg (fun z => z - vSmul c1 (stdBasis k)) h
        simpa [vAdd_comm (vSmul c1 (stdBasis k)), vAdd_sub_cancel] using this
      exact ⟨rfl, Ψ.inj u1 u2 hu⟩

/-- Given a nonzero vector `v : Vec5 (m + 1)`, find a complementary `m`-dim embedding `Ψ`
    so `(c, u) ↦ c • v + Ψ.fn u` is a bijection `Fin 5 × Vec5 m → Vec5 (m + 1)`. -/
theorem complement_of_nonzero {m : Nat} (v : Vec5 (m + 1)) (hv : v ≠ 0) :
    ∃ Ψ : LinEmb m (m + 1),
      (∀ x : Vec5 (m + 1), ∃ (c : Fin 5) (u : Vec5 m), x = vSmul c v + Ψ.fn u) ∧
      (∀ c1 c2 u1 u2, vSmul c1 v + Ψ.fn u1 = vSmul c2 v + Ψ.fn u2 → c1 = c2 ∧ u1 = u2) := by
  rcases exists_nonzero_coord v hv with ⟨k, hk⟩
  let Ψ : LinEmb m (m + 1) := {
    fn := fun u => insertCoord k 0 u
    map_zero := insertCoord_zero k
    map_add := fun u1 u2 => by simpa [f5_add_zero] using insertCoord_add k 0 0 u1 u2
    map_smul := fun c u => by simpa [f5_mul_zero] using insertCoord_smul k c 0 u
    inj := fun u1 u2 h => by have := congrArg (dropCoord k) h; simpa [dropCoord_insertCoord] using this
  }
  refine ⟨Ψ, ?_, ?_⟩
  · intro x
    let c := x k * inv5 (v k)
    let rem := x - vSmul c v
    have hremk : rem k = 0 := by
      simp only [rem, vSub_apply, vSmul_apply, c]
      rw [f5_mul_assoc, inv5_mul (v k) hk, f5_mul_one, f5_sub_eq_add_neg, f5_add_neg]
    refine ⟨c, dropCoord k rem, ?_⟩
    have h1 : Ψ.fn (dropCoord k rem) = rem := by
      change insertCoord k 0 (dropCoord k rem) = rem
      rw [← hremk, insertCoord_dropCoord]
    rw [h1, vAdd_comm, vSub_add_cancel]
  · intro c1 c2 u1 u2 h
    have h0 := congrFun h k
    simp only [vAdd_apply, vSmul_apply, Ψ, insertCoord_at, f5_add_zero] at h0
    have hc : c1 = c2 := by
      have := congrArg (fun t => t * inv5 (v k)) h0
      simpa [f5_mul_assoc, mul_inv5 (v k) hk, f5_mul_one] using this
    subst hc
    have hu : Ψ.fn u1 = Ψ.fn u2 := by
      have := congrArg (fun z => z - vSmul c1 v) h
      simpa [vAdd_comm (vSmul c1 v), vAdd_sub_cancel] using this
    exact ⟨rfl, Ψ.inj u1 u2 hu⟩

/-- Every injective linear embedding `Φ : LinEmb m n` admits a complementary embedding
    `Θ : LinEmb (n - m) n` partitioning `Vec5 n` into `5^(n - m)` cosets of `im Φ`. -/
theorem coset_decomposition : ∀ (m n : Nat) (_hmn : m ≤ n) (Φ : LinEmb m n),
    ∃ Θ : LinEmb (n - m) n,
      (∀ x : Vec5 n, ∃ (r : Vec5 (n - m)) (u : Vec5 m), x = Θ.fn r + Φ.fn u) ∧
      (∀ r1 r2 u1 u2, Θ.fn r1 + Φ.fn u1 = Θ.fn r2 + Φ.fn u2 → r1 = r2 ∧ u1 = u2)
  | 0, n, _, Φ => by
    refine ⟨LinEmb.id n, ?_, ?_⟩
    · intro x; refine ⟨x, 0, ?_⟩; rw [Φ.map_zero, vAdd_zero]; rfl
    · intro r1 r2 u1 u2 h
      have hu : u1 = u2 := by funext i; exact Fin.elim0 i
      subst hu
      have : r1 = r2 := by
        have := congrArg (fun z => z - Φ.fn u1) h
        simpa [LinEmb.id, vAdd_sub_cancel] using this
      exact ⟨this, rfl⟩
  | m + 1, 0, hmn, _ => by omega
  | m + 1, n + 1, hmn, Φ => by
    let e0 : Vec5 (m + 1) := stdBasis ⟨0, Nat.zero_lt_succ m⟩
    have hv0 : Φ.fn e0 ≠ 0 := by
      intro hz
      have := Φ.inj e0 0 (hz.trans Φ.map_zero.symm)
      have h0 := congrFun this ⟨0, Nat.zero_lt_succ m⟩
      simp [e0, stdBasis] at h0
    rcases complement_of_nonzero (Φ.fn e0) hv0 with ⟨Ψ, hΨcov, hΨuniq⟩
    -- Project `u ↦ Φ.fn (vCons 0 u)` into `im Ψ` to get `Φ' : LinEmb m n`!
    have hproj : ∀ u : Vec5 m, ∃ (c : Fin 5) (w : Vec5 n), Φ.fn (vCons 0 u) = vSmul c (Φ.fn e0) + Ψ.fn w :=
      fun u => hΨcov (Φ.fn (vCons 0 u))
    let coeff : Vec5 m → Fin 5 := fun u => Classical.choose (hproj u)
    let Φ'fn : Vec5 m → Vec5 n := fun u => Classical.choose (Classical.choose_spec (hproj u))
    have hΦ'spec : ∀ u : Vec5 m, Φ.fn (vCons 0 u) = vSmul (coeff u) (Φ.fn e0) + Ψ.fn (Φ'fn u) :=
      fun u => Classical.choose_spec (Classical.choose_spec (hproj u))
    let Φ' : LinEmb m n := {
      fn := Φ'fn
      map_zero := by
        have h0 := hΦ'spec 0
        have hvz : vCons (0 : Fin 5) (0 : Vec5 m) = 0 := by
          funext ⟨i, hi⟩; cases i <;> simp [vCons]
        rw [hvz, Φ.map_zero] at h0
        have heq : vSmul (coeff 0) (Φ.fn e0) + Ψ.fn (Φ'fn 0) = vSmul 0 (Φ.fn e0) + Ψ.fn 0 := by
          rw [← h0, vZero_smul, Ψ.map_zero, vAdd_zero]
        exact (hΨuniq _ _ _ _ heq).2
      map_add := fun u1 u2 => by
        have h1 := hΦ'spec u1
        have h2 := hΦ'spec u2
        have h12 := hΦ'spec (u1 + u2)
        have hv : vCons (0 : Fin 5) (u1 + u2) = vCons 0 u1 + vCons 0 u2 := by
          funext ⟨i, hi⟩; cases i <;> simp [vCons]
        rw [hv, Φ.map_add, h1, h2] at h12
        have hre : vSmul (coeff u1) (Φ.fn e0) + Ψ.fn (Φ'fn u1) +
            (vSmul (coeff u2) (Φ.fn e0) + Ψ.fn (Φ'fn u2)) =
            vSmul (coeff u1 + coeff u2) (Φ.fn e0) + Ψ.fn (Φ'fn u1 + Φ'fn u2) := by
          rw [vAdd_smul, Ψ.map_add, vAdd_assoc, ← vAdd_assoc (Ψ.fn (Φ'fn u1)),
              vAdd_comm (Ψ.fn (Φ'fn u1)), vAdd_assoc, ← vAdd_assoc]
        rw [hre] at h12
        exact (hΨuniq _ _ _ _ h12.symm).2
      map_smul := fun c u => by
        have h1 := hΦ'spec u
        have hcu := hΦ'spec (vSmul c u)
        have hv : vCons (0 : Fin 5) (vSmul c u) = vSmul c (vCons 0 u) := by
          funext ⟨i, hi⟩; cases i <;> simp [vCons, f5_mul_zero]
        rw [hv, Φ.map_smul, h1, vSmul_add, vSmul_smul, ← Ψ.map_smul] at hcu
        exact (hΨuniq _ _ _ _ hcu.symm).2
      inj := fun u1 u2 heq => by
        have h1 := hΦ'spec u1
        have h2 := hΦ'spec u2
        rw [heq] at h1
        have hdiff : Φ.fn (vCons 0 u1 - vCons 0 u2) = Φ.fn (vSmul (coeff u1 - coeff u2) e0) := by
          rw [vSub_eq_add_neg, Φ.map_add]
          have hneg : Φ.fn (-vCons (0 : Fin 5) u2) = -(Φ.fn (vCons 0 u2)) := by
            have := Φ.map_smul (-1) (vCons 0 u2)
            have e1 : vSmul (-1) (vCons (0 : Fin 5) u2) = -(vCons 0 u2) := by
              funext i; simp; generalize (vCons 0 u2) i = x; revert x; decide
            have e2 : vSmul (-1) (Φ.fn (vCons 0 u2)) = -(Φ.fn (vCons 0 u2)) := by
              funext i; simp; generalize (Φ.fn (vCons 0 u2)) i = x; revert x; decide
            rw [e1, e2] at this; exact this
          rw [hneg, h1, h2, Φ.map_smul, f5_sub_eq_add_neg, vAdd_smul, vNeg_smul]
          funext i; simp only [vAdd_apply, vNeg_apply, vSmul_apply]
          generalize (Φ.fn e0) i = a; generalize coeff u1 = c1; generalize coeff u2 = c2
          generalize (Ψ.fn (Φ'fn u2)) i = b
          revert a b c1 c2; decide
        have hinj := Φ.inj _ _ hdiff
        have h0 := congrFun hinj ⟨0, Nat.zero_lt_succ m⟩
        simp only [vSub_apply, vCons, vSmul_apply, e0, stdBasis, ite_true, dite_true, f5_mul_one] at h0
        have hceq : coeff u1 = coeff u2 := by
          generalize coeff u1 = a at h0 ⊢; generalize coeff u2 = b at h0 ⊢
          revert a b h0; decide
        have h00 : Φ.fn (vCons 0 u1) = Φ.fn (vCons 0 u2) := by rw [h1, h2, hceq]
        exact (vCons_inj (Φ.inj _ _ h00)).2
    }
    rcases coset_decomposition m n (by omega) Φ' with ⟨Θ', hΘ'cov, hΘ'uniq⟩
    rw [Nat.succ_sub_succ]
    refine ⟨Ψ.comp Θ', ?_, ?_⟩
    · intro x
      rcases hΨcov x with ⟨c, y, hxy⟩
      rcases hΘ'cov y with ⟨r, u', hyru⟩
      let a := c - coeff u'
      refine ⟨r, vCons a u', ?_⟩
      have hvc : vCons a u' = vSmul a e0 + vCons 0 u' := by
        funext ⟨i, hi⟩
        cases i with
        | zero => simp [vCons, e0, stdBasis, f5_mul_one]
        | succ j => simp [vCons, e0, stdBasis, f5_mul_zero]
      rw [hvc, Φ.map_add, Φ.map_smul, hΦ'spec u', hxy, hyru, Ψ.map_add]
      change vSmul c (Φ.fn e0) + (Ψ.fn (Θ'.fn r) + Ψ.fn (Φ'fn u')) =
             Ψ.fn (Θ'.fn r) + (vSmul a (Φ.fn e0) + (vSmul (coeff u') (Φ.fn e0) + Ψ.fn (Φ'fn u')))
      rw [← vAdd_assoc (vSmul a (Φ.fn e0)), ← vAdd_smul]
      have hac : a + coeff u' = c := by
        dsimp only [a]; rw [f5_sub_eq_add_neg, f5_add_assoc, f5_add_comm (-coeff u'), f5_add_neg, f5_add_zero]
      rw [hac]
      funext i; simp only [vAdd_apply]
      generalize (Ψ.fn (Θ'.fn r)) i = x1; generalize (vSmul c (Φ.fn e0)) i = x2; generalize (Ψ.fn (Φ'fn u')) i = x3
      revert x1 x2 x3; decide
    · intro r1 r2 u1 u2 heq
      have hdecomp : ∀ u : Vec5 (m + 1),
          Φ.fn u = vSmul (vHead u + coeff (vTail u)) (Φ.fn e0) + Ψ.fn (Φ'fn (vTail u)) := by
        intro u
        have hvc : u = vSmul (vHead u) e0 + vCons 0 (vTail u) := by
          funext ⟨i, hi⟩
          cases i with
          | zero => simp [vCons, vHead, e0, stdBasis, f5_mul_one]
          | succ j => simp [vCons, vTail, e0, stdBasis, f5_mul_zero]
        calc Φ.fn u
          _ = Φ.fn (vSmul (vHead u) e0 + vCons 0 (vTail u)) := congrArg Φ.fn hvc
          _ = vSmul (vHead u) (Φ.fn e0) + Φ.fn (vCons 0 (vTail u)) := by rw [Φ.map_add, Φ.map_smul]
          _ = vSmul (vHead u + coeff (vTail u)) (Φ.fn e0) + Ψ.fn (Φ'fn (vTail u)) := by
              rw [hΦ'spec (vTail u), ← vAdd_assoc, ← vAdd_smul]
      rw [hdecomp u1, hdecomp u2] at heq
      have hre1 : (Ψ.comp Θ').fn r1 + (vSmul (vHead u1 + coeff (vTail u1)) (Φ.fn e0) + Ψ.fn (Φ'fn (vTail u1))) =
          vSmul (vHead u1 + coeff (vTail u1)) (Φ.fn e0) + Ψ.fn (Θ'.fn r1 + Φ'.fn (vTail u1)) := by
        change Ψ.fn (Θ'.fn r1) + _ = _; rw [Ψ.map_add]
        funext i; simp only [vAdd_apply]
        generalize (Ψ.fn (Θ'.fn r1)) i = a; generalize (vSmul _ (Φ.fn e0)) i = b; generalize (Ψ.fn (Φ'fn (vTail u1))) i = c
        revert a b c; decide
      have hre2 : (Ψ.comp Θ').fn r2 + (vSmul (vHead u2 + coeff (vTail u2)) (Φ.fn e0) + Ψ.fn (Φ'fn (vTail u2))) =
          vSmul (vHead u2 + coeff (vTail u2)) (Φ.fn e0) + Ψ.fn (Θ'.fn r2 + Φ'.fn (vTail u2)) := by
        change Ψ.fn (Θ'.fn r2) + _ = _; rw [Ψ.map_add]
        funext i; simp only [vAdd_apply]
        generalize (Ψ.fn (Θ'.fn r2)) i = a; generalize (vSmul _ (Φ.fn e0)) i = b; generalize (Ψ.fn (Φ'fn (vTail u2))) i = c
        revert a b c; decide
      rw [hre1, hre2] at heq
      rcases hΨuniq _ _ _ _ heq with ⟨hc, hinner⟩
      rcases hΘ'uniq r1 r2 (vTail u1) (vTail u2) hinner with ⟨hr, ht⟩
      have hh : vHead u1 = vHead u2 := by
        rw [ht] at hc
        have := congrArg (fun t => t - coeff (vTail u2)) hc
        generalize vHead u1 = a at this ⊢; generalize vHead u2 = b at this ⊢
        generalize coeff (vTail u2) = c at this
        revert a b c this; decide
      refine ⟨hr, ?_⟩
      rw [← vCons_vHead_vTail u1, ← vCons_vHead_vTail u2, hh, ht]

/-- 64-case Chevalley-Warning diagonal check over `F_5^3`: every diagonal quadratic form
    `a x^2 + b y^2 + c z^2` with `a, b, c ≠ 0` has a nonzero isotropic vector. -/
private theorem chevalley_diag_f5_3 :
    ∀ a b c : Fin 5, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      ∃ x y z : Fin 5, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * (x * x) + b * (y * y) + c * (z * z) = 0 := by
  decide

/-- Every symmetric matrix on `F_5^n` (`n ≥ 3`) admits a nonzero isotropic vector `v ≠ 0`
    with `vᵀ S v = 0`. -/
theorem exists_isotropic_vec_of_ge3 {n : Nat} (hn : 3 ≤ n) (S : Mat5 n) (hS : IsSym S) :
    ∃ v : Vec5 n, v ≠ 0 ∧ quadForm S v = 0 := by
  let e0 : Vec5 n := stdBasis ⟨0, by omega⟩
  let e1 : Vec5 n := stdBasis ⟨1, by omega⟩
  let e2 : Vec5 n := stdBasis ⟨2, by omega⟩
  let a0 := quadForm S e0
  by_cases ha0 : a0 = 0
  · refine ⟨e0, ?_, ha0⟩
    intro hz; have := congrFun hz ⟨0, by omega⟩; simp [e0, stdBasis] at this
  · -- Gram-Schmidt `e1, e2` orthogonal to `e0`
    let c1 := -(dot e0 (mulVec S e1) * inv5 a0)
    let c2 := -(dot e0 (mulVec S e2) * inv5 a0)
    let f1 := e1 + vSmul c1 e0
    let f2 := e2 + vSmul c2 e0
    have h01 : dot e0 (mulVec S f1) = 0 := by
      rw [mulVec_add, dot_add_right, mulVec_smul, dot_smul_right]
      change dot e0 (mulVec S e1) + c1 * a0 = 0
      dsimp only [c1]
      rw [f5_neg_mul, f5_mul_assoc, inv5_mul a0 ha0, f5_mul_one, f5_add_neg]
    have h02 : dot e0 (mulVec S f2) = 0 := by
      rw [mulVec_add, dot_add_right, mulVec_smul, dot_smul_right]
      change dot e0 (mulVec S e2) + c2 * a0 = 0
      dsimp only [c2]
      rw [f5_neg_mul, f5_mul_assoc, inv5_mul a0 ha0, f5_mul_one, f5_add_neg]
    let a1 := quadForm S f1
    by_cases ha1 : a1 = 0
    · refine ⟨f1, ?_, ha1⟩
      intro hz; have := congrFun hz ⟨1, by omega⟩
      simp [f1, e1, e0, stdBasis, f5_mul_zero] at this
    · -- Gram-Schmidt `f2` orthogonal to `f1`
      let d2 := -(dot f1 (mulVec S f2) * inv5 a1)
      let g2 := f2 + vSmul d2 f1
      have h0g : dot e0 (mulVec S g2) = 0 := by
        rw [mulVec_add, dot_add_right, mulVec_smul, dot_smul_right, h02, h01, f5_mul_zero, f5_add_zero]
      have h1g : dot f1 (mulVec S g2) = 0 := by
        rw [mulVec_add, dot_add_right, mulVec_smul, dot_smul_right]
        change dot f1 (mulVec S f2) + d2 * a1 = 0
        dsimp only [d2]
        rw [f5_neg_mul, f5_mul_assoc, inv5_mul a1 ha1, f5_mul_one, f5_add_neg]
      let a2 := quadForm S g2
      by_cases ha2 : a2 = 0
      · refine ⟨g2, ?_, ha2⟩
        intro hz; have := congrFun hz ⟨2, by omega⟩
        simp [g2, f2, f1, e2, e1, e0, stdBasis, f5_mul_zero] at this
      · rcases chevalley_diag_f5_3 a0 a1 a2 ha0 ha1 ha2 with ⟨x, y, z, hxyz, hq⟩
        let v := vSmul x e0 + vSmul y f1 + vSmul z g2
        refine ⟨v, ?_, ?_⟩
        · intro hvz
          have h2c := congrFun hvz ⟨2, by omega⟩
          simp [v, g2, f2, f1, e2, e1, e0, stdBasis, f5_mul_zero, f5_mul_one] at h2c
          have h1c := congrFun hvz ⟨1, by omega⟩
          simp [v, g2, f2, f1, e2, e1, e0, stdBasis, h2c, f5_mul_zero, f5_zero_mul, f5_mul_one] at h1c
          have h0c := congrFun hvz ⟨0, by omega⟩
          simp [v, g2, f2, f1, e2, e1, e0, stdBasis, h2c, h1c, f5_zero_mul, f5_mul_one] at h0c
          rcases hxyz with hx | hy | hz
          · exact hx h0c
          · exact hy h1c
          · exact hz h2c
        · unfold v
          rw [quadForm_add hS, quadForm_add hS]
          have hs0 : quadForm S (vSmul x e0) = a0 * (x * x) := by
            unfold quadForm; rw [mulVec_smul, dot_smul_left, dot_smul_right]; change x * (x * a0) = a0 * (x * x)
            rw [f5_mul_comm a0, f5_mul_assoc]
          have hs1 : quadForm S (vSmul y f1) = a1 * (y * y) := by
            unfold quadForm; rw [mulVec_smul, dot_smul_left, dot_smul_right]; change y * (y * a1) = a1 * (y * y)
            rw [f5_mul_comm a1, f5_mul_assoc]
          have hs2 : quadForm S (vSmul z g2) = a2 * (z * z) := by
            unfold quadForm; rw [mulVec_smul, dot_smul_left, dot_smul_right]; change z * (z * a2) = a2 * (z * z)
            rw [f5_mul_comm a2, f5_mul_assoc]
          have hc01 : dot (vSmul x e0) (mulVec S (vSmul y f1)) = 0 := by
            rw [mulVec_smul, dot_smul_left, dot_smul_right, h01, f5_mul_zero, f5_mul_zero]
          have hc02 : dot (vSmul x e0 + vSmul y f1) (mulVec S (vSmul z g2)) = 0 := by
            rw [mulVec_smul, dot_smul_right, dot_add_left, dot_smul_left, dot_smul_left,
                h0g, h1g, f5_mul_zero, f5_mul_zero, f5_add_zero, f5_mul_zero]
          rw [hs0, hs1, hs2, hc01, hc02]
          simpa [f5_mul_zero, f5_add_zero] using hq

/-- **Witt / Chevalley-Warning Maximal Isotropic Subspace Theorem over `F_5^n`:**
    For every symmetric matrix `S : Mat5 n` and every `m` with `2 * m + 1 ≤ n`,
    there exists an `m`-dimensional isotropic linear embedding `Φ : LinEmb m n`
    satisfying `∀ u, quadForm S (Φ.fn u) = 0`. -/
theorem exists_isotropic_subspace_f5 : ∀ (m n : Nat) (_hmn : 2 * m + 1 ≤ n)
    (S : Mat5 n) (_hS : IsSym S),
    ∃ Φ : LinEmb m n, ∀ u : Vec5 m, quadForm S (Φ.fn u) = 0
  | 0, n, _, S, _ => ⟨LinEmb.empty n, fun _ => by simp [LinEmb.empty, quadForm, mulVec_zero, dot_zero_left]⟩
  | m + 1, n, hmn, S, hS => by
    have hn3 : 3 ≤ n := by omega
    rcases exists_isotropic_vec_of_ge3 hn3 S hS with ⟨v, hvne, hviso⟩
    -- Write `n = (n - 1) + 1`, take hyperplane `v⊥ = {w : dot (mulVec S v) w = 0}`
    have hn1 : n = (n - 1) + 1 := by omega
    -- Work cleanly via `n = n' + 1` where `n' = n'' + 1`
    match n, hn3, hmn, S, hS, v, hvne, hviso with
    | n'' + 2, _, hmn', S, hS, v, hvne, hviso =>
      by_cases hSv : mulVec S v = 0
      · -- `v` is in the radical of `S`: any complementary `(n''+1)`-space is `S`-orthogonal to `v`
        rcases complement_of_nonzero v hvne with ⟨Ψ, _, hΨuniq⟩
        have hΨorth : ∀ w : Vec5 (n'' + 1), dot v (mulVec S (Ψ.fn w)) = 0 := by
          intro w
          rw [dot_mulVec_sym hS, hSv, dot_zero_right]
        let S' := LinEmb.pullbackMat Ψ S
        have hS' : IsSym S' := LinEmb.pullbackMat_sym Ψ hS
        rcases exists_isotropic_subspace_f5 m (n'' + 1) (by omega) S' hS' with ⟨Φ', hΦ'⟩
        let Φ : LinEmb (m + 1) (n'' + 2) := {
          fn := fun u => vSmul (vHead u) v + Ψ.fn (Φ'.fn (vTail u))
          map_zero := by
            have hh : vHead (0 : Vec5 (m + 1)) = 0 := rfl
            have ht : vTail (0 : Vec5 (m + 1)) = 0 := rfl
            rw [hh, ht, vZero_smul, Φ'.map_zero, Ψ.map_zero, vAdd_zero]
          map_add := fun u1 u2 => by
            have hh : vHead (u1 + u2) = vHead u1 + vHead u2 := rfl
            have ht : vTail (u1 + u2) = vTail u1 + vTail u2 := rfl
            rw [hh, ht, vAdd_smul, Φ'.map_add, Ψ.map_add]
            funext i; simp only [vAdd_apply]
            generalize (vSmul (vHead u1) v) i = a; generalize (vSmul (vHead u2) v) i = b
            generalize (Ψ.fn (Φ'.fn (vTail u1))) i = c; generalize (Ψ.fn (Φ'.fn (vTail u2))) i = d
            revert a b c d; decide
          map_smul := fun c u => by
            have hh : vHead (vSmul c u) = c * vHead u := rfl
            have ht : vTail (vSmul c u) = vSmul c (vTail u) := rfl
            rw [hh, ht, vSmul_add, vSmul_smul, Φ'.map_smul, Ψ.map_smul]
          inj := fun u1 u2 heq => by
            rcases hΨuniq _ _ _ _ heq with ⟨hh, hΨ⟩
            have ht := Φ'.inj _ _ hΨ
            rw [← vCons_vHead_vTail u1, ← vCons_vHead_vTail u2, hh, ht]
        }
        refine ⟨Φ, ?_⟩
        intro u
        change quadForm S (vSmul (vHead u) v + Ψ.fn (Φ'.fn (vTail u))) = 0
        rw [quadForm_add hS]
        have hq1 : quadForm S (vSmul (vHead u) v) = 0 := by
          unfold quadForm; rw [mulVec_smul, dot_smul_left, dot_smul_right]
          change vHead u * (vHead u * quadForm S v) = 0
          rw [hviso, f5_mul_zero, f5_mul_zero]
        have hcross : dot (vSmul (vHead u) v) (mulVec S (Ψ.fn (Φ'.fn (vTail u)))) = 0 := by
          rw [dot_smul_left, hΨorth, f5_mul_zero]
        have hq2 : quadForm S (Ψ.fn (Φ'.fn (vTail u))) = 0 := by
          have := LinEmb.pullbackMat_quadForm Ψ S (Φ'.fn (vTail u)) (Φ'.fn (vTail u))
          exact this.symm.trans (hΦ' (vTail u))
        rw [hq1, hcross, hq2]; decide
      · -- `mulVec S v ≠ 0`: intersect with hyperplane `v⊥` and split off `v` inside `v⊥`
        rcases hyperplane_decomposition (mulVec S v) with ⟨Ψ, r, hΨker, hrne, hΨcov, hΨuniq⟩
        have hrnz : dot (mulVec S v) r ≠ 0 := hrne hSv
        have hv_in_Ψ : ∃ v' : Vec5 (n'' + 1), Ψ.fn v' = v := by
          rcases hΨcov v with ⟨c, u, hcu⟩
          have hd : dot (mulVec S v) v = c * dot (mulVec S v) r := by
            calc dot (mulVec S v) v
              _ = dot (mulVec S v) (vSmul c r + Ψ.fn u) := congrArg (dot (mulVec S v)) hcu
              _ = c * dot (mulVec S v) r := by
                  rw [dot_add_right, dot_smul_right, hΨker u, f5_add_zero]
          have hdv : dot (mulVec S v) v = 0 := by rw [dot_comm]; exact hviso
          rw [hdv] at hd
          have hc : c = 0 := by
            have := congrArg (fun t => t * inv5 (dot (mulVec S v) r)) hd.symm
            simpa [f5_mul_assoc, mul_inv5 _ hrnz, f5_mul_one, f5_zero_mul] using this
          subst hc; rw [vZero_smul, vZero_add] at hcu; exact ⟨u, hcu.symm⟩
        rcases hv_in_Ψ with ⟨v', hv'eq⟩
        have hv'ne : v' ≠ 0 := fun hz => hvne (by rw [← hv'eq, hz, Ψ.map_zero])
        rcases complement_of_nonzero v' hv'ne with ⟨Ψ', _, hΨ'uniq⟩
        let compΨ : LinEmb n'' (n'' + 2) := Ψ.comp Ψ'
        let S' := LinEmb.pullbackMat compΨ S
        have hS' : IsSym S' := LinEmb.pullbackMat_sym compΨ hS
        rcases exists_isotropic_subspace_f5 m n'' (by omega) S' hS' with ⟨Φ', hΦ'⟩
        let Φ : LinEmb (m + 1) (n'' + 2) := {
          fn := fun u => vSmul (vHead u) v + compΨ.fn (Φ'.fn (vTail u))
          map_zero := by
            have hh : vHead (0 : Vec5 (m + 1)) = 0 := rfl
            have ht : vTail (0 : Vec5 (m + 1)) = 0 := rfl
            rw [hh, ht, vZero_smul, Φ'.map_zero, compΨ.map_zero, vAdd_zero]
          map_add := fun u1 u2 => by
            have hh : vHead (u1 + u2) = vHead u1 + vHead u2 := rfl
            have ht : vTail (u1 + u2) = vTail u1 + vTail u2 := rfl
            rw [hh, ht, vAdd_smul, Φ'.map_add, compΨ.map_add]
            funext i; simp only [vAdd_apply]
            generalize (vSmul (vHead u1) v) i = a; generalize (vSmul (vHead u2) v) i = b
            generalize (compΨ.fn (Φ'.fn (vTail u1))) i = c; generalize (compΨ.fn (Φ'.fn (vTail u2))) i = d
            revert a b c d; decide
          map_smul := fun c u => by
            have hh : vHead (vSmul c u) = c * vHead u := rfl
            have ht : vTail (vSmul c u) = vSmul c (vTail u) := rfl
            rw [hh, ht, vSmul_add, vSmul_smul, Φ'.map_smul, compΨ.map_smul]
          inj := fun u1 u2 heq => by
            have h1 : vSmul (vHead u1) v + compΨ.fn (Φ'.fn (vTail u1)) =
                Ψ.fn (vSmul (vHead u1) v' + Ψ'.fn (Φ'.fn (vTail u1))) := by
              rw [Ψ.map_add, Ψ.map_smul, hv'eq]; rfl
            have h2 : vSmul (vHead u2) v + compΨ.fn (Φ'.fn (vTail u2)) =
                Ψ.fn (vSmul (vHead u2) v' + Ψ'.fn (Φ'.fn (vTail u2))) := by
              rw [Ψ.map_add, Ψ.map_smul, hv'eq]; rfl
            rw [h1, h2] at heq
            have hinner := Ψ.inj _ _ heq
            rcases hΨ'uniq _ _ _ _ hinner with ⟨hh, hΦ'eq⟩
            have ht := Φ'.inj _ _ hΦ'eq
            rw [← vCons_vHead_vTail u1, ← vCons_vHead_vTail u2, hh, ht]
        }
        refine ⟨Φ, ?_⟩
        intro u
        change quadForm S (vSmul (vHead u) v + compΨ.fn (Φ'.fn (vTail u))) = 0
        rw [quadForm_add hS]
        have hq1 : quadForm S (vSmul (vHead u) v) = 0 := by
          unfold quadForm; rw [mulVec_smul, dot_smul_left, dot_smul_right]
          change vHead u * (vHead u * quadForm S v) = 0
          rw [hviso, f5_mul_zero, f5_mul_zero]
        have hcross : dot (vSmul (vHead u) v) (mulVec S (compΨ.fn (Φ'.fn (vTail u)))) = 0 := by
          rw [dot_smul_left, dot_mulVec_sym hS, dot_comm]
          change vHead u * dot (mulVec S v) (Ψ.fn (Ψ'.fn (Φ'.fn (vTail u)))) = 0
          rw [hΨker, f5_mul_zero]
        have hq2 : quadForm S (compΨ.fn (Φ'.fn (vTail u))) = 0 := by
          have := LinEmb.pullbackMat_quadForm compΨ S (Φ'.fn (vTail u)) (Φ'.fn (vTail u))
          exact this.symm.trans (hΦ' (vTail u))
        rw [hq1, hcross, hq2]; decide

/-- Helper: flattening `l1.flatMap (fun a => l2.map (fun b => g a b))` sums cleanly. -/
theorem sumInt_flatMap_map {α β γ : Type} (l1 : List α) (l2 : List β)
    (g : α → β → γ) (f : γ → Int) :
    sumInt (l1.flatMap (fun a => l2.map (fun b => g a b))) f =
    sumInt l1 (fun a => sumInt l2 (fun b => f (g a b))) := by
  induction l1 with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons]
    rw [sumInt_append, sumInt_cons, sumInt_map, ih]

theorem sumZPhi_flatMap_map {α β γ : Type} (l1 : List α) (l2 : List β)
    (g : α → β → γ) (f : γ → ZPhi) :
    ZPhi.sum (l1.flatMap (fun a => l2.map (fun b => g a b))) f =
    ZPhi.sum l1 (fun a => ZPhi.sum l2 (fun b => f (g a b))) := by
  induction l1 with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons]
    rw [ZPhi.sum_append, ZPhi.sum_cons, ZPhi.sum_map, ih]

theorem sumZeta5_flatMap_map {α β γ : Type} (l1 : List α) (l2 : List β)
    (g : α → β → γ) (f : γ → Zeta5) :
    Zeta5.sum (l1.flatMap (fun a => l2.map (fun b => g a b))) f =
    Zeta5.sum l1 (fun a => Zeta5.sum l2 (fun b => f (g a b))) := by
  induction l1 with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons]
    rw [Zeta5.sum_append, Zeta5.sum_cons, Zeta5.sum_map, ih]

/-- Any bijection `g : α → β → Vec5 n` from `Nodup` lists `l1, l2` yields a permutation of `allVec5 n`. -/
theorem perm_flatMap_of_bij {α β : Type} {n : Nat}
    (l1 : List α) (l2 : List β) (h1 : l1.Nodup) (h2 : l2.Nodup)
    (g : α → β → Vec5 n)
    (hcov : ∀ x : Vec5 n, ∃ a ∈ l1, ∃ b ∈ l2, x = g a b)
    (hinj : ∀ a1 a2 b1 b2, g a1 b1 = g a2 b2 → a1 = a2 ∧ b1 = b2) :
    (l1.flatMap (fun a => l2.map (fun b => g a b))).Perm (allVec5 n) := by
  have hnd : (l1.flatMap (fun a => l2.map (fun b => g a b))).Nodup := by
    apply nodup_flatMap_disjoint h1
    · intro a _
      exact nodup_map_of_inj (fun b1 b2 hb => (hinj a a b1 b2 hb).2) h2
    · intro a _ b _ hab y hy1 hy2
      rcases List.mem_map.mp hy1 with ⟨b1, _, rfl⟩
      rcases List.mem_map.mp hy2 with ⟨b2, _, hgb⟩
      exact hab (hinj a b b1 b2 hgb.symm).1
  apply perm_of_nodup_iff hnd (allVec5_nodup n)
  intro x
  constructor
  · intro _; exact mem_allVec5 n x
  · intro _
    rcases hcov x with ⟨a, ha, b, hb, rfl⟩
    exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

theorem sumInt_coset_partition {m n : Nat} (Φ : LinEmb m n) (Θ : LinEmb (n - m) n)
    (hcov : ∀ x : Vec5 n, ∃ (r : Vec5 (n - m)) (u : Vec5 m), x = Θ.fn r + Φ.fn u)
    (huniq : ∀ r1 r2 u1 u2, Θ.fn r1 + Φ.fn u1 = Θ.fn r2 + Φ.fn u2 → r1 = r2 ∧ u1 = u2)
    (f : Vec5 n → Int) :
    sumInt (allVec5 n) f =
    sumInt (allVec5 (n - m)) (fun r => sumInt (allVec5 m) (fun u => f (Θ.fn r + Φ.fn u))) := by
  rw [← sumInt_flatMap_map]
  symm
  exact sumInt_perm (perm_flatMap_of_bij (allVec5 (n - m)) (allVec5 m)
    (allVec5_nodup _) (allVec5_nodup _) (fun r u => Θ.fn r + Φ.fn u)
    (fun x => by rcases hcov x with ⟨r, u, hx⟩; exact ⟨r, mem_allVec5 _ r, u, mem_allVec5 _ u, hx⟩)
    huniq) f

theorem sumZeta5_coset_partition {m n : Nat} (Φ : LinEmb m n) (Θ : LinEmb (n - m) n)
    (hcov : ∀ x : Vec5 n, ∃ (r : Vec5 (n - m)) (u : Vec5 m), x = Θ.fn r + Φ.fn u)
    (huniq : ∀ r1 r2 u1 u2, Θ.fn r1 + Φ.fn u1 = Θ.fn r2 + Φ.fn u2 → r1 = r2 ∧ u1 = u2)
    (f : Vec5 n → Zeta5) :
    Zeta5.sum (allVec5 n) f =
    Zeta5.sum (allVec5 (n - m)) (fun r => Zeta5.sum (allVec5 m) (fun u => f (Θ.fn r + Φ.fn u))) := by
  rw [← sumZeta5_flatMap_map]
  symm
  exact sumZeta5_perm (perm_flatMap_of_bij (allVec5 (n - m)) (allVec5 m)
    (allVec5_nodup _) (allVec5_nodup _) (fun r u => Θ.fn r + Φ.fn u)
    (fun x => by rcases hcov x with ⟨r, u, hx⟩; exact ⟨r, mem_allVec5 _ r, u, mem_allVec5 _ u, hx⟩)
    huniq) f

theorem sumInt_hyperplane_partition {m : Nat} (Ψ : LinEmb m (m + 1)) (r : Vec5 (m + 1))
    (hcov : ∀ x : Vec5 (m + 1), ∃ (c : Fin 5) (u : Vec5 m), x = vSmul c r + Ψ.fn u)
    (huniq : ∀ c1 c2 u1 u2, vSmul c1 r + Ψ.fn u1 = vSmul c2 r + Ψ.fn u2 → c1 = c2 ∧ u1 = u2)
    (f : Vec5 (m + 1) → Int) :
    sumInt (allVec5 (m + 1)) f =
    sumInt allF5 (fun c => sumInt (allVec5 m) (fun u => f (vSmul c r + Ψ.fn u))) := by
  rw [← sumInt_flatMap_map]
  symm
  exact sumInt_perm (perm_flatMap_of_bij allF5 (allVec5 m) allF5_nodup (allVec5_nodup m)
    (fun c u => vSmul c r + Ψ.fn u)
    (fun x => by rcases hcov x with ⟨c, u, hx⟩; exact ⟨c, mem_allF5 c, u, mem_allVec5 m u, hx⟩)
    huniq) f

theorem sumZeta5_hyperplane_partition {m : Nat} (Ψ : LinEmb m (m + 1)) (r : Vec5 (m + 1))
    (hcov : ∀ x : Vec5 (m + 1), ∃ (c : Fin 5) (u : Vec5 m), x = vSmul c r + Ψ.fn u)
    (huniq : ∀ c1 c2 u1 u2, vSmul c1 r + Ψ.fn u1 = vSmul c2 r + Ψ.fn u2 → c1 = c2 ∧ u1 = u2)
    (f : Vec5 (m + 1) → Zeta5) :
    Zeta5.sum (allVec5 (m + 1)) f =
    Zeta5.sum allF5 (fun c => Zeta5.sum (allVec5 m) (fun u => f (vSmul c r + Ψ.fn u))) := by
  rw [← sumZeta5_flatMap_map]
  symm
  exact sumZeta5_perm (perm_flatMap_of_bij allF5 (allVec5 m) allF5_nodup (allVec5_nodup m)
    (fun c u => vSmul c r + Ψ.fn u)
    (fun x => by rcases hcov x with ⟨c, u, hx⟩; exact ⟨c, mem_allF5 c, u, mem_allVec5 m u, hx⟩)
    huniq) f

end M03Effective
