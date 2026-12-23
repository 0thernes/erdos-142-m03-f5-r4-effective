/-
  M03Effective/Z4TorsionSharpThreshold.lean
  ------------------------------------------------------------------------------
  CROWN JEWEL #4 (Target M18 — Torsion / (Z/4Z)^n Sharp Threshold & Biorthogonal
  Half-Density Obstruction):
    1. Exact all-n fiber-difference characterization of proper-4-AP-free subsets
       A ⊆ (Z/4Z)^n:
         Proper4APFree4 n A ↔ ∀ u w : Vec2 n, u ≠ w →
           (u ⊕ w) ∉ (A_u ⊕ A_u) ∩ (A_w ⊕ A_w).
    2. Universal Half-Density Ceiling for ALL n ≥ 1:
         |A| ≤ 2^(2n - 1) + 2^(n - 1).
    3. Half-Density Missing-Difference Hyperplane Lemma for ALL n ≥ 1:
       Every S ⊆ F_2^n of size 2^(n - 1) missing at least one difference d_0 has
       M(S) := {d : d ∉ S ⊕ S} = d_0 ⊕ K(S) ⊆ {d : ℓ_S · d = 1}.
    4. Exact Sharp Threshold of the Universal Ceiling (ALL n ≥ 4):
       - Attained for n = 1, 2, 3: r_4(Z/4Z) = 3, r_4((Z/4Z)^2) = 10,
         r_4((Z/4Z)^3) = 36 (explicit kernel-verified witnesses).
       - STRICTLY FAILS FOR EVERY n ≥ 4: |A| < 2^(2n - 1) + 2^(n - 1), proved via
         the Skew-Tournament Even-Weight Kernel Injection (2^n - 2 ≤ 2n ⇒ n ≤ 3).
    5. Universal Quadratic Cap on Half-Density Fibers (ALL n ≥ 1):
         |{u ∈ F_2^n : |A_u| ≥ 2^(n - 1)}| ≤ (n + 1)^2 + 1,
       proved via the Biorthogonal Rank-1 Matrix Trace Injection over F_2!
       Corollary: strict sub-half-density |A| < 2^(2n - 1) for ALL n ≥ 8!
    6. Exact Half-Density 128-Point Witness in (Z/4Z)^4 (128 = 2^(2·4 - 1),
       strictly beating 36^(4/3) since 128^3 = 2097152 > 1679616 = 36^4) +
       Supermultiplicativity yielding r_4((Z/4Z)^(4k)) ≥ 128^k for all k!

  Zero sorry, zero admit, zero custom axioms, zero Mathlib.
-/

namespace M03Effective.Z4Threshold

/-! ============================================================================
    SECTION 1: F_2^n AND (Z/4Z)^n ARITHMETIC, DECIDABLE EQUALITY & ENUMERATIONS
    ============================================================================ -/

abbrev Vec2 (n : Nat) := Fin n → Bool
abbrev Vec4 (n : Nat) := Fin n → Fin 4

private def finAllCheck {n : Nat} (p : Fin n → Bool) : (k : Nat) → k ≤ n → Bool
  | 0, _ => true
  | k + 1, hk => p ⟨k, by omega⟩ && finAllCheck p k (by omega)

private theorem finAllCheck_iff {n : Nat} (p : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n), finAllCheck p k hk = true ↔ ∀ i : Fin n, i.val < k → p i = true
  | 0, _ => ⟨fun _ i hi => by omega, fun _ => rfl⟩
  | k + 1, hk => by
    simp only [finAllCheck, Bool.and_eq_true, finAllCheck_iff p k (by omega)]
    constructor
    · rintro ⟨hk1, hlt⟩ i hi
      by_cases heq : i.val = k
      · have hfin : i = ⟨k, by omega⟩ := Fin.ext heq
        rw [hfin]; exact hk1
      · exact hlt i (by omega)
    · intro hall
      exact ⟨hall ⟨k, by omega⟩ (Nat.lt_succ_self k), fun i hi => hall i (by omega)⟩

instance instDecEqVec2 (n : Nat) : DecidableEq (Vec2 n) := fun a b =>
  if h : finAllCheck (fun i => a i == b i) n (Nat.le_refl n) = true then
    isTrue (by
      funext i
      have hi := (finAllCheck_iff _ n (Nat.le_refl n)).mp h i i.isLt
      exact beq_iff_eq.mp hi)
  else
    isFalse (fun heq => h ((finAllCheck_iff _ n (Nat.le_refl n)).mpr (fun i _ => by rw [heq]; exact beq_self_eq_true _)))

instance instDecEqVec4 (n : Nat) : DecidableEq (Vec4 n) := fun a b =>
  if h : finAllCheck (fun i => a i == b i) n (Nat.le_refl n) = true then
    isTrue (by
      funext i
      have hi := (finAllCheck_iff _ n (Nat.le_refl n)).mp h i i.isLt
      exact beq_iff_eq.mp hi)
  else
    isFalse (fun heq => h ((finAllCheck_iff _ n (Nat.le_refl n)).mpr (fun i _ => by rw [heq]; exact beq_self_eq_true _)))

def v2Zero (n : Nat) : Vec2 n := fun _ => false
def v2Xor {n : Nat} (a b : Vec2 n) : Vec2 n := fun i => xor (a i) (b i)
def v2Basis {n : Nat} (j : Fin n) : Vec2 n := fun i => decide (i = j)

def v4Add {n : Nat} (a b : Vec4 n) : Vec4 n := fun i => a i + b i
def v4Sub {n : Nat} (a b : Vec4 n) : Vec4 n := fun i => a i - b i
def v4Zero (n : Nat) : Vec4 n := fun _ => 0

def dot2Aux {n : Nat} (a b : Vec2 n) : Nat → Bool
  | 0 => false
  | k + 1 =>
    if h : k < n then xor (dot2Aux a b k) (a ⟨k, h⟩ && b ⟨k, h⟩)
    else dot2Aux a b k

def dot2 {n : Nat} (a b : Vec2 n) : Bool := dot2Aux a b n

theorem v2Xor_comm {n : Nat} (a b : Vec2 n) : v2Xor a b = v2Xor b a := by
  funext i; unfold v2Xor; cases a i <;> cases b i <;> rfl

theorem v2Xor_assoc {n : Nat} (a b c : Vec2 n) : v2Xor (v2Xor a b) c = v2Xor a (v2Xor b c) := by
  funext i; unfold v2Xor; cases a i <;> cases b i <;> cases c i <;> rfl

theorem v2Xor_self {n : Nat} (a : Vec2 n) : v2Xor a a = v2Zero n := by
  funext i; unfold v2Xor v2Zero; cases a i <;> rfl

theorem v2Xor_zero_left {n : Nat} (a : Vec2 n) : v2Xor (v2Zero n) a = a := by
  funext i; unfold v2Xor v2Zero; cases a i <;> rfl

theorem v2Xor_zero_right {n : Nat} (a : Vec2 n) : v2Xor a (v2Zero n) = a := by
  funext i; unfold v2Xor v2Zero; cases a i <;> rfl

theorem v2Xor_cancel_right {n : Nat} (a b : Vec2 n) : v2Xor (v2Xor a b) b = a := by
  rw [v2Xor_assoc, v2Xor_self, v2Xor_zero_right]

theorem v2Xor_cancel_left {n : Nat} (a b : Vec2 n) : v2Xor a (v2Xor a b) = b := by
  rw [← v2Xor_assoc, v2Xor_self, v2Xor_zero_left]

theorem dot2Aux_zero_left {n : Nat} (b : Vec2 n) : ∀ k, dot2Aux (v2Zero n) b k = false
  | 0 => rfl
  | k + 1 => by
    unfold dot2Aux; split
    · rw [dot2Aux_zero_left b k]; rfl
    · exact dot2Aux_zero_left b k

theorem dot2_zero_left {n : Nat} (b : Vec2 n) : dot2 (v2Zero n) b = false :=
  dot2Aux_zero_left b n

theorem dot2Aux_comm {n : Nat} (a b : Vec2 n) : ∀ k, dot2Aux a b k = dot2Aux b a k
  | 0 => rfl
  | k + 1 => by
    unfold dot2Aux; split
    · rw [dot2Aux_comm a b k, Bool.and_comm]
    · exact dot2Aux_comm a b k

theorem dot2_comm {n : Nat} (a b : Vec2 n) : dot2 a b = dot2 b a := dot2Aux_comm a b n

theorem dot2Aux_xor_right {n : Nat} (a b c : Vec2 n) :
    ∀ k, dot2Aux a (v2Xor b c) k = xor (dot2Aux a b k) (dot2Aux a c k)
  | 0 => rfl
  | k + 1 => by
    unfold dot2Aux; split
    · rw [dot2Aux_xor_right a b c k]
      unfold v2Xor
      generalize dot2Aux a b k = x; generalize dot2Aux a c k = y
      generalize a ⟨k, _⟩ = p; generalize b ⟨k, _⟩ = q; generalize c ⟨k, _⟩ = r
      cases x <;> cases y <;> cases p <;> cases q <;> cases r <;> rfl
    · exact dot2Aux_xor_right a b c k

theorem dot2_xor_right {n : Nat} (a b c : Vec2 n) :
    dot2 a (v2Xor b c) = xor (dot2 a b) (dot2 a c) :=
  dot2Aux_xor_right a b c n

theorem dot2_xor_left {n : Nat} (a b c : Vec2 n) :
    dot2 (v2Xor a b) c = xor (dot2 a c) (dot2 b c) := by
  rw [dot2_comm, dot2_xor_right, dot2_comm c a, dot2_comm c b]

theorem dot2Aux_basis_below {n : Nat} (a : Vec2 n) (j : Fin n) :
    ∀ k, k ≤ j.val → dot2Aux a (v2Basis j) k = false
  | 0, _ => rfl
  | k + 1, hk => by
    unfold dot2Aux; split
    · next hkn =>
      rw [dot2Aux_basis_below a j k (by omega)]
      have hne : (⟨k, hkn⟩ : Fin n) ≠ j := fun heq => by
        have hv : k = j.val := congrArg Fin.val heq
        omega
      simp [v2Basis, hne]
    · exact dot2Aux_basis_below a j k (by omega)

theorem dot2Aux_basis_above {n : Nat} (a : Vec2 n) (j : Fin n) :
    ∀ k, j.val < k → k ≤ n → dot2Aux a (v2Basis j) k = a j
  | 0, hj, _ => by omega
  | k + 1, hj, hkn => by
    unfold dot2Aux
    have hlt : k < n := by omega
    simp only [hlt, ↓reduceDIte]
    by_cases heq : k = j.val
    · have hfin : (⟨k, hlt⟩ : Fin n) = j := Fin.ext heq
      rw [dot2Aux_basis_below a j k (by omega), hfin]
      simp [v2Basis]
    · have hne : (⟨k, hlt⟩ : Fin n) ≠ j := fun h => heq (congrArg Fin.val h)
      rw [dot2Aux_basis_above a j k (by omega) (by omega)]
      simp [v2Basis, hne]

theorem dot2_basis_right {n : Nat} (a : Vec2 n) (j : Fin n) :
    dot2 a (v2Basis j) = a j :=
  dot2Aux_basis_above a j n j.isLt (Nat.le_refl n)

/-- Nodup preservation under injective map. -/
theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: t, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj hf hnd.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b, hbt, hfab⟩
    exact hnd.1 ((hf b a hfab) ▸ hbt)

/-- Canonical duplicate-free enumeration of `Vec2 n` (length `2^n`). -/
def v2Cons {n : Nat} (b : Bool) (v : Vec2 n) : Vec2 (n + 1) :=
  fun i => if h : i.val = 0 then b else v ⟨i.val - 1, by omega⟩

def allVec2 : (n : Nat) → List (Vec2 n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
    let prev := allVec2 n
    prev.map (v2Cons false) ++ prev.map (v2Cons true)

theorem allVec2_length : ∀ n : Nat, (allVec2 n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [allVec2, List.length_append, List.length_map, allVec2_length n, Nat.pow_succ]
    omega

theorem mem_allVec2 : ∀ (n : Nat) (v : Vec2 n), v ∈ allVec2 n
  | 0, v => by
    simp only [allVec2, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | n + 1, v => by
    let tail : Vec2 n := fun i => v ⟨i.val + 1, by omega⟩
    have hmem : tail ∈ allVec2 n := mem_allVec2 n tail
    have heq : v = v2Cons (v ⟨0, by omega⟩) tail := by
      funext i; unfold v2Cons
      by_cases h0 : i.val = 0
      · simp only [h0, ↓reduceDIte]
        congr 1; exact Fin.ext h0
      · simp only [h0, ↓reduceDIte]
        dsimp only [tail]
        have hidx : i.val - 1 + 1 = i.val := by omega
        exact congrArg v (Fin.ext hidx.symm)
    rw [heq]; unfold allVec2
    cases h : v ⟨0, by omega⟩
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨tail, hmem, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨tail, hmem, rfl⟩)

theorem v2Cons_inj {n : Nat} {b1 b2 : Bool} {v1 v2 : Vec2 n}
    (h : v2Cons b1 v1 = v2Cons b2 v2) : b1 = b2 ∧ v1 = v2 := by
  have hb : b1 = b2 := by
    have h0 := congrFun h ⟨0, by omega⟩
    simpa [v2Cons] using h0
  have hv : v1 = v2 := by
    funext i
    have hi := congrFun h ⟨i.val + 1, by omega⟩
    simpa [v2Cons] using hi
  exact ⟨hb, hv⟩

theorem allVec2_nodup : ∀ n : Nat, (allVec2 n).Nodup
  | 0 => by simp [allVec2]
  | n + 1 => by
    have ih := allVec2_nodup n
    unfold allVec2
    apply List.nodup_append.mpr
    refine ⟨nodup_map_of_inj (fun a b h => (v2Cons_inj h).2) ih,
            nodup_map_of_inj (fun a b h => (v2Cons_inj h).2) ih, ?_⟩
    intro x hx y hy heq
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
    have hfalse := (v2Cons_inj heq).1
    cases hfalse

def card2 {n : Nat} (S : Vec2 n → Bool) : Nat :=
  ((allVec2 n).filter S).length

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l2, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (by simp)
    have hsub' : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have ih := nodup_length_le_of_subset t (l2.erase a) hnd.2 hsub'
    have hlen : (l2.erase a).length + 1 = l2.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l2.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

theorem nodup_perm_of_iff {α : Type} [DecidableEq α] (l1 l2 : List α)
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hiff : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1.Perm l2 :=
  (List.perm_ext_iff_of_nodup h1 h2).mpr hiff

theorem card2_xor_eq {n : Nat} (S : Vec2 n → Bool) (d : Vec2 n) :
    card2 (fun x => S (v2Xor x d)) = card2 S := by
  unfold card2
  have hperm : ((allVec2 n).map (fun x => v2Xor x d)).Perm (allVec2 n) := by
    apply nodup_perm_of_iff
    · exact nodup_map_of_inj (fun a b h => by
        have := congrArg (fun v => v2Xor v d) h
        simpa [v2Xor_cancel_right] using this) (allVec2_nodup n)
    · exact allVec2_nodup n
    · intro y
      constructor
      · intro _; exact mem_allVec2 n y
      · intro _; exact List.mem_map.mpr ⟨v2Xor y d, mem_allVec2 n _, v2Xor_cancel_right y d⟩
  have hf := hperm.filter S
  rw [List.filter_map] at hf
  have hlen := hf.length_eq
  rw [List.length_map] at hlen
  exact hlen

theorem card2_add_compl {n : Nat} (S : Vec2 n → Bool) :
    card2 S + card2 (fun x => !S x) = 2 ^ n := by
  unfold card2
  have hgen : ∀ (l : List (Vec2 n)), (l.filter S).length + (l.filter (fun x => !S x)).length = l.length := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.filter_cons, List.length_cons]
      cases S a <;> simp <;> omega
  rw [hgen (allVec2 n), allVec2_length]

theorem card2_le_of_imp {n : Nat} (P Q : Vec2 n → Bool)
    (h : ∀ x, P x = true → Q x = true) : card2 P ≤ card2 Q := by
  unfold card2
  have hgen : ∀ (l : List (Vec2 n)), (l.filter P).length ≤ (l.filter Q).length := by
    intro l; induction l with
    | nil => exact Nat.le_refl 0
    | cons a t ih =>
      simp only [List.filter_cons]
      cases hp : P a
      · cases Q a <;> simp <;> omega
      · rw [h a hp]; simp; omega
  exact hgen (allVec2 n)

theorem card2_hyperplane {n : Nat} (ℓ : Vec2 n) (hℓ : ℓ ≠ v2Zero n) :
    2 * card2 (fun x => dot2 ℓ x) = 2 ^ n := by
  have hex : ∃ j : Fin n, ℓ j = true :=
    Classical.byContradiction (fun hall => hℓ (by
      funext j
      cases hj : ℓ j
      · rfl
      · exact absurd ⟨j, hj⟩ hall))
  rcases hex with ⟨j, hj⟩
  let e := v2Basis j
  have hdot_e : dot2 ℓ e = true := by rw [dot2_basis_right]; exact hj
  have hcompl : (fun x => !dot2 ℓ x) = (fun x => dot2 ℓ (v2Xor x e)) := by
    funext x; rw [dot2_xor_right, hdot_e]; cases dot2 ℓ x <;> rfl
  have hsum := card2_add_compl (fun x => dot2 ℓ x)
  have hxor := card2_xor_eq (fun x => dot2 ℓ x) e
  rw [hcompl, hxor] at hsum
  omega

theorem nat_le_of_two_pow_le {k m : Nat} (h : 2 ^ k ≤ 2 ^ m) : k ≤ m :=
  Classical.byContradiction (fun hgt => by
    have hlt : m + 1 ≤ k := by omega
    have hstep : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hlt
    rw [Nat.pow_succ] at hstep
    have hpos : 0 < 2 ^ m := Nat.pow_pos (by omega)
    omega)

/-- Bijection between `Vec4 n` and `Vec2 n × Vec2 n` via `(parity, quotient)`. -/
def parity4 {n : Nat} (z : Vec4 n) : Vec2 n := fun i => (z i).val % 2 == 1
def quot4 {n : Nat} (z : Vec4 n) : Vec2 n := fun i => (z i).val / 2 == 1

def fromPair4 {n : Nat} (u x : Vec2 n) : Vec4 n :=
  fun i => match u i, x i with
    | false, false => 0
    | true,  false => 1
    | false, true  => 2
    | true,  true  => 3

theorem fromPair4_parity_quot {n : Nat} (z : Vec4 n) :
    fromPair4 (parity4 z) (quot4 z) = z := by
  funext i; unfold fromPair4 parity4 quot4
  generalize z i = c; revert c; decide

theorem parity4_fromPair4 {n : Nat} (u x : Vec2 n) : parity4 (fromPair4 u x) = u := by
  funext i; unfold fromPair4 parity4; dsimp only; cases u i <;> cases x i <;> rfl

theorem quot4_fromPair4 {n : Nat} (u x : Vec2 n) : quot4 (fromPair4 u x) = x := by
  funext i; unfold fromPair4 quot4; dsimp only; cases u i <;> cases x i <;> rfl

def allVec4 (n : Nat) : List (Vec4 n) :=
  (allVec2 n).flatMap (fun u => (allVec2 n).map (fun x => fromPair4 u x))

theorem allVec4_length (n : Nat) : (allVec4 n).length = 4 ^ n := by
  unfold allVec4
  have hgen : ∀ (l1 l2 : List (Vec2 n)),
      (l1.flatMap (fun u => l2.map (fun x => fromPair4 u x))).length = l1.length * l2.length := by
    intro l1 l2; induction l1 with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
      grind
  rw [hgen, allVec2_length]
  clear hgen
  have h4 : 4 ^ n = 2 ^ n * 2 ^ n := by
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [Nat.pow_succ, Nat.pow_succ, ih]; grind
  exact h4.symm

def fiber4 {n : Nat} (A : Vec4 n → Bool) (u : Vec2 n) : Vec2 n → Bool :=
  fun x => A (fromPair4 u x)

def sumNat {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | a :: t, f => f a + sumNat t f

theorem sumNat_le_sumNat {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : sumNat l f ≤ sumNat l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [sumNat]
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sumNat_const {α : Type} (l : List α) (c : Nat) : sumNat l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumNat]
  | cons a t ih => simp only [sumNat, List.length_cons, ih]; grind

theorem sumNat_perm {α : Type} {l1 l2 : List α} (h : l1.Perm l2) (f : α → Nat) :
    sumNat l1 f = sumNat l2 f := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [sumNat, ih]
  | swap a b l => simp only [sumNat]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sumNat_congr {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x = g x) :
    sumNat l f = sumNat l g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [sumNat, h a (by simp), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumNat_add {α : Type} (l : List α) (f g : α → Nat) :
    sumNat l (fun x => f x + g x) = sumNat l f + sumNat l g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [sumNat, ih]; omega

theorem sumNat_comm {α β : Type} (l1 : List α) (l2 : List β) (g : α → β → Nat) :
    sumNat l1 (fun x => sumNat l2 (fun y => g x y)) =
    sumNat l2 (fun y => sumNat l1 (fun x => g x y)) := by
  induction l1 with
  | nil =>
    simp only [sumNat]
    induction l2 with
    | nil => rfl
    | cons b bs ihb => simp only [sumNat, Nat.zero_add]; exact ihb
  | cons a t ih => simp only [sumNat, ih, sumNat_add]

theorem sumNat_ind {α : Type} [DecidableEq α] (l : List α) (w : α) (c : Nat)
    (hnd : l.Nodup) (hmw : w ∈ l) : sumNat l (fun v => if v = w then c else 0) = c := by
  induction l with
  | nil => cases hmw
  | cons a t ih =>
    rw [List.nodup_cons] at hnd; simp only [sumNat]
    by_cases ha : a = w
    · subst ha; simp only [↓reduceIte]
      have hz : ∀ xs : List α, a ∉ xs → sumNat xs (fun v => if v = a then c else 0) = 0 := by
        intro xs hna; induction xs with
        | nil => rfl
        | cons b bs ihb =>
          have hne : b ≠ a := fun h => hna (h ▸ by simp)
          simp only [sumNat, hne, ↓reduceIte, Nat.zero_add]
          exact ihb (fun hm => hna (List.mem_cons_of_mem b hm))
      rw [hz t hnd.1]; omega
    · simp only [ha, ↓reduceIte]
      rw [ih hnd.2 ((List.mem_cons.mp hmw).resolve_left (fun h => ha h.symm))]; omega

def card4 {n : Nat} (A : Vec4 n → Bool) : Nat :=
  ((allVec4 n).filter A).length

theorem card4_eq_sum_fibers {n : Nat} (A : Vec4 n → Bool) :
    card4 A = sumNat (allVec2 n) (fun u => card2 (fiber4 A u)) := by
  unfold card4 allVec4 card2 fiber4
  have hgen : ∀ (l : List (Vec2 n)),
      ((l.flatMap (fun u => (allVec2 n).map (fun x => fromPair4 u x))).filter A).length =
      sumNat l (fun u => ((allVec2 n).filter (fun x => A (fromPair4 u x))).length) := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.filter_map,
                 List.length_map, sumNat, ih]
      rfl
  exact hgen (allVec2 n)

/-! ============================================================================
    SECTION 2: EXACT ALL-n FIBER-DIFFERENCE CHARACTERIZATION OF PROPER 4-APs
    ============================================================================ -/

def Proper4APFree4 (n : Nat) (A : Vec4 n → Bool) : Prop :=
  ∀ x d : Vec4 n, v4Add d d ≠ v4Zero n →
    A x = true → A (v4Add x d) = true → A (v4Add x (v4Add d d)) = true →
    A (v4Add x (v4Add d (v4Add d d))) = false

def InDiffSet {n : Nat} (S : Vec2 n → Bool) (d : Vec2 n) : Prop :=
  ∃ x : Vec2 n, S x = true ∧ S (v2Xor x d) = true

/-- **THEOREM 1 (EXACT ALL-n FIBER-DIFFERENCE CHARACTERIZATION):** -/
theorem z4_proper4APFree_iff_fiber_disjoint (n : Nat) (A : Vec4 n → Bool) :
    Proper4APFree4 n A ↔
    ∀ u w : Vec2 n, u ≠ w → ¬(InDiffSet (fiber4 A u) (v2Xor u w) ∧ InDiffSet (fiber4 A w) (v2Xor u w)) := by
  constructor
  · intro hA u w huw ⟨⟨a, ha1, ha2⟩, ⟨b, hb1, hb2⟩⟩
    let x := fromPair4 u a
    let y := fromPair4 w b
    let d := v4Sub y x
    have h2d : v4Add d d ≠ v4Zero n := by
      intro hz
      apply huw; funext i
      have hi := congrFun hz i
      have h1 : d i = y i - x i := rfl
      have hpu : u i = ((x i).val % 2 == 1) := (congrFun (parity4_fromPair4 u a) i).symm
      have hpw : w i = ((y i).val % 2 == 1) := (congrFun (parity4_fromPair4 w b) i).symm
      rw [hpu, hpw]
      simp only [v4Add, v4Zero, h1] at hi
      generalize x i = c1 at hi ⊢; generalize y i = c2 at hi ⊢
      revert c1 c2 hi; decide
    have hx : A x = true := ha1
    have hxd : v4Add x d = y := by
      funext i; unfold v4Add; dsimp only [d]; unfold v4Sub
      generalize x i = c1; generalize y i = c2; revert c1 c2; decide
    have hx2d : v4Add x (v4Add d d) = fromPair4 u (v2Xor a (v2Xor u w)) := by
      funext i; unfold v4Add; dsimp only [d]; unfold v4Sub; dsimp only [x, y]; unfold fromPair4 v2Xor
      generalize u i = bu; generalize w i = bw; generalize a i = ba; generalize b i = bb
      cases bu <;> cases bw <;> cases ba <;> cases bb <;> rfl
    have hx3d : v4Add x (v4Add d (v4Add d d)) = fromPair4 w (v2Xor b (v2Xor u w)) := by
      funext i; unfold v4Add; dsimp only [d]; unfold v4Sub; dsimp only [x, y]; unfold fromPair4 v2Xor
      generalize u i = bu; generalize w i = bw; generalize a i = ba; generalize b i = bb
      cases bu <;> cases bw <;> cases ba <;> cases bb <;> rfl
    have h1' : A (v4Add x d) = true := by rw [hxd]; exact hb1
    have h2' : A (v4Add x (v4Add d d)) = true := by rw [hx2d]; exact ha2
    have hfalse := hA x d h2d hx h1' h2'
    rw [hx3d] at hfalse
    have hb2' : A (fromPair4 w (v2Xor b (v2Xor u w))) = true := hb2
    rw [hb2'] at hfalse; cases hfalse
  · intro hdisj x d h2d h0 h1 h2
    let u := parity4 x
    let w := parity4 (v4Add x d)
    have huw : u ≠ w := by
      intro heq; apply h2d; funext i
      have hi := congrFun heq i
      simp only [u, w, parity4, v4Add, v4Zero] at hi ⊢
      generalize x i = cx at hi; generalize d i = cd at hi ⊢
      revert cx cd hi; decide
    have he2 : v4Add x (v4Add d d) = fromPair4 u (v2Xor (quot4 x) (v2Xor u w)) := by
      funext i; dsimp only [u, w]; unfold parity4 quot4 fromPair4 v2Xor v4Add; dsimp only
      generalize x i = cx; generalize d i = cd; revert cx cd; decide
    have he3 : v4Add x (v4Add d (v4Add d d)) = fromPair4 w (v2Xor (quot4 (v4Add x d)) (v2Xor u w)) := by
      funext i; dsimp only [u, w]; unfold parity4 quot4 fromPair4 v2Xor v4Add; dsimp only
      generalize x i = cx; generalize d i = cd; revert cx cd; decide
    by_cases h3 : A (v4Add x (v4Add d (v4Add d d))) = true
    · exfalso
      apply hdisj u w huw
      refine ⟨⟨quot4 x, ?_, ?_⟩, ⟨quot4 (v4Add x d), ?_, ?_⟩⟩
      · unfold fiber4; rwa [fromPair4_parity_quot]
      · unfold fiber4; rwa [← he2]
      · unfold fiber4; rwa [fromPair4_parity_quot]
      · unfold fiber4; rwa [← he3]
    · cases hv : A (v4Add x (v4Add d (v4Add d d)))
      · rfl
      · exact absurd hv h3

/-! ============================================================================
    SECTION 3: UNIVERSAL HALF-DENSITY CEILING & MISSING-DIFFERENCE HYPERPLANES
    ============================================================================ -/

theorem inDiffSet_of_gt_half {n : Nat} (S : Vec2 n → Bool) (hgt : 2 ^ n < 2 * card2 S) (d : Vec2 n) :
    InDiffSet S d :=
  Classical.byContradiction (fun hno => by
    have himp : ∀ x, S x = true → !S (v2Xor x d) = true := by
      intro x hx
      cases hxd : S (v2Xor x d)
      · rfl
      · exact absurd ⟨x, hx, hxd⟩ hno
    have hle := card2_le_of_imp S (fun x => !S (v2Xor x d)) himp
    have hcomp := card2_add_compl (fun x => S (v2Xor x d))
    rw [card2_xor_eq] at hcomp
    omega)

theorem at_most_one_full_diff_fiber {n : Nat} (A : Vec4 n → Bool) (hA : Proper4APFree4 n A)
    {u w : Vec2 n} (hu : ∀ d, InDiffSet (fiber4 A u) d) (hw : ∀ d, InDiffSet (fiber4 A w) d) :
    u = w :=
  Classical.byContradiction (fun hne =>
    (z4_proper4APFree_iff_fiber_disjoint n A).mp hA u w hne ⟨hu _, hw _⟩)

/-- **THEOREM 2 (UNIVERSAL HALF-DENSITY CEILING FOR ALL n ≥ 1):** -/
theorem r4_z4_universal_upper_bound (n : Nat) (hn : 1 ≤ n) (A : Vec4 n → Bool)
    (hA : Proper4APFree4 n A) :
    card4 A ≤ 2 ^ (2 * n - 1) + 2 ^ (n - 1) := by
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have h1 : 2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (2 ^ ·) (by omega)
    rw [h1, Nat.pow_succ]; omega
  have h2n : 2 ^ (2 * n - 1) = 2 ^ n * 2 ^ (n - 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [card4_eq_sum_fibers, h2n]
  by_cases hex : ∃ u0 : Vec2 n, 2 ^ (n - 1) < card2 (fiber4 A u0)
  · rcases hex with ⟨u0, hu0⟩
    have hu0_full : ∀ d, InDiffSet (fiber4 A u0) d :=
      inDiffSet_of_gt_half (fiber4 A u0) (by omega)
    have hother : ∀ u : Vec2 n, u ≠ u0 → card2 (fiber4 A u) ≤ 2 ^ (n - 1) := fun u hne =>
      Classical.byContradiction (fun hgt =>
        hne (at_most_one_full_diff_fiber A hA (inDiffSet_of_gt_half (fiber4 A u) (by omega)) hu0_full))
    have hle_bound : ∀ u ∈ allVec2 n, card2 (fiber4 A u) ≤ 2 ^ (n - 1) + if u = u0 then 2 ^ (n - 1) else 0 := by
      intro u _
      by_cases heq : u = u0
      · subst heq; simp only [↓reduceIte]; have hcap := card2_add_compl (fiber4 A u); omega
      · simp only [heq, ↓reduceIte]; have := hother u heq; omega
    have hsum_le := sumNat_le_sumNat (allVec2 n) _ _ hle_bound
    rw [sumNat_add, sumNat_const, allVec2_length,
        sumNat_ind (allVec2 n) u0 (2 ^ (n - 1)) (allVec2_nodup n) (mem_allVec2 n u0)] at hsum_le
    exact hsum_le
  · have hall : ∀ u ∈ allVec2 n, card2 (fiber4 A u) ≤ 2 ^ (n - 1) := fun u _ =>
      Classical.byContradiction (fun hgt => hex ⟨u, by omega⟩)
    have hsum_le := sumNat_le_sumNat (allVec2 n) _ _ hall
    rw [sumNat_const, allVec2_length] at hsum_le
    omega

theorem half_density_flip_of_missing {n : Nat} (S : Vec2 n → Bool)
    (hcard : 2 * card2 S = 2 ^ n) {d : Vec2 n} (hmiss : ¬ InDiffSet S d) :
    ∀ x : Vec2 n, S (v2Xor x d) = !S x := by
  have himp : ∀ x, S x = true → (!S (v2Xor x d)) = true := by
    intro x hx
    cases hxd : S (v2Xor x d)
    · rfl
    · exact absurd ⟨x, hx, hxd⟩ hmiss
  have heq_card : card2 S = card2 (fun x => !S (v2Xor x d)) := by
    have hcomp := card2_add_compl (fun x => S (v2Xor x d))
    rw [card2_xor_eq] at hcomp; omega
  have hpoint : ∀ x, S x = !S (v2Xor x d) := by
    intro x
    cases hx : S x
    · cases hxd : S (v2Xor x d)
      · exfalso
        have hstrict : ∀ (l : List (Vec2 n)), x ∈ l →
            (l.filter S).length < (l.filter (fun y => !S (v2Xor y d))).length := by
          intro l hxl; induction l with
          | nil => cases hxl
          | cons a t ih =>
            simp only [List.filter_cons]
            by_cases hax : a = x
            · subst hax
              rw [hx, hxd]; simp only [Bool.not_false, ↓reduceIte, List.length_cons, Bool.false_eq_true]
              have hle : (t.filter S).length ≤ (t.filter (fun y => !S (v2Xor y d))).length := by
                clear ih hxl; induction t with
                | nil => exact Nat.le_refl 0
                | cons b bs ihb =>
                  simp only [List.filter_cons]
                  cases hb : S b
                  · cases !S (v2Xor b d) <;> simp <;> omega
                  · rw [himp b hb]; simp; omega
              omega
            · have hxt : x ∈ t := (List.mem_cons.mp hxl).resolve_left (fun h => hax h.symm)
              have iht := ih hxt
              cases ha : S a
              · cases !S (v2Xor a d) <;> simp <;> omega
              · rw [himp a ha]; simp; omega
        have hlt := hstrict (allVec2 n) (mem_allVec2 n x)
        unfold card2 at heq_card; omega
      · rfl
    · exact (himp x hx).symm
  intro x
  have h := hpoint x
  cases h1 : S x <;> cases h2 : S (v2Xor x d) <;> rw [h1, h2] at h <;> first | rfl | cases h

def IsSubgroup2 {n : Nat} (H : Vec2 n → Bool) : Prop :=
  H (v2Zero n) = true ∧ ∀ a b, H a = true → H b = true → H (v2Xor a b) = true

private def extendAvoid {n : Nat} (d0 : Vec2 n) : List (Vec2 n) → (Vec2 n → Bool) → (Vec2 n → Bool)
  | [], H => H
  | v :: vs, H =>
    let H' : Vec2 n → Bool := fun x => H x || H (v2Xor x v)
    if H' d0 = false then extendAvoid d0 vs H' else extendAvoid d0 vs H

private theorem extendAvoid_subgroup {n : Nat} (d0 : Vec2 n) :
    ∀ (vs : List (Vec2 n)) (H : Vec2 n → Bool),
      IsSubgroup2 H → H d0 = false →
      IsSubgroup2 (extendAvoid d0 vs H) ∧
      (extendAvoid d0 vs H) d0 = false ∧
      (∀ x, H x = true → (extendAvoid d0 vs H) x = true) ∧
      (∀ v ∈ vs, (extendAvoid d0 vs H) v = true ∨ (extendAvoid d0 vs H) (v2Xor d0 v) = true) := by
  intro vs
  induction vs with
  | nil =>
    intro H hH hd0
    exact ⟨hH, hd0, fun _ hx => hx, fun _ hm => nomatch hm⟩
  | cons v t ih =>
    intro H hH hd0
    unfold extendAvoid
    let H' : Vec2 n → Bool := fun x => H x || H (v2Xor x v)
    have hH'_sub : IsSubgroup2 H' := by
      refine ⟨by simp [H', hH.1], ?_⟩
      intro a b ha hb
      simp only [H', Bool.or_eq_true] at ha hb ⊢
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact Or.inl (hH.2 a b ha hb)
      · right; rw [v2Xor_assoc]; exact hH.2 a (v2Xor b v) ha hb
      · right
        have heq : v2Xor (v2Xor a b) v = v2Xor (v2Xor a v) b := by
          rw [v2Xor_assoc, v2Xor_comm b v, ← v2Xor_assoc]
        rw [heq]; exact hH.2 (v2Xor a v) b ha hb
      · left
        have heq : v2Xor a b = v2Xor (v2Xor a v) (v2Xor b v) := by
          rw [v2Xor_assoc, ← v2Xor_assoc v b v, v2Xor_comm v b, v2Xor_assoc b v v,
              v2Xor_self, v2Xor_zero_right]
        rw [heq]; exact hH.2 (v2Xor a v) (v2Xor b v) ha hb
    by_cases hcond : (H d0 || H (v2Xor d0 v)) = false
    · simp only [hcond, ↓reduceIte]
      rcases ih H' hH'_sub hcond with ⟨hsub, hnd0, hmono, hcov⟩
      refine ⟨hsub, hnd0, fun x hx => hmono x (by simp [H', hx]), ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hwt
      · left; exact hmono w (by simp [H', v2Xor_self, hH.1])
      · exact hcov w hwt
    · simp only [hcond]
      rcases ih H hH hd0 with ⟨hsub, hnd0, hmono, hcov⟩
      refine ⟨hsub, hnd0, hmono, ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hwt
      · right
        have htrue : (H d0 || H (v2Xor d0 w)) = true := by cases hv : (H d0 || H (v2Xor d0 w)) <;> simp_all
        have hdw : H (v2Xor d0 w) = true := by simp only [hd0, Bool.false_or] at htrue; exact htrue
        exact hmono (v2Xor d0 w) hdw
      · exact hcov w hwt

/-- **THEOREM 3 (HALF-DENSITY MISSING-DIFFERENCE HYPERPLANE LEMMA):** -/
theorem half_density_missing_diff_hyperplane {n : Nat} (S : Vec2 n → Bool)
    (hcard : 2 * card2 S = 2 ^ n) {d0 : Vec2 n} (hd0 : ¬ InDiffSet S d0) :
    ∃ ℓ : Vec2 n, dot2 ℓ d0 = true ∧ ∀ d : Vec2 n, ¬ InDiffSet S d → dot2 ℓ d = true := by
  let K : Vec2 n → Bool := fun k => (allVec2 n).all (fun x => S (v2Xor x k) == S x)
  have hK_iff : ∀ k, K k = true ↔ ∀ x, S (v2Xor x k) = S x := by
    intro k; simp only [K, List.all_eq_true, beq_iff_eq]
    exact ⟨fun h x => h x (mem_allVec2 n x), fun h x _ => h x⟩
  have hK_sub : IsSubgroup2 K := by
    refine ⟨(hK_iff _).mpr (fun x => by rw [v2Xor_zero_right]), ?_⟩
    intro a b ha hb
    apply (hK_iff _).mpr; intro x
    rw [← v2Xor_assoc, (hK_iff b).mp hb (v2Xor x a), (hK_iff a).mp ha x]
  have hd0_flip := half_density_flip_of_missing S hcard hd0
  have hK_d0 : K d0 = false := by
    cases h : K d0
    · rfl
    · exfalso
      have h1 := (hK_iff d0).mp h (v2Zero n)
      have h2 := hd0_flip (v2Zero n)
      cases h0 : S (v2Zero n) <;> rw [h0] at h1 h2 <;> rw [h1] at h2 <;> cases h2
  let M := extendAvoid d0 (allVec2 n) K
  have hM_all := extendAvoid_subgroup d0 (allVec2 n) K hK_sub hK_d0
  have hM_sub : IsSubgroup2 M := hM_all.1
  have hM_d0 : M d0 = false := hM_all.2.1
  have hK_le_M : ∀ x, K x = true → M x = true := hM_all.2.2.1
  have hM_cov : ∀ v ∈ allVec2 n, M v = true ∨ M (v2Xor d0 v) = true := hM_all.2.2.2
  let f : Vec2 n → Bool := fun x => !M x
  have hf_add : ∀ a b : Vec2 n, f (v2Xor a b) = xor (f a) (f b) := by
    intro a b; simp only [f]
    cases ha : M a <;> cases hb : M b
    · have ha' : M (v2Xor d0 a) = true := (hM_cov a (mem_allVec2 n a)).resolve_left (by rw [ha]; decide)
      have hb' : M (v2Xor d0 b) = true := (hM_cov b (mem_allVec2 n b)).resolve_left (by rw [hb]; decide)
      have hab : M (v2Xor a b) = true := by
        have heq : v2Xor a b = v2Xor (v2Xor d0 a) (v2Xor d0 b) := by
          rw [v2Xor_comm d0 a, v2Xor_assoc, ← v2Xor_assoc d0 d0 b, v2Xor_self, v2Xor_zero_left]
        rw [heq]; exact hM_sub.2 _ _ ha' hb'
      simp [hab]
    · cases hab : M (v2Xor a b)
      · rfl
      · exfalso
        have hma : M a = true := by
          have := hM_sub.2 (v2Xor a b) b hab hb; rwa [v2Xor_cancel_right] at this
        rw [hma] at ha; cases ha
    · cases hab : M (v2Xor a b)
      · rfl
      · exfalso
        have hmb : M b = true := by
          have := hM_sub.2 a (v2Xor a b) ha hab; rwa [v2Xor_cancel_left] at this
        rw [hmb] at hb; cases hb
    · rw [hM_sub.2 a b ha hb]; rfl
  let ℓ : Vec2 n := fun j => f (v2Basis j)
  have hf_eq_dot : ∀ x : Vec2 n, f x = dot2 ℓ x := by
    let trunc : Nat → Vec2 n → Vec2 n := fun k x i => if i.val < k then x i else false
    have htr : ∀ (k : Nat) (x : Vec2 n), f (trunc k x) = dot2Aux ℓ x k := by
      intro k; induction k with
      | zero =>
        intro x
        have h0 : trunc 0 x = v2Zero n := by funext i; simp [trunc, v2Zero]
        rw [h0]; simp only [f, hM_sub.1, dot2Aux]; rfl
      | succ k ih =>
        intro x
        unfold dot2Aux; split
        · next hkn =>
          by_cases hxk : x ⟨k, hkn⟩ = true
          · have hsplit : trunc (k + 1) x = v2Xor (trunc k x) (v2Basis ⟨k, hkn⟩) := by
              funext i; unfold trunc v2Xor v2Basis
              by_cases h1 : i.val < k
              · have hne : i ≠ ⟨k, hkn⟩ := fun h => by
                  have hv : i.val = k := congrArg Fin.val h; omega
                have h2 : i.val < k + 1 := by omega
                simp [h1, h2, hne]
              · by_cases h2 : i.val = k
                · have heq : i = ⟨k, hkn⟩ := Fin.ext h2
                  subst heq; simp [hxk]
                · have h3 : ¬ (i.val < k + 1) := by omega
                  have hne : i ≠ ⟨k, hkn⟩ := fun h => h2 (congrArg Fin.val h)
                  simp [h1, h3, hne]
            rw [hsplit, hf_add, ih x, hxk, Bool.and_true]
          · have hxf : x ⟨k, hkn⟩ = false := by cases hv : x ⟨k, hkn⟩ <;> simp_all
            have hsame : trunc (k + 1) x = trunc k x := by
              funext i; unfold trunc
              by_cases h1 : i.val < k
              · have h2 : i.val < k + 1 := by omega
                simp only [h1, h2, ↓reduceIte]
              · by_cases h2 : i.val = k
                · have heq : i = ⟨k, hkn⟩ := Fin.ext h2
                  subst heq; simp only [h1, ↓reduceIte, hxf, Nat.lt_succ_self]
                · have h3 : ¬ (i.val < k + 1) := by omega
                  simp only [h1, h3, ↓reduceIte]
            rw [hsame, ih x, hxf, Bool.and_false, Bool.xor_false]
        · next hge =>
          have hsame : trunc (k + 1) x = trunc k x := by
            funext i; unfold trunc
            have h1 : i.val < k := by omega
            have h2 : i.val < k + 1 := by omega
            simp only [h1, h2, ↓reduceIte]
          rw [hsame, ih x]
    intro x
    have hfull : trunc n x = x := by funext i; simp [trunc, i.isLt]
    have hres := htr n x
    rwa [hfull] at hres
  refine ⟨ℓ, ?_, ?_⟩
  · rw [← hf_eq_dot]; simp only [f, hM_d0]; rfl
  · intro d hd
    have hd_flip := half_density_flip_of_missing S hcard hd
    have hK_mem : K (v2Xor d d0) = true := by
      apply (hK_iff _).mpr; intro x
      rw [← v2Xor_assoc, hd0_flip (v2Xor x d), hd_flip x, Bool.not_not]
    have hM_mem : M (v2Xor d d0) = true := hK_le_M _ hK_mem
    have hdot_zero : dot2 ℓ (v2Xor d d0) = false := by rw [← hf_eq_dot]; simp only [f, hM_mem]; rfl
    have hdot_d0 : dot2 ℓ d0 = true := by rw [← hf_eq_dot]; simp only [f, hM_d0]; rfl
    rw [dot2_xor_right, hdot_d0] at hdot_zero
    cases hv : dot2 ℓ d <;> rw [hv] at hdot_zero <;> first | rfl | cases hdot_zero

/-! ============================================================================
    SECTION 4: SKEW-TOURNAMENT RANK OBSTRUCTION — SHARP BREAKDOWN FOR ALL n ≥ 4
    ============================================================================ -/

def xorSumVec {α : Type} {m : Nat} : List α → (α → Vec2 m) → Vec2 m
  | [], _ => v2Zero m
  | a :: t, f => v2Xor (f a) (xorSumVec t f)

def xorSumBool {α : Type} : List α → (α → Bool) → Bool
  | [], _ => false
  | a :: t, f => xor (f a) (xorSumBool t f)

theorem xorSumVec_congr {α : Type} {m : Nat} (l : List α) (f g : α → Vec2 m)
    (h : ∀ x ∈ l, f x = g x) : xorSumVec l f = xorSumVec l g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [xorSumVec, h a (by simp), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem xorSumBool_congr {α : Type} (l : List α) (f g : α → Bool)
    (h : ∀ x ∈ l, f x = g x) : xorSumBool l f = xorSumBool l g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [xorSumBool, h a (by simp), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem xorSumVec_xor {α : Type} {m : Nat} (l : List α) (f g : α → Vec2 m) :
    xorSumVec l (fun a => v2Xor (f a) (g a)) = v2Xor (xorSumVec l f) (xorSumVec l g) := by
  induction l with
  | nil => simp [xorSumVec, v2Xor_zero_left]
  | cons a t ih =>
    simp only [xorSumVec, ih]
    funext i; unfold v2Xor
    generalize f a i = x1; generalize g a i = x2
    generalize xorSumVec t f i = y1; generalize xorSumVec t g i = y2
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl

theorem xorSumBool_xor {α : Type} (l : List α) (f g : α → Bool) :
    xorSumBool l (fun a => xor (f a) (g a)) = xor (xorSumBool l f) (xorSumBool l g) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [xorSumBool, ih]
    generalize f a = x1; generalize g a = x2
    generalize xorSumBool t f = y1; generalize xorSumBool t g = y2
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl

theorem xorSumBool_and_left {α : Type} (l : List α) (b : Bool) (f : α → Bool) :
    (b && xorSumBool l f) = xorSumBool l (fun x => b && f x) := by
  induction l with
  | nil => cases b <;> rfl
  | cons a t ih =>
    simp only [xorSumBool, ← ih]
    cases b <;> cases f a <;> cases xorSumBool t f <;> rfl

theorem xorSumBool_comm {α β : Type} (l1 : List α) (l2 : List β) (g : α → β → Bool) :
    xorSumBool l1 (fun x => xorSumBool l2 (fun y => g x y)) =
    xorSumBool l2 (fun y => xorSumBool l1 (fun x => g x y)) := by
  induction l1 with
  | nil =>
    simp only [xorSumBool]
    induction l2 with
    | nil => rfl
    | cons b bs ihb => simp only [xorSumBool, Bool.false_xor]; exact ihb
  | cons a t ih => simp only [xorSumBool, ih, ← xorSumBool_xor]

theorem dot2_xorSumVec {α : Type} {m : Nat} (v : Vec2 m) (l : List α) (f : α → Vec2 m) :
    dot2 v (xorSumVec l f) = xorSumBool l (fun a => dot2 v (f a)) := by
  induction l with
  | nil => simp [xorSumVec, xorSumBool, dot2_comm v, dot2_zero_left]
  | cons a t ih => simp only [xorSumVec, xorSumBool, dot2_xor_right, ih]

theorem xorSumBool_single {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (v : α) (hv : v ∈ l) (f : α → Bool) (hzero : ∀ a ∈ l, a ≠ v → f a = false) :
    xorSumBool l f = f v := by
  induction l with
  | nil => cases hv
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [xorSumBool]
    by_cases hav : a = v
    · subst hav
      have ht0 : xorSumBool t f = false := by
        have haux : ∀ xs : List α, (∀ x ∈ xs, f x = false) → xorSumBool xs f = false := by
          intro xs hxs; induction xs with
          | nil => rfl
          | cons b bs ihb =>
            simp only [xorSumBool, hxs b (by simp), ihb (fun x hx => hxs x (List.mem_cons_of_mem b hx))]; rfl
        exact haux t (fun x hx => hzero x (List.mem_cons_of_mem a hx) (fun h => hnd.1 (h ▸ hx)))
      rw [ht0, Bool.xor_false]
    · have hvt : v ∈ t := (List.mem_cons.mp hv).resolve_left (fun h => hav h.symm)
      rw [hzero a (by simp) hav, Bool.false_xor]
      exact ih hnd.2 hvt (fun x hx hne => hzero x (List.mem_cons_of_mem a hx) hne)

/-- Canonical list of `Fin m` built recursively (length `m`, nodup, complete). -/
def finList : (m : Nat) → List (Fin m)
  | 0 => []
  | m + 1 => ⟨0, Nat.zero_lt_succ m⟩ :: (finList m).map (fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem mem_finList : ∀ (m : Nat) (i : Fin m), i ∈ finList m
  | 0, i => Fin.elim0 i
  | m + 1, ⟨0, _⟩ => by simp [finList]
  | m + 1, ⟨k + 1, hk⟩ => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨k, by omega⟩, mem_finList m _, rfl⟩)

theorem finList_nodup : ∀ m : Nat, (finList m).Nodup
  | 0 => List.nodup_nil
  | m + 1 => by
    unfold finList
    rw [List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj (fun a b h => Fin.ext (by
      have hv : a.val + 1 = b.val + 1 := congrArg Fin.val h; omega)) (finList_nodup m)⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨a, _, ha⟩
    have hv : a.val + 1 = 0 := congrArg Fin.val ha
    omega

theorem nodup_getElem_inj {α : Type} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i]'hi = l[j]'hj → i = j
  | [], _, _, _, hi, _, _ => by cases hi
  | a :: t, hnd, 0, 0, _, _, _ => rfl
  | a :: t, hnd, 0, j + 1, _, hj, heq => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    have hm : a ∈ t := by rw [heq]; exact List.getElem_mem (by simp at hj; omega)
    exact absurd hm hnd.1
  | a :: t, hnd, i + 1, 0, hi, _, heq => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    have hm : a ∈ t := by rw [← heq]; exact List.getElem_mem (by simp at hi; omega)
    exact absurd hm hnd.1
  | a :: t, hnd, i + 1, j + 1, hi, hj, heq => by
    rw [List.nodup_cons] at hnd
    have ih := nodup_getElem_inj hnd.2 (i := i) (j := j) (by simp at hi; omega) (by simp at hj; omega) heq
    omega

theorem dot2Aux_succ_lt {n : Nat} (a b : Vec2 n) (k : Nat) (hk : k < n) :
    dot2Aux a b (k + 1) = xor (dot2Aux a b k) (a ⟨k, hk⟩ && b ⟨k, hk⟩) := by
  change (if h : k < n then xor (dot2Aux a b k) (a ⟨k, h⟩ && b ⟨k, h⟩) else dot2Aux a b k) = _
  simp only [hk, ↓reduceDIte]

theorem xorSumBool_finList_eq_dot2 {m : Nat} (a b : Vec2 m) :
    xorSumBool (finList m) (fun i => a i && b i) = dot2 a b := by
  revert a b
  induction m with
  | zero => intro a b; rfl
  | succ m' ih =>
    intro a b
    have hshift : ∀ (j : Nat) (hj : j ≤ m'),
        dot2Aux a b (j + 1) = xor (a ⟨0, Nat.zero_lt_succ m'⟩ && b ⟨0, Nat.zero_lt_succ m'⟩)
          (dot2Aux (fun i : Fin m' => a ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
                   (fun i : Fin m' => b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) j) := by
      intro j; induction j with
      | zero =>
        intro _
        rw [dot2Aux_succ_lt a b 0 (Nat.zero_lt_succ m')]
        simp only [dot2Aux, Bool.false_xor, Bool.xor_false]
      | succ j' ihj =>
        intro hj
        have hj1 : j' + 1 < m' + 1 := by omega
        have hj2 : j' < m' := by omega
        rw [dot2Aux_succ_lt a b (j' + 1) hj1,
            dot2Aux_succ_lt (fun i : Fin m' => a ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
                            (fun i : Fin m' => b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) j' hj2,
            ihj (by omega)]
        generalize (a ⟨0, Nat.zero_lt_succ m'⟩ && b ⟨0, Nat.zero_lt_succ m'⟩) = x0
        generalize dot2Aux (fun i : Fin m' => a ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
          (fun i : Fin m' => b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) j' = y0
        generalize (a ⟨j' + 1, hj1⟩ && b ⟨j' + 1, hj1⟩) = z0
        cases x0 <;> cases y0 <;> cases z0 <;> rfl
    have hmap_xor : ∀ {α β : Type} (l : List α) (f : α → β) (g : β → Bool),
        xorSumBool (l.map f) g = xorSumBool l (fun x => g (f x)) := by
      intro α β l f g; induction l with
      | nil => rfl
      | cons x xs ihx => simp only [List.map_cons, xorSumBool, ihx]
    unfold dot2
    rw [hshift m' (Nat.le_refl m')]
    simp only [finList, xorSumBool, hmap_xor]
    rw [ih]
    rfl

def concatVec2 {n : Nat} (a b : Vec2 n) : Vec2 (2 * n) :=
  fun i => if h : i.val < n then a ⟨i.val, h⟩ else b ⟨i.val - n, by omega⟩

theorem concatVec2_inj {n : Nat} {a1 a2 b1 b2 : Vec2 n}
    (h : concatVec2 a1 b1 = concatVec2 a2 b2) : a1 = a2 ∧ b1 = b2 := by
  constructor
  · funext i
    have hi := congrFun h ⟨i.val, by omega⟩
    simpa [concatVec2, i.isLt] using hi
  · funext i
    have hi := congrFun h ⟨i.val + n, by omega⟩
    have hnot : ¬ (i.val + n < n) := by omega
    have hsub : i.val + n - n = i.val := by omega
    simp only [concatVec2, hnot, ↓reduceDIte] at hi
    exact (congrArg b1 (Fin.ext hsub)).symm.trans (hi.trans (congrArg b2 (Fin.ext hsub)))

/-- **THEOREM 4 (EXACT SHARP THRESHOLD OF THE UNIVERSAL CEILING — STRICT BREAKDOWN FOR ALL n ≥ 4):** -/
theorem r4_z4_ceiling_sharp_breakdown_ge4 (n : Nat) (hn : 4 ≤ n)
    (A : Vec4 n → Bool) (hA : Proper4APFree4 n A) :
    card4 A < 2 ^ (2 * n - 1) + 2 ^ (n - 1) := by
  have hle := r4_z4_universal_upper_bound n (by omega) A hA
  exact Classical.byContradiction (fun hnotlt => by
    have heq : card4 A = 2 ^ (2 * n - 1) + 2 ^ (n - 1) := by omega
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      have h1 : 2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (2 ^ ·) (by omega)
      rw [h1, Nat.pow_succ]; omega
    have h2n : 2 ^ (2 * n - 1) = 2 ^ n * 2 ^ (n - 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hex_u0 : ∃ u0 : Vec2 n, 2 ^ (n - 1) < card2 (fiber4 A u0) :=
      Classical.byContradiction (fun hno => by
        have hall : ∀ u ∈ allVec2 n, card2 (fiber4 A u) ≤ 2 ^ (n - 1) := fun u _ =>
          Classical.byContradiction (fun hgt => hno ⟨u, by omega⟩)
        have hsum := sumNat_le_sumNat (allVec2 n) _ _ hall
        rw [sumNat_const, allVec2_length, ← card4_eq_sum_fibers] at hsum
        have hpos : 0 < 2 ^ (n - 1) := Nat.pow_pos (by omega)
        omega)
    rcases hex_u0 with ⟨u0, hu0_gt⟩
    have hu0_full_diff : ∀ d, InDiffSet (fiber4 A u0) d :=
      inDiffSet_of_gt_half (fiber4 A u0) (by omega)
    have hother_le : ∀ u : Vec2 n, u ≠ u0 → card2 (fiber4 A u) ≤ 2 ^ (n - 1) := fun u hne =>
      Classical.byContradiction (fun hgt =>
        hne (at_most_one_full_diff_fiber A hA (inDiffSet_of_gt_half (fiber4 A u) (by omega)) hu0_full_diff))
    have hcap_u0 : card2 (fiber4 A u0) ≤ 2 ^ n := by
      have := card2_add_compl (fiber4 A u0); omega
    have hother_eq : ∀ u : Vec2 n, u ≠ u0 → 2 * card2 (fiber4 A u) = 2 ^ n := fun u hne =>
      Classical.byContradiction (fun hneq => by
        have hle_u := hother_le u hne
        have hlt_u : card2 (fiber4 A u) + 1 ≤ 2 ^ (n - 1) := by omega
        let g : Vec2 n → Nat := fun v =>
          if v = u0 then 2 ^ n else if v = u then 2 ^ (n - 1) - 1 else 2 ^ (n - 1)
        have hle_g : ∀ v ∈ allVec2 n, card2 (fiber4 A v) ≤ g v := by
          intro v _; simp only [g]
          by_cases h1 : v = u0
          · subst h1; simp only [↓reduceIte]; exact hcap_u0
          · simp only [h1, ↓reduceIte]
            by_cases h2 : v = u
            · subst h2; simp only [↓reduceIte]; omega
            · simp only [h2, ↓reduceIte]; exact hother_le v h1
        have hsum_g := sumNat_le_sumNat (allVec2 n) _ g hle_g
        rw [← card4_eq_sum_fibers] at hsum_g
        have hcomp_add : ∀ v ∈ allVec2 n,
            g v + (if v = u then 1 else 0) = 2 ^ (n - 1) + (if v = u0 then 2 ^ (n - 1) else 0) := by
          intro v _; simp only [g]
          by_cases h1 : v = u0
          · subst h1; have hne' : v ≠ u := Ne.symm hne; simp only [↓reduceIte, hne']; omega
          · simp only [h1, ↓reduceIte]
            by_cases h2 : v = u
            · subst h2; simp only [↓reduceIte]
              have hpos : 1 ≤ 2 ^ (n - 1) := Nat.pow_pos (by omega); omega
            · simp only [h2, ↓reduceIte]
        have hLHS := sumNat_congr (allVec2 n) _ _ hcomp_add
        rw [sumNat_add, sumNat_add,
            sumNat_ind (allVec2 n) u 1 (allVec2_nodup n) (mem_allVec2 n u),
            sumNat_ind (allVec2 n) u0 (2 ^ (n - 1)) (allVec2_nodup n) (mem_allVec2 n u0),
            sumNat_const, allVec2_length] at hLHS
        omega)
    have hdisj := (z4_proper4APFree_iff_fiber_disjoint n A).mp hA
    have hℓ_ex : ∀ s : Vec2 n, s ≠ v2Zero n →
        ∃ ℓ : Vec2 n, dot2 ℓ s = true ∧
          ∀ d : Vec2 n, ¬ InDiffSet (fiber4 A (v2Xor s u0)) d → dot2 ℓ d = true := by
      intro s hs
      have hne : v2Xor s u0 ≠ u0 := by
        intro heq_u; apply hs
        have := congrArg (fun v => v2Xor v u0) heq_u
        rwa [v2Xor_cancel_right, v2Xor_self] at this
      have hmiss_s : ¬ InDiffSet (fiber4 A (v2Xor s u0)) s := by
        intro hin
        have hxor : v2Xor (v2Xor s u0) u0 = s := v2Xor_cancel_right s u0
        exact hdisj (v2Xor s u0) u0 hne ⟨hxor.symm ▸ hin, hu0_full_diff _⟩
      exact half_density_missing_diff_hyperplane (fiber4 A (v2Xor s u0)) (hother_eq _ hne) hmiss_s
    let ℓ : Vec2 n → Vec2 n := fun s =>
      if h : s = v2Zero n then v2Zero n else Classical.choose (hℓ_ex s h)
    have hℓ_diag : ∀ s : Vec2 n, s ≠ v2Zero n → dot2 (ℓ s) s = true := by
      intro s hs; simp only [ℓ, hs, ↓reduceDIte]; exact (Classical.choose_spec (hℓ_ex s hs)).1
    have hℓ_miss : ∀ s : Vec2 n, s ≠ v2Zero n →
        ∀ d, ¬ InDiffSet (fiber4 A (v2Xor s u0)) d → dot2 (ℓ s) d = true := by
      intro s hs; simp only [ℓ, hs, ↓reduceDIte]; exact (Classical.choose_spec (hℓ_ex s hs)).2
    have hno2cyc : ∀ s t : Vec2 n, s ≠ v2Zero n → t ≠ v2Zero n → s ≠ t →
        dot2 (ℓ s) t = false ∨ dot2 (ℓ t) s = false := by
      intro s t hs ht hst
      have hne : v2Xor s u0 ≠ v2Xor t u0 := by
        intro heq_u; apply hst
        have := congrArg (fun v => v2Xor v u0) heq_u
        rwa [v2Xor_cancel_right, v2Xor_cancel_right] at this
      have hxor : v2Xor (v2Xor s u0) (v2Xor t u0) = v2Xor s t := by
        rw [v2Xor_assoc, ← v2Xor_assoc u0 t u0, v2Xor_comm u0 t, v2Xor_assoc t u0 u0,
            v2Xor_self, v2Xor_zero_right]
      have hnotboth := hdisj (v2Xor s u0) (v2Xor t u0) hne
      rw [hxor] at hnotboth
      by_cases hms : InDiffSet (fiber4 A (v2Xor s u0)) (v2Xor s t)
      · right
        have hmt : ¬ InDiffSet (fiber4 A (v2Xor t u0)) (v2Xor s t) := fun h => hnotboth ⟨hms, h⟩
        have hd := hℓ_miss t ht (v2Xor s t) hmt
        rw [dot2_xor_right, hℓ_diag t ht] at hd
        cases hv : dot2 (ℓ t) s <;> simp_all
      · left
        have hd := hℓ_miss s hs (v2Xor s t) hms
        rw [dot2_xor_right, hℓ_diag s hs] at hd
        cases hv : dot2 (ℓ s) t <;> simp_all
    let nz : List (Vec2 n) := (allVec2 n).filter (fun s => decide (s ≠ v2Zero n))
    have hnz_nd : nz.Nodup := (allVec2_nodup n).filter _
    have hnz_mem : ∀ s : Vec2 n, s ∈ nz ↔ s ≠ v2Zero n := by
      intro s; simp [nz, mem_allVec2]
    have hnz_len : nz.length = 2 ^ n - 1 := by
      have h0 : (allVec2 n).filter (fun s => !decide (s ≠ v2Zero n)) = [v2Zero n] := by
        have hnd := (allVec2_nodup n).filter (fun s => !decide (s ≠ v2Zero n))
        have hperm := nodup_perm_of_iff _ [v2Zero n] hnd (by simp) (by intro x; simp [mem_allVec2])
        exact List.perm_singleton.mp hperm
      have hadd := card2_add_compl (fun s : Vec2 n => decide (s ≠ v2Zero n))
      unfold card2 at hadd
      have hlen1 : ((allVec2 n).filter (fun s => !decide (s ≠ v2Zero n))).length = 1 := by rw [h0]; rfl
      change nz.length + ((allVec2 n).filter (fun s => !decide (s ≠ v2Zero n))).length = 2 ^ n at hadd
      omega
    have houtdeg : ∀ s ∈ nz,
        sumNat nz (fun t => if t ≠ s ∧ dot2 (ℓ s) t = true then 1 else 0) = 2 ^ (n - 1) - 1 := by
      intro s hs
      have hs0 : s ≠ v2Zero n := (hnz_mem s).mp hs
      have hℓ0 : ℓ s ≠ v2Zero n := by
        intro hz; have hd := hℓ_diag s hs0; rw [hz, dot2_zero_left] at hd; cases hd
      have hhyp := card2_hyperplane (ℓ s) hℓ0
      have hsum_all : sumNat (allVec2 n) (fun t => if dot2 (ℓ s) t = true then 1 else 0) = 2 ^ (n - 1) := by
        have hgen : ∀ l : List (Vec2 n),
            sumNat l (fun t => if dot2 (ℓ s) t = true then 1 else 0) = (l.filter (fun t => dot2 (ℓ s) t)).length := by
          intro l; induction l with
          | nil => rfl
          | cons a t ih => simp only [sumNat, List.filter_cons]; cases dot2 (ℓ s) a <;> simp <;> omega
        rw [hgen]; unfold card2 at hhyp; omega
      have h1 : sumNat (allVec2 n) (fun t => if dot2 (ℓ s) t = true then 1 else 0) =
          sumNat (allVec2 n) (fun t => (if t ≠ v2Zero n ∧ t ≠ s ∧ dot2 (ℓ s) t = true then 1 else 0) +
            (if t = s then 1 else 0)) := by
        apply sumNat_congr; intro t _
        by_cases ht0 : t = v2Zero n
        · subst ht0; rw [dot2_comm, dot2_zero_left]; simp [Ne.symm hs0]
        · by_cases hts : t = s
          · subst hts; rw [hℓ_diag t hs0]; simp
          · simp [ht0, hts]
      have hfilt : ∀ (l : List (Vec2 n)),
          sumNat l (fun t => if t ≠ v2Zero n ∧ t ≠ s ∧ dot2 (ℓ s) t = true then 1 else 0) =
          sumNat (l.filter (fun t => decide (t ≠ v2Zero n))) (fun t => if t ≠ s ∧ dot2 (ℓ s) t = true then 1 else 0) := by
        intro l; induction l with
        | nil => rfl
        | cons a t iht =>
          simp only [sumNat, List.filter_cons]
          by_cases ha : a ≠ v2Zero n <;> simp [ha, iht, sumNat]
      rw [h1, sumNat_add, sumNat_ind (allVec2 n) s 1 (allVec2_nodup n) (mem_allVec2 n s), hfilt] at hsum_all
      change sumNat nz (fun t => if t ≠ s ∧ dot2 (ℓ s) t = true then 1 else 0) + 1 = 2 ^ (n - 1) at hsum_all
      omega
    have htourn : ∀ s t : Vec2 n, s ≠ v2Zero n → t ≠ v2Zero n → s ≠ t →
        xor (dot2 (ℓ s) t) (dot2 (ℓ t) s) = true := by
      intro s0 t0 hs0 ht0 hst0
      cases h1 : dot2 (ℓ s0) t0 <;> cases h2 : dot2 (ℓ t0) s0
      · exfalso
        let f : Vec2 n → Vec2 n → Nat := fun s t =>
          (if t ≠ s ∧ dot2 (ℓ s) t = true then 1 else 0) +
          (if t ≠ s ∧ dot2 (ℓ t) s = true then 1 else 0)
        have hf_le : ∀ s ∈ nz, ∀ t ∈ nz, f s t ≤ if t ≠ s then 1 else 0 := by
          intro s hs t ht; simp only [f]
          by_cases hne : t ≠ s
          · have h1 : (if t ≠ s then 1 else 0) = 1 := by simp [hne]
            rw [h1]
            rcases hno2cyc s t ((hnz_mem s).mp hs) ((hnz_mem t).mp ht) (Ne.symm hne) with ha | hb
            · rw [ha]; cases dot2 (ℓ t) s <;> simp [hne]
            · rw [hb]; cases dot2 (ℓ s) t <;> simp [hne]
          · simp [hne]
        have hsum_f : sumNat nz (fun s => sumNat nz (fun t => f s t)) =
            2 * (nz.length * (2 ^ (n - 1) - 1)) := by
          have h1s : sumNat nz (fun s => sumNat nz (fun t => f s t)) =
              sumNat nz (fun s => sumNat nz (fun t => if t ≠ s ∧ dot2 (ℓ s) t = true then 1 else 0)) +
              sumNat nz (fun s => sumNat nz (fun t => if t ≠ s ∧ dot2 (ℓ t) s = true then 1 else 0)) := by
            rw [← sumNat_add]
            exact sumNat_congr nz _ _ (fun s _ => sumNat_add nz _ _)
          rw [h1s]
          have hA1 : sumNat nz (fun s => sumNat nz (fun t => if t ≠ s ∧ dot2 (ℓ s) t = true then 1 else 0)) =
              nz.length * (2 ^ (n - 1) - 1) := by
            rw [sumNat_congr nz _ (fun _ => 2 ^ (n - 1) - 1) (fun s hs => houtdeg s hs), sumNat_const]
          have hA2 : sumNat nz (fun s => sumNat nz (fun t => if t ≠ s ∧ dot2 (ℓ t) s = true then 1 else 0)) =
              nz.length * (2 ^ (n - 1) - 1) := by
            rw [sumNat_comm]
            have hsym : ∀ t ∈ nz, sumNat nz (fun s => if t ≠ s ∧ dot2 (ℓ t) s = true then 1 else 0) =
                2 ^ (n - 1) - 1 := by
              intro t ht
              rw [sumNat_congr nz _ (fun s => if s ≠ t ∧ dot2 (ℓ t) s = true then 1 else 0)
                (fun s _ => by by_cases h : s = t <;> simp [h, Ne.symm])]
              exact houtdeg t ht
            rw [sumNat_congr nz _ (fun _ => 2 ^ (n - 1) - 1) hsym, sumNat_const]
          rw [hA1, hA2]; omega
        have hstrict_row : sumNat nz (fun t => f s0 t) < sumNat nz (fun t => if t ≠ s0 then 1 else 0) := by
          have hgen : ∀ (l : List (Vec2 n)), t0 ∈ l → (∀ t ∈ l, f s0 t ≤ if t ≠ s0 then 1 else 0) →
              sumNat l (fun t => f s0 t) < sumNat l (fun t => if t ≠ s0 then 1 else 0) := by
            intro l ht0m hle'; induction l with
            | nil => cases ht0m
            | cons a t iht =>
              simp only [sumNat]
              by_cases ha : a = t0
              · subst ha
                have hzero_f : f s0 a = 0 := by simp [f, h1, h2]
                have hone : (if a ≠ s0 then 1 else 0) = 1 := by simp [Ne.symm hst0]
                have hrest := sumNat_le_sumNat t (fun x => f s0 x) (fun x => if x ≠ s0 then 1 else 0)
                  (fun x hx => hle' x (List.mem_cons_of_mem a hx))
                omega
              · have hle_a := hle' a (by simp)
                have iht' := iht ((List.mem_cons.mp ht0m).resolve_left (fun h => ha h.symm))
                  (fun x hx => hle' x (List.mem_cons_of_mem a hx))
                omega
          exact hgen nz ((hnz_mem t0).mpr ht0) (fun t ht => hf_le s0 ((hnz_mem s0).mpr hs0) t ht)
        have hstrict_all : sumNat nz (fun s => sumNat nz (fun t => f s t)) <
            sumNat nz (fun s => sumNat nz (fun t => if t ≠ s then 1 else 0)) := by
          have hgen : ∀ (l : List (Vec2 n)), s0 ∈ l →
              (∀ s ∈ l, sumNat nz (fun t => f s t) ≤ sumNat nz (fun t => if t ≠ s then 1 else 0)) →
              sumNat l (fun s => sumNat nz (fun t => f s t)) <
              sumNat l (fun s => sumNat nz (fun t => if t ≠ s then 1 else 0)) := by
            intro l hs0m hle'; induction l with
            | nil => cases hs0m
            | cons a t iht =>
              simp only [sumNat]
              by_cases ha : a = s0
              · subst ha
                have hrest := sumNat_le_sumNat t (fun s => sumNat nz (fun x => f s x))
                  (fun s => sumNat nz (fun x => if x ≠ s then 1 else 0))
                  (fun s hs => hle' s (List.mem_cons_of_mem a hs))
                omega
              · have hle_a := hle' a (by simp)
                have iht' := iht ((List.mem_cons.mp hs0m).resolve_left (fun h => ha h.symm))
                  (fun s hs => hle' s (List.mem_cons_of_mem a hs))
                omega
          exact hgen nz ((hnz_mem s0).mpr hs0) (fun s hs => sumNat_le_sumNat nz _ _ (fun t ht => hf_le s hs t ht))
        have hrhs : sumNat nz (fun s => sumNat nz (fun t => if t ≠ s then 1 else 0)) =
            nz.length * (nz.length - 1) := by
          have hrow : ∀ s ∈ nz, sumNat nz (fun t => if t ≠ s then 1 else 0) = nz.length - 1 := by
            intro s hs
            have hgen : ∀ (l : List (Vec2 n)), l.Nodup → s ∈ l →
                sumNat l (fun t => if t ≠ s then 1 else 0) = l.length - 1 := by
              intro l hnd hms; induction l with
              | nil => cases hms
              | cons a t iht =>
                rw [List.nodup_cons] at hnd; simp only [sumNat, List.length_cons]
                by_cases ha : a = s
                · subst ha
                  have hz0 : (if a ≠ a then 1 else 0) = 0 := by simp
                  rw [hz0]
                  have hall1 : ∀ xs : List (Vec2 n), a ∉ xs →
                      sumNat xs (fun x => if x ≠ a then 1 else 0) = xs.length := by
                    intro xs hna; induction xs with
                    | nil => rfl
                    | cons b bs ihb =>
                      have hne' : b ≠ a := fun h => hna (h ▸ by simp)
                      have h1b : (if b ≠ a then 1 else 0) = 1 := by simp [hne']
                      simp only [sumNat, h1b, List.length_cons]
                      rw [ihb (fun hm => hna (List.mem_cons_of_mem b hm))]; omega
                  rw [hall1 t hnd.1]; omega
                · have h1a : (if a ≠ s then 1 else 0) = 1 := by simp [ha]
                  rw [h1a, iht hnd.2 ((List.mem_cons.mp hms).resolve_left (fun h => ha h.symm))]
                  have hpos : 1 ≤ t.length := List.length_pos_of_mem ((List.mem_cons.mp hms).resolve_left (fun h => ha h.symm))
                  omega
            exact hgen nz hnz_nd hs
          rw [sumNat_congr nz _ (fun _ => nz.length - 1) hrow, sumNat_const]
        rw [hsum_f, hrhs] at hstrict_all
        have hnz_sub : nz.length - 1 = 2 * (2 ^ (n - 1) - 1) := by
          have hpos : 1 ≤ 2 ^ (n - 1) := Nat.pow_pos (by omega); omega
        rw [hnz_sub] at hstrict_all
        have hmul_eq : 2 * (nz.length * (2 ^ (n - 1) - 1)) = nz.length * (2 * (2 ^ (n - 1) - 1)) := by grind
        omega
      · rfl
      · rfl
      · exfalso; rcases hno2cyc s0 t0 hs0 ht0 hst0 with hf | hf <;> simp_all
    -- Step 5: Explicit injection from `Vec2 (nz.length - 1)` into `Vec2 (2 * n)`!
    -- Put the parity bit at index 0 (`finList (k + 1) = 0 :: map succ (finList k)` makes even-weight 1-line!).
    have hN_ge : 2 ≤ nz.length := by
      have : 2 ^ 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
      omega
    let k := nz.length - 1
    have hk_eq : k = 2 ^ n - 2 := by omega
    have hlen_k : k + 1 = nz.length := by omega
    let idxNZ : Fin (k + 1) → Vec2 n := fun j => nz[j.val]'(by omega)
    have hidxNZ_inj : ∀ j1 j2 : Fin (k + 1), idxNZ j1 = idxNZ j2 → j1 = j2 := by
      intro j1 j2 heq_v
      exact Fin.ext (nodup_getElem_inj hnz_nd (by omega) (by omega) heq_v)
    have hidxNZ_nz : ∀ j : Fin (k + 1), idxNZ j ≠ v2Zero n :=
      fun j => (hnz_mem _).mp (List.getElem_mem (by omega))
    let parityBit : Vec2 k → Bool := fun b => xorSumBool (finList k) b
    let mkCoeff : Vec2 k → Fin (k + 1) → Bool := fun b j =>
      if h : j.val = 0 then parityBit b else b ⟨j.val - 1, by omega⟩
    let phi : Vec2 k → Vec2 (2 * n) := fun b =>
      concatVec2
        (xorSumVec (finList (k + 1)) (fun j => if mkCoeff b j then idxNZ j else v2Zero n))
        (xorSumVec (finList (k + 1)) (fun j => if mkCoeff b j then ℓ (idxNZ j) else v2Zero n))
    have hphi_inj : ∀ b1 b2 : Vec2 k, phi b1 = phi b2 → b1 = b2 := by
      intro b1 b2 heq_p
      rcases concatVec2_inj heq_p with ⟨hU, hL⟩
      let c : Fin (k + 1) → Bool := fun j => xor (mkCoeff b1 j) (mkCoeff b2 j)
      have hite_xor : ∀ (p q : Bool) (w : Vec2 n),
          (if xor p q then w else v2Zero n) =
          v2Xor (if p then w else v2Zero n) (if q then w else v2Zero n) := by
        intro p q w; cases p <;> cases q <;> simp [v2Xor_zero_left, v2Xor_zero_right, v2Xor_self]
      have hU0 : xorSumVec (finList (k + 1)) (fun j => if c j then idxNZ j else v2Zero n) = v2Zero n := by
        rw [xorSumVec_congr _ _ _ (fun j _ => hite_xor (mkCoeff b1 j) (mkCoeff b2 j) (idxNZ j)),
            xorSumVec_xor, hU, v2Xor_self]
      have hL0 : xorSumVec (finList (k + 1)) (fun j => if c j then ℓ (idxNZ j) else v2Zero n) = v2Zero n := by
        rw [xorSumVec_congr _ _ _ (fun j _ => hite_xor (mkCoeff b1 j) (mkCoeff b2 j) (ℓ (idxNZ j))),
            xorSumVec_xor, hL, v2Xor_self]
      have hmap_xor : ∀ {α β : Type} (l : List α) (f : α → β) (g : β → Bool),
          xorSumBool (l.map f) g = xorSumBool l (fun x => g (f x)) := by
        intro α β l f g; induction l with
        | nil => rfl
        | cons x xs ihx => simp only [List.map_cons, xorSumBool, ihx]
      have heven_one : ∀ b : Vec2 k, xorSumBool (finList (k + 1)) (mkCoeff b) = false := by
        intro b
        simp only [finList, xorSumBool, hmap_xor]
        have h0 : mkCoeff b ⟨0, Nat.zero_lt_succ k⟩ = parityBit b := rfl
        have htl : (fun i : Fin k => mkCoeff b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = b := by
          funext i; simp [mkCoeff]
        rw [h0, htl]; unfold parityBit; cases xorSumBool (finList k) b <;> rfl
      have heven_c : xorSumBool (finList (k + 1)) c = false := by
        simp only [c, xorSumBool_xor, heven_one b1, heven_one b2]; rfl
      have hc_zero : ∀ j0 : Fin (k + 1), c j0 = false := by
        intro j0
        let v := idxNZ j0
        have hv_nz : v ≠ v2Zero n := hidxNZ_nz j0
        have hdotU : dot2 (ℓ v) (xorSumVec (finList (k + 1)) (fun j => if c j then idxNZ j else v2Zero n)) = false := by
          rw [hU0, dot2_comm, dot2_zero_left]
        have hdotL : dot2 v (xorSumVec (finList (k + 1)) (fun j => if c j then ℓ (idxNZ j) else v2Zero n)) = false := by
          rw [hL0, dot2_comm, dot2_zero_left]
        rw [dot2_xorSumVec] at hdotU hdotL
        have hcomb : xorSumBool (finList (k + 1))
            (fun j => xor (dot2 (ℓ v) (if c j then idxNZ j else v2Zero n))
                          (dot2 v (if c j then ℓ (idxNZ j) else v2Zero n))) = false := by
          rw [xorSumBool_xor, hdotU, hdotL]; rfl
        have hterm : ∀ j ∈ finList (k + 1),
            xor (dot2 (ℓ v) (if c j then idxNZ j else v2Zero n))
                (dot2 v (if c j then ℓ (idxNZ j) else v2Zero n)) =
            xor (c j) (if j = j0 then c j0 else false) := by
          intro j _
          by_cases hjj : j = j0
          · subst hjj; simp only [↓reduceIte, Bool.xor_self]
            cases hc : c j
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [dot2_comm (ℓ v), dot2_zero_left, dot2_comm v, dot2_zero_left]; rfl
            · simp only [↓reduceIte]
              change xor (dot2 (ℓ v) v) (dot2 v (ℓ v)) = false
              rw [dot2_comm v (ℓ v), Bool.xor_self]
          · simp only [hjj, ↓reduceIte, Bool.xor_false]
            have hne_val : idxNZ j ≠ v := fun heq_v => hjj (hidxNZ_inj j j0 heq_v)
            cases hc : c j
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [dot2_comm (ℓ v), dot2_zero_left, dot2_comm v, dot2_zero_left]; rfl
            · simp only [↓reduceIte]
              rw [dot2_comm v (ℓ (idxNZ j))]
              exact htourn v (idxNZ j) hv_nz (hidxNZ_nz j) (Ne.symm hne_val)
        rw [xorSumBool_congr _ _ _ hterm, xorSumBool_xor, heven_c, Bool.false_xor] at hcomb
        have hsing := xorSumBool_single (finList (k + 1)) (finList_nodup _) j0 (mem_finList _ j0)
          (fun j => if j = j0 then c j0 else false) (fun a _ hne => by simp only [hne, ↓reduceIte])
        rw [hsing] at hcomb
        simpa using hcomb
      funext i
      have hci := hc_zero ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      simp only [c, mkCoeff] at hci
      have hne0 : ¬ (i.val + 1 = 0) := by omega
      simp only [hne0, ↓reduceDIte] at hci
      have hsub : i.val + 1 - 1 = i.val := by omega
      have hfi : (⟨i.val + 1 - 1, by omega⟩ : Fin k) = i := Fin.ext hsub
      rw [hfi] at hci
      cases h1 : b1 i <;> cases h2 : b2 i <;> rw [h1, h2] at hci <;> first | rfl | cases hci
    have hle_pow : 2 ^ k ≤ 2 ^ (2 * n) := by
      have h1 := nodup_length_le_of_subset ((allVec2 k).map phi) (allVec2 (2 * n))
        (nodup_map_of_inj hphi_inj (allVec2_nodup k)) (fun _ _ => mem_allVec2 (2 * n) _)
      rw [List.length_map, allVec2_length, allVec2_length] at h1
      exact h1
    have hle_exp : 2 ^ n - 2 ≤ 2 * n := hk_eq ▸ nat_le_of_two_pow_le hle_pow
    have hgt : ∀ m : Nat, 4 ≤ m → 2 * m < 2 ^ m - 2 := by
      intro m hm; induction m with
      | zero => omega
      | succ m' ih =>
        by_cases hm4 : m' < 4
        · have : m' = 3 := by omega
          subst this; decide
        · have ih' := ih (by omega)
          rw [Nat.pow_succ]; omega
    have hbad := hgt n hn
    omega)

/-! ============================================================================
    SECTION 5: UNIVERSAL QUADRATIC CAP ON HALF-DENSITY FIBERS (ALL n ≥ 1)
    ============================================================================ -/

def pairToIdx {m : Nat} (i j : Fin m) : Fin (m * m) :=
  ⟨i.val * m + j.val, by
    have h1 : i.val + 1 ≤ m := i.isLt
    have h2 : (i.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m h1
    have h3 : i.val * m + m = (i.val + 1) * m := by grind
    omega⟩

def snocVec2 {n : Nat} (v : Vec2 n) (b : Bool) : Vec2 (n + 1) :=
  fun i => if h : i.val < n then v ⟨i.val, h⟩ else b

theorem dot2_snocVec2 {n : Nat} (a b : Vec2 n) (ba bb : Bool) :
    dot2 (snocVec2 a ba) (snocVec2 b bb) = xor (dot2 a b) (ba && bb) := by
  have hlt : n < n + 1 := Nat.lt_succ_self n
  unfold dot2
  rw [dot2Aux_succ_lt (snocVec2 a ba) (snocVec2 b bb) n hlt]
  have hlast : snocVec2 a ba ⟨n, hlt⟩ = ba := by simp [snocVec2]
  have hlast2 : snocVec2 b bb ⟨n, hlt⟩ = bb := by simp [snocVec2]
  rw [hlast, hlast2]
  congr 1
  have haux : ∀ k, k ≤ n → dot2Aux (snocVec2 a ba) (snocVec2 b bb) k = dot2Aux a b k := by
    intro k hk; induction k with
    | zero => rfl
    | succ k' ih =>
      have h1 : k' < n := by omega
      have h2 : k' < n + 1 := by omega
      rw [dot2Aux_succ_lt _ _ k' h2, dot2Aux_succ_lt _ _ k' h1, ih (by omega)]
      simp [snocVec2, h1]
  exact haux n (Nat.le_refl n)

/-- **THEOREM 5 (UNIVERSAL QUADRATIC CAP ON HALF-DENSITY FIBERS — ALL n ≥ 1):** -/
theorem r4_z4_half_density_fibers_quadratic_cap (n : Nat) (hn : 1 ≤ n)
    (A : Vec4 n → Bool) (hA : Proper4APFree4 n A) :
    ((allVec2 n).filter (fun u => decide (2 ^ (n - 1) ≤ card2 (fiber4 A u)))).length ≤
    (n + 1) * (n + 1) + 1 := by
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have h1 : 2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (2 ^ ·) (by omega)
    rw [h1, Nat.pow_succ]; omega
  have hdisj := (z4_proper4APFree_iff_fiber_disjoint n A).mp hA
  let H := (allVec2 n).filter (fun u => decide (2 ^ (n - 1) ≤ card2 (fiber4 A u)))
  let isFullDiff : Vec2 n → Bool := fun u =>
    (allVec2 n).all (fun d => (allVec2 n).any (fun x => fiber4 A u x && fiber4 A u (v2Xor x d)))
  have hFull_iff : ∀ u, isFullDiff u = true ↔ ∀ d, InDiffSet (fiber4 A u) d := by
    intro u
    simp only [isFullDiff, List.all_eq_true, List.any_eq_true, Bool.and_eq_true]
    constructor
    · intro h d; rcases h d (mem_allVec2 n d) with ⟨x, _, hx1, hx2⟩; exact ⟨x, hx1, hx2⟩
    · intro h d _; rcases h d with ⟨x, hx1, hx2⟩; exact ⟨x, mem_allVec2 n x, hx1, hx2⟩
  let Hfull := H.filter isFullDiff
  let Hstar := H.filter (fun u => !isFullDiff u)
  have hH_split : H.length = Hfull.length + Hstar.length := by
    have hgen : ∀ (l : List (Vec2 n)),
        (l.filter isFullDiff).length + (l.filter (fun u => !isFullDiff u)).length = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih => simp only [List.filter_cons, List.length_cons]; cases isFullDiff a <;> simp <;> omega
    exact (hgen H).symm
  have hHfull_le : Hfull.length ≤ 1 := by
    have hnd : Hfull.Nodup := ((allVec2_nodup n).filter _).filter _
    cases hf : Hfull with
    | nil => simp
    | cons a t =>
      cases t with
      | nil => simp
      | cons b rest =>
        exfalso
        rw [hf] at hnd
        have hne : a ≠ b := by rw [List.nodup_cons] at hnd; exact fun h => hnd.1 (h ▸ by simp)
        have ha := (hFull_iff a).mp (List.mem_filter.mp (hf ▸ List.mem_cons_self)).2
        have hb := (hFull_iff b).mp (List.mem_filter.mp (hf ▸ List.mem_cons_of_mem a List.mem_cons_self)).2
        exact hne (at_most_one_full_diff_fiber A hA ha hb)
  have hHstar_ex : ∀ u ∈ Hstar,
      ∃ ℓ : Vec2 n, ∀ d : Vec2 n, ¬ InDiffSet (fiber4 A u) d → dot2 ℓ d = true := by
    intro u hu
    have huH : u ∈ H := (List.mem_filter.mp hu).1
    have hge : 2 ^ (n - 1) ≤ card2 (fiber4 A u) := of_decide_eq_true (List.mem_filter.mp huH).2
    have hnotfull : ¬ ∀ d, InDiffSet (fiber4 A u) d := by
      intro hall
      have htf := (hFull_iff u).mpr hall
      have hnf := (List.mem_filter.mp hu).2
      rw [htf] at hnf; cases hnf
    have hle : card2 (fiber4 A u) ≤ 2 ^ (n - 1) :=
      Classical.byContradiction (fun hgt => hnotfull (inDiffSet_of_gt_half (fiber4 A u) (by omega)))
    have hcard : 2 * card2 (fiber4 A u) = 2 ^ n := by omega
    have hex_miss : ∃ d0 : Vec2 n, ¬ InDiffSet (fiber4 A u) d0 :=
      Classical.byContradiction (fun hall => hnotfull (fun d =>
        Classical.byContradiction (fun hnd => hall ⟨d, hnd⟩)))
    rcases hex_miss with ⟨d0, hd0⟩
    rcases half_density_missing_diff_hyperplane (fiber4 A u) hcard hd0 with ⟨ℓ, _, hℓ⟩
    exact ⟨ℓ, hℓ⟩
  let getL : Vec2 n → Vec2 n := fun u =>
    if h : u ∈ Hstar then Classical.choose (hHstar_ex u h) else v2Zero n
  let pVec : Vec2 n → Vec2 (n + 1) := fun u => snocVec2 (getL u) (!dot2 (getL u) u)
  let qVec : Vec2 n → Vec2 (n + 1) := fun u => snocVec2 u true
  have hbio : ∀ u ∈ Hstar, ∀ v ∈ Hstar,
      (dot2 (pVec u) (qVec v) && dot2 (pVec v) (qVec u)) = decide (u = v) := by
    intro u hu v hv
    by_cases huv : u = v
    · subst huv
      rw [decide_eq_true rfl]
      simp only [pVec, qVec, dot2_snocVec2, Bool.and_true]
      cases dot2 (getL u) u <;> rfl
    · rw [decide_eq_false huv]
      have hnotboth := hdisj u v huv
      have hlu : ∀ d, ¬ InDiffSet (fiber4 A u) d → dot2 (getL u) d = true := by
        simp only [getL, hu, ↓reduceDIte]; exact Classical.choose_spec (hHstar_ex u hu)
      have hlv : ∀ d, ¬ InDiffSet (fiber4 A v) d → dot2 (getL v) d = true := by
        simp only [getL, hv, ↓reduceDIte]; exact Classical.choose_spec (hHstar_ex v hv)
      by_cases hmu : InDiffSet (fiber4 A u) (v2Xor u v)
      · have hmv : ¬ InDiffSet (fiber4 A v) (v2Xor u v) := fun h => hnotboth ⟨hmu, h⟩
        have hdot := hlv (v2Xor u v) hmv
        rw [dot2_xor_right] at hdot
        have hpq : dot2 (pVec v) (qVec u) = false := by
          simp only [pVec, qVec, dot2_snocVec2, Bool.and_true]
          cases h1 : dot2 (getL v) u <;> cases h2 : dot2 (getL v) v <;> simp_all
        rw [hpq, Bool.and_false]
      · have hdot := hlu (v2Xor u v) hmu
        rw [dot2_xor_right] at hdot
        have hpq : dot2 (pVec u) (qVec v) = false := by
          simp only [pVec, qVec, dot2_snocVec2, Bool.and_true]
          cases h1 : dot2 (getL u) u <;> cases h2 : dot2 (getL u) v <;> simp_all
        rw [hpq, Bool.false_and]
  let m := n + 1
  let psi : Vec2 Hstar.length → Vec2 (m * m) := fun c idx =>
    let i : Fin m := ⟨idx.val / m, Nat.div_lt_of_lt_mul idx.isLt⟩
    let j : Fin m := ⟨idx.val % m, Nat.mod_lt _ (by omega)⟩
    xorSumBool (finList Hstar.length) (fun k => c k && pVec (Hstar[k]) i && qVec (Hstar[k]) j)
  have hHstar_nd : Hstar.Nodup := ((allVec2_nodup n).filter _).filter _
  have hpsi_inj : ∀ c1 c2 : Vec2 Hstar.length, psi c1 = psi c2 → c1 = c2 := by
    intro c1 c2 heq
    let d : Vec2 Hstar.length := fun k => xor (c1 k) (c2 k)
    have hzero_mat : ∀ (i j : Fin m),
        xorSumBool (finList Hstar.length) (fun k => d k && pVec (Hstar[k]) i && qVec (Hstar[k]) j) = false := by
      intro i j
      have hidx := congrFun heq (pairToIdx i j)
      have hdiv : (i.val * m + j.val) / m = i.val := by
        have h1 : j.val / m = 0 := Nat.div_eq_of_lt j.isLt
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), h1]; omega
      have hmod : (i.val * m + j.val) % m = j.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      have hfi : (⟨(pairToIdx i j).val / m, Nat.div_lt_of_lt_mul (pairToIdx i j).isLt⟩ : Fin m) = i :=
        Fin.ext hdiv
      have hfj : (⟨(pairToIdx i j).val % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j :=
        Fin.ext hmod
      simp only [psi, hfi, hfj] at hidx
      have hpt : ∀ k ∈ finList Hstar.length,
          (d k && pVec (Hstar[k]) i && qVec (Hstar[k]) j) =
          xor (c1 k && pVec (Hstar[k]) i && qVec (Hstar[k]) j)
              (c2 k && pVec (Hstar[k]) i && qVec (Hstar[k]) j) := by
        intro k _; simp only [d]
        cases c1 k <;> cases c2 k <;> cases pVec (Hstar[k]) i <;> cases qVec (Hstar[k]) j <;> rfl
      rw [xorSumBool_congr _ _ _ hpt, xorSumBool_xor, hidx, Bool.xor_self]
    have hd_zero : ∀ k0 : Fin Hstar.length, d k0 = false := by
      intro k0
      let v := Hstar[k0]
      have hv_mem : v ∈ Hstar := List.getElem_mem k0.isLt
      have htr0 : xorSumBool (finList m) (fun i =>
          xorSumBool (finList m) (fun j =>
            (qVec v i && pVec v j) &&
            xorSumBool (finList Hstar.length) (fun k => d k && pVec (Hstar[k]) i && qVec (Hstar[k]) j))) = false := by
        have hzero_list : ∀ {α : Type} (l : List α) (f : α → Bool),
            (∀ x ∈ l, f x = false) → xorSumBool l f = false := by
          intro α l f hf; induction l with
          | nil => rfl
          | cons a t iht => simp only [xorSumBool, hf a (by simp), iht (fun x hx => hf x (List.mem_cons_of_mem a hx))]; rfl
        apply hzero_list; intro i _
        apply hzero_list; intro j _
        rw [hzero_mat i j, Bool.and_false]
      have hstep1 : xorSumBool (finList m) (fun i =>
          xorSumBool (finList m) (fun j =>
            (qVec v i && pVec v j) &&
            xorSumBool (finList Hstar.length) (fun k => d k && pVec (Hstar[k]) i && qVec (Hstar[k]) j))) =
          xorSumBool (finList Hstar.length) (fun k =>
            d k && (dot2 (pVec (Hstar[k])) (qVec v) && dot2 (pVec v) (qVec (Hstar[k])))) := by
        rw [xorSumBool_congr (finList m) _ _ (fun i _ =>
          xorSumBool_congr (finList m) _ _ (fun j _ => xorSumBool_and_left _ _ _))]
        rw [xorSumBool_congr (finList m) _ _ (fun i _ => xorSumBool_comm (finList m) (finList Hstar.length) _)]
        rw [xorSumBool_comm (finList m) (finList Hstar.length) _]
        apply xorSumBool_congr; intro k _
        have hfactor : ∀ i j : Fin m,
            ((qVec v i && pVec v j) && (d k && pVec (Hstar[k]) i && qVec (Hstar[k]) j)) =
            ((d k && (pVec (Hstar[k]) i && qVec v i)) && (pVec v j && qVec (Hstar[k]) j)) := by
          intro i j
          cases qVec v i <;> cases pVec v j <;> cases d k <;> cases pVec (Hstar[k]) i <;> cases qVec (Hstar[k]) j <;> rfl
        rw [xorSumBool_congr (finList m) _ _ (fun i _ => xorSumBool_congr (finList m) _ _ (fun j _ => hfactor i j))]
        rw [xorSumBool_congr (finList m) _ _ (fun i _ => (xorSumBool_and_left (finList m) _ _).symm)]
        rw [xorSumBool_finList_eq_dot2 (pVec v) (qVec (Hstar[k]))]
        have hpull : ∀ i ∈ finList m,
            ((d k && (pVec (Hstar[k]) i && qVec v i)) && dot2 (pVec v) (qVec (Hstar[k]))) =
            ((d k && dot2 (pVec v) (qVec (Hstar[k]))) && (pVec (Hstar[k]) i && qVec v i)) := by
          intro i _; cases d k <;> cases pVec (Hstar[k]) i <;> cases qVec v i <;> cases dot2 (pVec v) (qVec (Hstar[k])) <;> rfl
        rw [xorSumBool_congr (finList m) _ _ hpull, ← xorSumBool_and_left, xorSumBool_finList_eq_dot2 (pVec (Hstar[k])) (qVec v)]
        cases d k <;> cases dot2 (pVec (Hstar[k])) (qVec v) <;> cases dot2 (pVec v) (qVec (Hstar[k])) <;> rfl
      rw [hstep1] at htr0
      have hsing := xorSumBool_single (finList Hstar.length) (finList_nodup _) k0 (mem_finList _ k0)
        (fun k => d k && (dot2 (pVec (Hstar[k])) (qVec v) && dot2 (pVec v) (qVec (Hstar[k]))))
        (fun k _ hne => by
          have hk_mem : Hstar[k] ∈ Hstar := List.getElem_mem k.isLt
          have hne_val : Hstar[k] ≠ v := fun heq_v =>
            hne (Fin.ext (nodup_getElem_inj hHstar_nd k.isLt k0.isLt heq_v))
          rw [hbio _ hk_mem v hv_mem, decide_eq_false hne_val, Bool.and_false])
      rw [hsing, hbio v hv_mem v hv_mem, decide_eq_true rfl, Bool.and_true] at htr0
      exact htr0
    funext k
    have hdk := hd_zero k
    simp only [d] at hdk
    cases h1 : c1 k <;> cases h2 : c2 k <;> simp_all
  have hle_pow : 2 ^ Hstar.length ≤ 2 ^ (m * m) := by
    have h1 := nodup_length_le_of_subset ((allVec2 Hstar.length).map psi) (allVec2 (m * m))
      (nodup_map_of_inj hpsi_inj (allVec2_nodup Hstar.length)) (fun _ _ => mem_allVec2 (m * m) _)
    rw [List.length_map, allVec2_length, allVec2_length] at h1
    exact h1
  have hHstar_le : Hstar.length ≤ m * m := nat_le_of_two_pow_le hle_pow
  change H.length ≤ m * m + 1
  omega

/-- Corollary (`r4_z4_strict_subhalf_ge8`): For EVERY `n ≥ 8`, `|A| < 2^(2n - 1)`! -/
theorem r4_z4_strict_subhalf_ge8 (n : Nat) (hn : 8 ≤ n)
    (A : Vec4 n → Bool) (hA : Proper4APFree4 n A) :
    card4 A < 2 ^ (2 * n - 1) := by
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have h1 : 2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (2 ^ ·) (by omega)
    rw [h1, Nat.pow_succ]; omega
  have h2n : 2 ^ (2 * n - 1) = 2 ^ n * 2 ^ (n - 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hcap_half := r4_z4_half_density_fibers_quadratic_cap n (by omega) A hA
  let H := (allVec2 n).filter (fun u => decide (2 ^ (n - 1) ≤ card2 (fiber4 A u)))
  let L := (allVec2 n).filter (fun u => !decide (2 ^ (n - 1) ≤ card2 (fiber4 A u)))
  have hHL : H.length + L.length = 2 ^ n := by
    have h := card2_add_compl (fun u : Vec2 n => decide (2 ^ (n - 1) ≤ card2 (fiber4 A u)))
    unfold card2 at h; exact h
  have hsplit : ∀ (xs : List (Vec2 n)) (p : Vec2 n → Bool) (f : Vec2 n → Nat),
      sumNat xs f = sumNat (xs.filter p) f + sumNat (xs.filter (fun u => !p u)) f := by
    intro xs p f; induction xs with
    | nil => rfl
    | cons a t iht => simp only [sumNat, List.filter_cons]; cases p a <;> simp [sumNat] <;> omega
  rw [card4_eq_sum_fibers, h2n, hsplit (allVec2 n) (fun u => decide (2 ^ (n - 1) ≤ card2 (fiber4 A u)))]
  have hL_le : sumNat L (fun u => card2 (fiber4 A u)) ≤ L.length * (2 ^ (n - 1) - 1) := by
    have h1 := sumNat_le_sumNat L (fun u => card2 (fiber4 A u)) (fun _ => 2 ^ (n - 1) - 1) (by
      intro u hu
      have hnt := (List.mem_filter.mp hu).2
      have hlt : ¬ (2 ^ (n - 1) ≤ card2 (fiber4 A u)) := by
        intro hge; rw [decide_eq_true hge] at hnt; cases hnt
      omega)
    rwa [sumNat_const] at h1
  have hH_le : sumNat H (fun u => card2 (fiber4 A u)) ≤ H.length * 2 ^ (n - 1) + 2 ^ (n - 1) := by
    by_cases hex : ∃ u0 ∈ H, 2 ^ (n - 1) < card2 (fiber4 A u0)
    · rcases hex with ⟨u0, hu0H, hu0_gt⟩
      have hu0_full := inDiffSet_of_gt_half (fiber4 A u0) (by omega)
      have hbound : ∀ u ∈ H, card2 (fiber4 A u) ≤ 2 ^ (n - 1) + if u = u0 then 2 ^ (n - 1) else 0 := by
        intro u _
        by_cases heq : u = u0
        · subst heq; simp only [↓reduceIte]; have := card2_add_compl (fiber4 A u); omega
        · simp only [heq, ↓reduceIte]
          exact Classical.byContradiction (fun hgt =>
            heq (at_most_one_full_diff_fiber A hA (inDiffSet_of_gt_half (fiber4 A u) (by omega)) hu0_full))
      have h1 := sumNat_le_sumNat H _ _ hbound
      rw [sumNat_add, sumNat_const,
          sumNat_ind H u0 (2 ^ (n - 1)) ((allVec2_nodup n).filter _) hu0H] at h1
      exact h1
    · have h1 := sumNat_le_sumNat H (fun u => card2 (fiber4 A u)) (fun _ => 2 ^ (n - 1)) (fun u hu =>
        Classical.byContradiction (fun hgt => hex ⟨u, hu, by omega⟩))
      rw [sumNat_const] at h1; omega
  have hquad_lt : ∀ m : Nat, 8 ≤ m → (m + 1) * (m + 1) + 1 < 2 ^ (m - 1) := by
    intro m hm; induction m with
    | zero => omega
    | succ m' ih =>
      by_cases hm8 : m' < 8
      · have : m' = 7 := by omega
        subst this; decide
      · have ih' := ih (by omega)
        have h1 : m' + 1 - 1 = (m' - 1) + 1 := by omega
        rw [h1, Nat.pow_succ]
        have hmul : 4 * (m' + 1) ≤ (m' + 1) * (m' + 1) := Nat.mul_le_mul_right (m' + 1) (by omega)
        have hstep : (m' + 1 + 1) * (m' + 1 + 1) + 1 ≤ 2 * ((m' + 1) * (m' + 1) + 1) := by grind
        omega
  have hH_lt : H.length < 2 ^ (n - 1) := Nat.lt_of_le_of_lt hcap_half (hquad_lt n hn)
  have hL_gt : 2 ^ (n - 1) < L.length := by omega
  have hpos : 1 ≤ 2 ^ (n - 1) := Nat.pow_pos (by omega)
  have hL_mul : L.length * (2 ^ (n - 1) - 1) + L.length = L.length * 2 ^ (n - 1) := by
    have h1 : L.length * (2 ^ (n - 1) - 1) + L.length * 1 = L.length * ((2 ^ (n - 1) - 1) + 1) :=
      (Nat.mul_add L.length (2 ^ (n - 1) - 1) 1).symm
    have h2 : (2 ^ (n - 1) - 1) + 1 = 2 ^ (n - 1) := by omega
    rw [h2, Nat.mul_one] at h1; exact h1
  have hsum_mul : H.length * 2 ^ (n - 1) + L.length * 2 ^ (n - 1) = 2 ^ n * 2 ^ (n - 1) := by
    rw [← Nat.add_mul, hHL]
  change sumNat H (fun u => card2 (fiber4 A u)) + sumNat L (fun u => card2 (fiber4 A u)) < 2 ^ n * 2 ^ (n - 1)
  omega

/-! ============================================================================
    SECTION 6: EXACT VALUES n = 1, 2, 3 (3, 10, 36), 128-PT WITNESS AT n = 4,
               AND SUPERMULTIPLICATIVITY r_4((Z/4Z)^(4k)) ≥ 128^k
    ============================================================================ -/

def witnessZ4_1 : Vec4 1 → Bool := fun z => z 0 != 3

theorem r4_z4_1_exact :
    Proper4APFree4 1 witnessZ4_1 ∧ card4 witnessZ4_1 = 3 ∧
    (∀ A : Vec4 1 → Bool, Proper4APFree4 1 A → card4 A ≤ 3) := by
  refine ⟨?_, by decide, fun A hA => r4_z4_universal_upper_bound 1 (by omega) A hA⟩
  intro x d h2d h0 h1 h2
  have hd0 : d 0 + d 0 ≠ 0 := fun hz => h2d (by funext i; match i with | ⟨0, _⟩ => exact hz)
  simp only [witnessZ4_1, v4Add] at h0 h1 h2 ⊢
  generalize x 0 = a at h0 h1 h2 ⊢; generalize d 0 = b at hd0 h1 h2 ⊢
  revert a b hd0 h0 h1 h2; decide

def lMap2 (u : Vec2 2) : Vec2 2 :=
  match u 0, u 1 with
  | false, false => v2Zero 2
  | true,  false => fun i => match i.val with | 0 => true  | _ => false
  | false, true  => fun i => match i.val with | 0 => true  | _ => true
  | true,  true  => fun i => match i.val with | 0 => false | _ => true

def witnessZ4_2 : Vec4 2 → Bool := fun z =>
  let u := parity4 z; let x := quot4 z
  (u 0 == false && u 1 == false) || !dot2 (lMap2 u) x

theorem r4_z4_2_exact :
    Proper4APFree4 2 witnessZ4_2 ∧ card4 witnessZ4_2 = 10 ∧
    (∀ A : Vec4 2 → Bool, Proper4APFree4 2 A → card4 A ≤ 10) := by
  refine ⟨?_, by decide, fun A hA => r4_z4_universal_upper_bound 2 (by omega) A hA⟩
  apply (z4_proper4APFree_iff_fiber_disjoint 2 witnessZ4_2).mpr
  intro u w huw ⟨⟨a, ha1, ha2⟩, ⟨b, hb1, hb2⟩⟩
  have hcheck : ∀ (u0 u1 w0 w1 a0 a1 b0 b1 : Bool),
      (u0 ≠ w0 ∨ u1 ≠ w1) →
      let u : Vec2 2 := fun i => if i.val = 0 then u0 else u1
      let w : Vec2 2 := fun i => if i.val = 0 then w0 else w1
      let a : Vec2 2 := fun i => if i.val = 0 then a0 else a1
      let b : Vec2 2 := fun i => if i.val = 0 then b0 else b1
      ¬(fiber4 witnessZ4_2 u a = true ∧ fiber4 witnessZ4_2 u (v2Xor a (v2Xor u w)) = true ∧
        fiber4 witnessZ4_2 w b = true ∧ fiber4 witnessZ4_2 w (v2Xor b (v2Xor u w)) = true) := by
    decide
  have hne2 : u 0 ≠ w 0 ∨ u 1 ≠ w 1 :=
    Classical.byContradiction (fun h => huw (by
      funext i; match i with
      | ⟨0, _⟩ => exact Classical.byContradiction (fun h0 => h (Or.inl h0))
      | ⟨1, _⟩ => exact Classical.byContradiction (fun h1 => h (Or.inr h1))))
  have hu_eq : u = fun i => if i.val = 0 then u 0 else u 1 := by funext i; match i with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl
  have hw_eq : w = fun i => if i.val = 0 then w 0 else w 1 := by funext i; match i with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl
  have ha_eq : a = fun i => if i.val = 0 then a 0 else a 1 := by funext i; match i with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl
  have hb_eq : b = fun i => if i.val = 0 then b 0 else b 1 := by funext i; match i with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl
  rw [hu_eq] at ha1 ha2 hb2
  rw [hw_eq] at ha2 hb1 hb2
  rw [ha_eq] at ha1 ha2
  rw [hb_eq] at hb1 hb2
  exact hcheck (u 0) (u 1) (w 0) (w 1) (a 0) (a 1) (b 0) (b 1) hne2 ⟨ha1, ha2, hb1, hb2⟩

def bits3 (b0 b1 b2 : Bool) : Vec2 3 :=
  fun i => match i.val with | 0 => b0 | 1 => b1 | _ => b2

def lMap3 (u : Vec2 3) : Vec2 3 :=
  match u 0, u 1, u 2 with
  | false, false, false => bits3 false false false
  | true,  false, false => bits3 true  false false
  | false, true,  false => bits3 true  true  false
  | true,  true,  false => bits3 false true  true
  | false, false, true  => bits3 true  true  true
  | true,  false, true  => bits3 false false true
  | false, true,  true  => bits3 true  false true
  | true,  true,  true  => bits3 false true  false

def witnessZ4_3 : Vec4 3 → Bool := fun z =>
  let u := parity4 z; let x := quot4 z
  (u 0 == false && u 1 == false && u 2 == false) || !dot2 (lMap3 u) x

theorem hyperplane_fiber_diff_zero {n : Nat} (ℓ d : Vec2 n)
    (h : InDiffSet (fun x => !dot2 ℓ x) d) : dot2 ℓ d = false := by
  rcases h with ⟨x, hx1, hx2⟩
  dsimp only at hx1 hx2
  rw [dot2_xor_right] at hx2
  cases h1 : dot2 ℓ x <;> cases h2 : dot2 ℓ d <;> rw [h1] at hx1 hx2 <;> rw [h2] at hx2 <;> simp at hx1 hx2 ⊢

/-- **THEOREM 6 (EXACT DETERMINATION OF r_4((Z/4Z)^3) = 36):** -/
theorem r4_z4_3_exact :
    Proper4APFree4 3 witnessZ4_3 ∧ card4 witnessZ4_3 = 36 ∧
    (∀ A : Vec4 3 → Bool, Proper4APFree4 3 A → card4 A ≤ 36) := by
  refine ⟨?_, by decide, fun A hA => r4_z4_universal_upper_bound 3 (by omega) A hA⟩
  apply (z4_proper4APFree_iff_fiber_disjoint 3 witnessZ4_3).mpr
  have hpair : ∀ (u0 u1 u2 w0 w1 w2 : Bool),
      (u0 ≠ w0 ∨ u1 ≠ w1 ∨ u2 ≠ w2) →
      let u := bits3 u0 u1 u2
      let w := bits3 w0 w1 w2
      let d := v2Xor u w
      ((u0 || u1 || u2) = true ∧ dot2 (lMap3 u) d = true) ∨
      ((w0 || w1 || w2) = true ∧ dot2 (lMap3 w) d = true) := by decide
  intro u w huw ⟨hu_diff, hw_diff⟩
  have hne : u 0 ≠ w 0 ∨ u 1 ≠ w 1 ∨ u 2 ≠ w 2 :=
    Classical.byContradiction (fun h => huw (by
      funext i; match i with
      | ⟨0, _⟩ => exact Classical.byContradiction (fun h0 => h (Or.inl h0))
      | ⟨1, _⟩ => exact Classical.byContradiction (fun h1 => h (Or.inr (Or.inl h1)))
      | ⟨2, _⟩ => exact Classical.byContradiction (fun h2 => h (Or.inr (Or.inr h2)))))
  have hu_eq : u = bits3 (u 0) (u 1) (u 2) := by
    funext i; match i with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl
  have hw_eq : w = bits3 (w 0) (w 1) (w 2) := by
    funext i; match i with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl
  rcases hpair (u 0) (u 1) (u 2) (w 0) (w 1) (w 2) hne with ⟨hu_nz, hdot⟩ | ⟨hw_nz, hdot⟩
  · have hfib : fiber4 witnessZ4_3 u = fun x => !dot2 (lMap3 u) x := by
      funext x; unfold fiber4 witnessZ4_3
      rw [parity4_fromPair4, quot4_fromPair4]
      cases h0 : u 0 <;> cases h1 : u 1 <;> cases h2 : u 2 <;> simp [h0, h1, h2] at hu_nz ⊢
    rw [hfib] at hu_diff
    have hz := hyperplane_fiber_diff_zero (lMap3 u) (v2Xor u w) hu_diff
    rw [← hu_eq, ← hw_eq] at hdot
    rw [hz] at hdot; cases hdot
  · have hfib : fiber4 witnessZ4_3 w = fun x => !dot2 (lMap3 w) x := by
      funext x; unfold fiber4 witnessZ4_3
      rw [parity4_fromPair4, quot4_fromPair4]
      cases h0 : w 0 <;> cases h1 : w 1 <;> cases h2 : w 2 <;> simp [h0, h1, h2] at hw_nz ⊢
    rw [hfib] at hw_diff
    have hz := hyperplane_fiber_diff_zero (lMap3 w) (v2Xor u w) hw_diff
    rw [← hu_eq, ← hw_eq] at hdot
    rw [hz] at hdot; cases hdot

def bits4 (b0 b1 b2 b3 : Bool) : Vec2 4 :=
  fun i => match i.val with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3

def lMap4 (u : Vec2 4) : Vec2 4 :=
  let l3 := lMap3 (bits3 (u 1) (u 2) (u 3))
  bits4 true (l3 0) (l3 1) (l3 2)

def witnessZ4_4_128 : Vec4 4 → Bool := fun z =>
  !dot2 (lMap4 (parity4 z)) (quot4 z)

/-- **THEOREM 7 (EXACT 128-POINT HALF-DENSITY WITNESS IN `(Z/4Z)^4`, PINNING `128 ≤ r_4 ≤ 135`):** -/
theorem r4_z4_4_ge_128 :
    Proper4APFree4 4 witnessZ4_4_128 ∧ card4 witnessZ4_4_128 = 128 ∧
    (∀ A : Vec4 4 → Bool, Proper4APFree4 4 A → card4 A ≤ 135) := by
  refine ⟨?_, ?_, fun A hA => by have := r4_z4_ceiling_sharp_breakdown_ge4 4 (by omega) A hA; omega⟩
  · apply (z4_proper4APFree_iff_fiber_disjoint 4 witnessZ4_4_128).mpr
    have hpair : ∀ (u0 u1 u2 u3 w0 w1 w2 w3 : Bool),
        (u0 ≠ w0 ∨ u1 ≠ w1 ∨ u2 ≠ w2 ∨ u3 ≠ w3) →
        let u := bits4 u0 u1 u2 u3
        let w := bits4 w0 w1 w2 w3
        let d := v2Xor u w
        dot2 (lMap4 u) d = true ∨ dot2 (lMap4 w) d = true := by decide
    intro u w huw ⟨hu_diff, hw_diff⟩
    have hne : u 0 ≠ w 0 ∨ u 1 ≠ w 1 ∨ u 2 ≠ w 2 ∨ u 3 ≠ w 3 :=
      Classical.byContradiction (fun h => huw (by
        funext i; match i with
        | ⟨0, _⟩ => exact Classical.byContradiction (fun h0 => h (Or.inl h0))
        | ⟨1, _⟩ => exact Classical.byContradiction (fun h1 => h (Or.inr (Or.inl h1)))
        | ⟨2, _⟩ => exact Classical.byContradiction (fun h2 => h (Or.inr (Or.inr (Or.inl h2))))
        | ⟨3, _⟩ => exact Classical.byContradiction (fun h3 => h (Or.inr (Or.inr (Or.inr h3))))))
    have hu_eq : u = bits4 (u 0) (u 1) (u 2) (u 3) := by
      funext i; match i with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl
    have hw_eq : w = bits4 (w 0) (w 1) (w 2) (w 3) := by
      funext i; match i with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl
    have hfib : ∀ v : Vec2 4, fiber4 witnessZ4_4_128 v = fun x => !dot2 (lMap4 v) x := by
      intro v; funext x; unfold fiber4 witnessZ4_4_128; rw [parity4_fromPair4, quot4_fromPair4]
    rcases hpair (u 0) (u 1) (u 2) (u 3) (w 0) (w 1) (w 2) (w 3) hne with hdot | hdot
    · rw [hfib u] at hu_diff
      have hz := hyperplane_fiber_diff_zero (lMap4 u) (v2Xor u w) hu_diff
      rw [← hu_eq, ← hw_eq] at hdot; rw [hz] at hdot; cases hdot
    · rw [hfib w] at hw_diff
      have hz := hyperplane_fiber_diff_zero (lMap4 w) (v2Xor u w) hw_diff
      rw [← hu_eq, ← hw_eq] at hdot; rw [hz] at hdot; cases hdot
  · rw [card4_eq_sum_fibers]
    have hrow : ∀ u : Vec2 4, card2 (fiber4 witnessZ4_4_128 u) = 8 := by
      intro u
      have hfib : fiber4 witnessZ4_4_128 u = fun x => !dot2 (lMap4 u) x := by
        funext x; unfold fiber4 witnessZ4_4_128; rw [parity4_fromPair4, quot4_fromPair4]
      rw [hfib]
      have hnz : lMap4 u ≠ v2Zero 4 := by
        intro hz
        have h0 := congrFun hz ⟨0, by omega⟩
        simp [lMap4, bits4, v2Zero] at h0
      have hhyp := card2_hyperplane (lMap4 u) hnz
      have hcomp := card2_add_compl (fun x => dot2 (lMap4 u) x)
      omega
    have hcongr : ∀ (l : List (Vec2 4)), sumNat l (fun u => card2 (fiber4 witnessZ4_4_128 u)) = l.length * 8 := by
      intro l; induction l with
      | nil => rfl
      | cons a t iht => simp only [sumNat, hrow a, iht, List.length_cons]; omega
    rw [hcongr, allVec2_length]

def prodSet4 {n m : Nat} (A : Vec4 n → Bool) (B : Vec4 m → Bool) : Vec4 (n + m) → Bool :=
  fun z => A (fun i => z ⟨i.val, by omega⟩) && B (fun j => z ⟨n + j.val, by omega⟩)

/-- **THEOREM 8 (SUPERMULTIPLICATIVITY OF PROPER-4-AP-FREE SETS IN `(Z/4Z)^n`):** -/
theorem z4_supermultiplicative {n m : Nat} (A : Vec4 n → Bool) (B : Vec4 m → Bool)
    (hA : Proper4APFree4 n A) (hB : Proper4APFree4 m B) :
    Proper4APFree4 (n + m) (prodSet4 A B) ∧ card4 (prodSet4 A B) = card4 A * card4 B := by
  constructor
  · intro x d h2d h0 h1 h2
    simp only [prodSet4, Bool.and_eq_true] at h0 h1 h2
    let xL : Vec4 n := fun i => x ⟨i.val, by omega⟩
    let dL : Vec4 n := fun i => d ⟨i.val, by omega⟩
    let xR : Vec4 m := fun j => x ⟨n + j.val, by omega⟩
    let dR : Vec4 m := fun j => d ⟨n + j.val, by omega⟩
    by_cases hL : v4Add dL dL ≠ v4Zero n
    · have hf := hA xL dL hL h0.1 h1.1 h2.1
      simp only [prodSet4]
      rw [show A (fun i => v4Add x (v4Add d (v4Add d d)) ⟨i.val, by omega⟩) = false from hf]
      rfl
    · have hR : v4Add dR dR ≠ v4Zero m := by
        intro hR0; apply h2d; funext k
        by_cases hk : k.val < n
        · have hL0 : v4Add dL dL = v4Zero n := Classical.byContradiction hL
          have := congrFun hL0 ⟨k.val, hk⟩; simpa [v4Add, v4Zero, dL] using this
        · have := congrFun hR0 ⟨k.val - n, by omega⟩
          have heq : n + (k.val - n) = k.val := by omega
          simpa [v4Add, v4Zero, dR, heq] using this
      have hf := hB xR dR hR h0.2 h1.2 h2.2
      simp only [prodSet4]
      rw [show B (fun j => v4Add x (v4Add d (v4Add d d)) ⟨n + j.val, by omega⟩) = false from hf]
      simp
  · let split2 : Vec2 (n + m) → Vec2 n × Vec2 m :=
      fun v => (fun i => v ⟨i.val, by omega⟩, fun j => v ⟨n + j.val, by omega⟩)
    let join2 : Vec2 n → Vec2 m → Vec2 (n + m) :=
      fun a b k => if h : k.val < n then a ⟨k.val, h⟩ else b ⟨k.val - n, by omega⟩
    have hperm_all2 : (allVec2 (n + m)).Perm
        ((allVec2 n).flatMap (fun a => (allVec2 m).map (fun b => join2 a b))) := by
      apply nodup_perm_of_iff
      · exact allVec2_nodup (n + m)
      · have hjoin_inj : ∀ a1 a2 b1 b2, join2 a1 b1 = join2 a2 b2 → a1 = a2 ∧ b1 = b2 := by
          intro a1 a2 b1 b2 heq
          constructor
          · funext i; have := congrFun heq ⟨i.val, by omega⟩; simpa [join2, i.isLt] using this
          · funext j; have := congrFun heq ⟨n + j.val, by omega⟩
            have hnot : ¬ (n + j.val < n) := by omega
            have hsub : n + j.val - n = j.val := by omega
            simp only [join2, hnot, ↓reduceDIte] at this
            exact (congrArg b1 (Fin.ext hsub)).symm.trans (this.trans (congrArg b2 (Fin.ext hsub)))
        have hgen : ∀ (l1 : List (Vec2 n)), l1.Nodup →
            (l1.flatMap (fun a => (allVec2 m).map (fun b => join2 a b))).Nodup := by
          intro l1 hnd1; induction l1 with
          | nil => exact List.nodup_nil
          | cons a t iht =>
            rw [List.nodup_cons] at hnd1
            simp only [List.flatMap_cons]
            apply List.nodup_append.mpr
            refine ⟨nodup_map_of_inj (fun b1 b2 h => (hjoin_inj a a b1 b2 h).2) (allVec2_nodup m), iht hnd1.2, ?_⟩
            intro x hx y hy hxy
            rcases List.mem_map.mp hx with ⟨b1, _, rfl⟩
            rcases List.mem_flatMap.mp hy with ⟨a2, ha2, hy2⟩
            rcases List.mem_map.mp hy2 with ⟨b2, _, rfl⟩
            exact hnd1.1 ((hjoin_inj a a2 b1 b2 hxy).1 ▸ ha2)
        exact hgen (allVec2 n) (allVec2_nodup n)
      · intro v; constructor
        · intro _
          apply List.mem_flatMap.mpr
          refine ⟨(split2 v).1, mem_allVec2 n _, List.mem_map.mpr ⟨(split2 v).2, mem_allVec2 m _, ?_⟩⟩
          funext k; simp only [join2, split2]
          by_cases hk : k.val < n
          · simp only [hk, ↓reduceDIte]
          · simp only [hk, ↓reduceDIte]
            have hidx : n + (k.val - n) = k.val := by omega
            exact congrArg v (Fin.ext hidx)
        · intro _; exact mem_allVec2 (n + m) v
    have hcard2_prod : ∀ (P : Vec2 n → Bool) (Q : Vec2 m → Bool),
        card2 (fun v : Vec2 (n + m) => P (split2 v).1 && Q (split2 v).2) = card2 P * card2 Q := by
      intro P Q
      unfold card2
      have hf := hperm_all2.filter (fun v => P (split2 v).1 && Q (split2 v).2)
      rw [hf.length_eq]
      have hgen : ∀ (l : List (Vec2 n)),
          ((l.flatMap (fun a => (allVec2 m).map (fun b => join2 a b))).filter
            (fun v => P (split2 v).1 && Q (split2 v).2)).length =
          (l.filter P).length * ((allVec2 m).filter Q).length := by
        intro l; induction l with
        | nil => simp
        | cons a t iht =>
          simp only [List.flatMap_cons, List.filter_append, List.length_append, List.filter_map,
                     List.length_map, List.filter_cons, iht]
          have hsp : ∀ b : Vec2 m, split2 (join2 a b) = (a, b) := by
            intro b; apply Prod.ext
            · funext i; simp [split2, join2, i.isLt]
            · funext j; simp only [split2, join2]
              have hnot : ¬ (n + j.val < n) := by omega
              have hsub : n + j.val - n = j.val := by omega
              simp only [hnot, ↓reduceDIte]
              exact congrArg b (Fin.ext hsub)
          have hsimp : ((allVec2 m).filter ((fun v => P (split2 v).1 && Q (split2 v).2) ∘ join2 a)).length =
              ((allVec2 m).filter (fun b => P a && Q b)).length := by
            congr 1; apply List.filter_congr; intro b _; simp [hsp b]
          rw [hsimp]
          cases P a
          · simp
          · simp only [Bool.true_and]; grind
      exact hgen (allVec2 n)
    rw [card4_eq_sum_fibers, card4_eq_sum_fibers, card4_eq_sum_fibers]
    rw [sumNat_perm hperm_all2]
    have hflat_sum : ∀ (l : List (Vec2 n)),
        sumNat (l.flatMap (fun u1 => (allVec2 m).map (fun u2 => join2 u1 u2)))
          (fun u => card2 (fiber4 (prodSet4 A B) u)) =
        sumNat l (fun u1 => card2 (fiber4 A u1)) * sumNat (allVec2 m) (fun u2 => card2 (fiber4 B u2)) := by
      intro l; induction l with
      | nil => simp [sumNat]
      | cons u1 t iht =>
        have hsum_app : ∀ (xs ys : List (Vec2 (n + m))) (f : Vec2 (n + m) → Nat),
            sumNat (xs ++ ys) f = sumNat xs f + sumNat ys f := by
          intro xs ys f; induction xs with
          | nil => simp [sumNat]
          | cons z zs ihz => simp only [List.cons_append, sumNat, ihz]; omega
        simp only [List.flatMap_cons, hsum_app, iht, sumNat]
        have hmap_sum : ∀ (ys : List (Vec2 m)),
            sumNat (ys.map (fun u2 => join2 u1 u2)) (fun u => card2 (fiber4 (prodSet4 A B) u)) =
            card2 (fiber4 A u1) * sumNat ys (fun u2 => card2 (fiber4 B u2)) := by
          intro ys; induction ys with
          | nil => simp [sumNat]
          | cons u2 yt ihu2 =>
            simp only [List.map_cons, sumNat, ihu2]
            have hfib_eq : fiber4 (prodSet4 A B) (join2 u1 u2) =
                fun x => fiber4 A u1 (split2 x).1 && fiber4 B u2 (split2 x).2 := by
              funext x; unfold fiber4 prodSet4 fromPair4 split2 join2
              congr 1
              · congr 1; funext i; simp [i.isLt]
              · congr 1; funext j
                have hnot : ¬ (n + j.val < n) := by omega
                have hsub : n + j.val - n = j.val := by omega
                simp only [hnot, ↓reduceDIte]
                have hfe : (⟨n + j.val - n, by omega⟩ : Fin m) = j := Fin.ext hsub
                rw [hfe]
            rw [hfib_eq, hcard2_prod, Nat.mul_add]
        rw [hmap_sum, Nat.add_mul]
    exact hflat_sum (allVec2 n)

private theorem z4_cast_exists {a b : Nat} (h : a = b) (c : Nat)
    (hx : ∃ A : Vec4 a → Bool, Proper4APFree4 a A ∧ card4 A = c) :
    ∃ B : Vec4 b → Bool, Proper4APFree4 b B ∧ card4 B = c := by
  subst h; exact hx

/-- Iterated product power `r_4((Z/4Z)^(4k)) ≥ 128^k` for ALL `k : Nat`! -/
theorem r4_z4_4k_ge_128_pow :
    ∀ k : Nat, ∃ A : Vec4 (4 * k) → Bool, Proper4APFree4 (4 * k) A ∧ card4 A = 128 ^ k := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ => true, ?_, by decide⟩
    intro x d h2d; exfalso; apply h2d; funext i; exact Fin.elim0 i
  | succ k ih =>
    rcases ih with ⟨Ak, hAk, hck⟩
    have hmul := z4_supermultiplicative Ak witnessZ4_4_128 hAk r4_z4_4_ge_128.1
    have hdim : 4 * k + 4 = 4 * (k + 1) := by omega
    apply z4_cast_exists hdim (128 ^ (k + 1))
    refine ⟨prodSet4 Ak witnessZ4_4_128, hmul.1, ?_⟩
    rw [hmul.2, hck, r4_z4_4_ge_128.2.1, Nat.pow_succ]

end M03Effective.Z4Threshold
