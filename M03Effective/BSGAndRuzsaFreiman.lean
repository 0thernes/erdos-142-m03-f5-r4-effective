/-
  M03Effective/BSGAndRuzsaFreiman.lean
  ------------------------------------------------------------------------------
  Zero-Mathlib Ruzsa-Freiman theorem in F_5^{2n}, Linear Section Extraction,
  and full BSG + Freiman pipeline turning a high-energy phase graph
    Gamma = {(h, phi h) : h in H}  (E(Gamma) >= |H|^3 / (32 M^5), |H| >= 5^n / (2 M))
  into an explicit linear map M : Mat5 n, shift b : Vec5 n, and dense subset
  H1 <= H with |H1| >= 5^n / affineLoss(M) on which phi h = M h + b.

  Zero sorry, zero admit, zero custom axioms, zero Mathlib.
-/

import M03Effective.F5Vec
import M03Effective.GowersU3F5
import M03Effective.AdditiveCore

namespace M03Effective

open M03Effective.AdditiveCore

/-! ============================================================================
    SECTION 1: ABELIAN GROUP & F_5-VECTOR SPACE STRUCTURE ON Vec5 n × Vec5 n
    ============================================================================ -/

instance instAbGroupVec5 (n : Nat) : AbGroup (Vec5 n) where
  zero := 0
  add := fun u v => u + v
  neg := fun u => -u
  add_assoc := vAdd_assoc
  add_comm := vAdd_comm
  zero_add := vZero_add
  add_neg_cancel := fun u => by
    funext i; simp only [vAdd_apply, vNeg_apply, vZero_apply]
    generalize u i = a; revert a; decide

instance instAbGroupVec5Pair (n : Nat) : AbGroup (Vec5 n × Vec5 n) where
  zero := (0, 0)
  add := fun p q => (p.1 + q.1, p.2 + q.2)
  neg := fun p => (-p.1, -p.2)
  add_assoc := fun p q r => Prod.ext (vAdd_assoc p.1 q.1 r.1) (vAdd_assoc p.2 q.2 r.2)
  add_comm := fun p q => Prod.ext (vAdd_comm p.1 q.1) (vAdd_comm p.2 q.2)
  zero_add := fun p => Prod.ext (vZero_add p.1) (vZero_add p.2)
  add_neg_cancel := fun p => Prod.ext
    (by funext i; simp only [vAdd_apply, vNeg_apply, vZero_apply]; generalize p.1 i = a; revert a; decide)
    (by funext i; simp only [vAdd_apply, vNeg_apply, vZero_apply]; generalize p.2 i = a; revert a; decide)

/-- Scalar multiplication on `Vec5 n × Vec5 n` by `Fin 5`. -/
def pairSmul {n : Nat} (c : Fin 5) (p : Vec5 n × Vec5 n) : Vec5 n × Vec5 n :=
  (vSmul c p.1, vSmul c p.2)

theorem pairSmul_zero {n : Nat} (p : Vec5 n × Vec5 n) : pairSmul 0 p = (0, 0) :=
  Prod.ext (vZero_smul p.1) (vZero_smul p.2)

theorem pairSmul_one {n : Nat} (p : Vec5 n × Vec5 n) : pairSmul 1 p = p :=
  Prod.ext (vOne_smul p.1) (vOne_smul p.2)

theorem pairSmul_add_left {n : Nat} (a b : Fin 5) (p : Vec5 n × Vec5 n) :
    pairSmul (a + b) p = AbGroup.add (pairSmul a p) (pairSmul b p) :=
  Prod.ext (vAdd_smul a b p.1) (vAdd_smul a b p.2)

theorem pairSmul_add_right {n : Nat} (c : Fin 5) (p q : Vec5 n × Vec5 n) :
    pairSmul c (AbGroup.add p q) = AbGroup.add (pairSmul c p) (pairSmul c q) :=
  Prod.ext (vSmul_add c p.1 q.1) (vSmul_add c p.2 q.2)

theorem pairSmul_smul {n : Nat} (a b : Fin 5) (p : Vec5 n × Vec5 n) :
    pairSmul a (pairSmul b p) = pairSmul (a * b) p :=
  Prod.ext (vSmul_smul a b p.1) (vSmul_smul a b p.2)

/-- `FSet` of all 5 elements of `Fin 5`. -/
def allF5FSet : FSet (Fin 5) := ⟨allF5, allF5_nodup⟩

theorem mem_allF5FSet (c : Fin 5) : c ∈ allF5FSet := mem_allF5 c

theorem card_allF5FSet : allF5FSet.card = 5 := allF5_length

/-! ============================================================================
    SECTION 2: FINITE F_5-SPAN AND 5-LINE RUZSA-FREIMAN THEOREM IN F_5^{2n}
    ============================================================================ -/

/-- Exact `F_5`-linear span of a list of vectors in `F_5^n × F_5^n`. -/
def spanList {n : Nat} : List (Vec5 n × Vec5 n) → FSet (Vec5 n × Vec5 n)
  | [] => FSet.singleton (0, 0)
  | v :: vs =>
    FSet.image (fun q : Fin 5 × (Vec5 n × Vec5 n) => AbGroup.add (pairSmul q.1 v) q.2)
      (FSet.prod allF5FSet (spanList vs))

theorem zero_mem_spanList {n : Nat} (l : List (Vec5 n × Vec5 n)) :
    (0, 0) ∈ spanList l := by
  induction l with
  | nil => exact FSet.mem_singleton.mpr rfl
  | cons v vs ih =>
    unfold spanList
    rw [FSet.mem_image]
    refine ⟨(0, (0, 0)), FSet.mem_prod.mpr ⟨mem_allF5FSet 0, ih⟩, ?_⟩
    rw [pairSmul_zero]; exact AbGroup.zero_add (0, 0)

theorem mem_spanList_of_mem {n : Nat} {l : List (Vec5 n × Vec5 n)} {x : Vec5 n × Vec5 n}
    (hx : x ∈ l) : x ∈ spanList l := by
  induction l with
  | nil => cases hx
  | cons v vs ih =>
    unfold spanList
    rw [FSet.mem_image]
    rcases List.mem_cons.mp hx with rfl | hxs
    · refine ⟨(1, (0, 0)), FSet.mem_prod.mpr ⟨mem_allF5FSet 1, zero_mem_spanList vs⟩, ?_⟩
      rw [pairSmul_one]; exact AbGroup.add_zero x
    · refine ⟨(0, x), FSet.mem_prod.mpr ⟨mem_allF5FSet 0, ih hxs⟩, ?_⟩
      rw [pairSmul_zero]; exact AbGroup.zero_add x

theorem add_mem_spanList {n : Nat} {l : List (Vec5 n × Vec5 n)} {p q : Vec5 n × Vec5 n}
    (hp : p ∈ spanList l) (hq : q ∈ spanList l) : AbGroup.add p q ∈ spanList l := by
  induction l generalizing p q with
  | nil =>
    have hp0 := FSet.mem_singleton.mp hp
    have hq0 := FSet.mem_singleton.mp hq
    subst hp0; subst hq0
    exact FSet.mem_singleton.mpr (AbGroup.zero_add (0, 0))
  | cons v vs ih =>
    unfold spanList at hp hq ⊢
    rw [FSet.mem_image] at hp hq ⊢
    rcases hp with ⟨⟨c1, u1⟩, h1, rfl⟩
    rcases hq with ⟨⟨c2, u2⟩, h2, rfl⟩
    rcases FSet.mem_prod.mp h1 with ⟨_, hu1⟩
    rcases FSet.mem_prod.mp h2 with ⟨_, hu2⟩
    refine ⟨(c1 + c2, AbGroup.add u1 u2), FSet.mem_prod.mpr ⟨mem_allF5FSet _, ih hu1 hu2⟩, ?_⟩
    rw [pairSmul_add_left]
    rw [AbGroup.add_assoc, ← AbGroup.add_assoc (pairSmul c2 v) u1 u2,
        AbGroup.add_comm (pairSmul c2 v) u1, AbGroup.add_assoc u1 (pairSmul c2 v) u2,
        ← AbGroup.add_assoc]

theorem card_spanList_le {n : Nat} (l : List (Vec5 n × Vec5 n)) :
    (spanList l).card ≤ 5 ^ l.length := by
  induction l with
  | nil => simp [spanList, FSet.card_singleton]
  | cons v vs ih =>
    unfold spanList
    have h1 := FSet.card_image_le
      (fun q : Fin 5 × (Vec5 n × Vec5 n) => AbGroup.add (pairSmul q.1 v) q.2)
      (FSet.prod allF5FSet (spanList vs))
    rw [FSet.card_prod, card_allF5FSet] at h1
    have h2 : 5 * (spanList vs).card ≤ 5 * 5 ^ vs.length := Nat.mul_le_mul_left 5 ih
    have hpow : 5 * 5 ^ vs.length = 5 ^ (v :: vs).length := by
      simp [List.length_cons, Nat.pow_succ, Nat.mul_comm]
    omega

/-- Any additive submonoid of `F_5^n × F_5^n` containing `(0,0)` is automatically closed
    under `F_5`-scalar multiplication (and negation). -/
theorem smul_closed_of_add_closed {n : Nat} {P : Vec5 n × Vec5 n → Prop}
    (h0 : P (0, 0)) (hadd : ∀ p q, P p → P q → P (AbGroup.add p q))
    (c : Fin 5) {p : Vec5 n × Vec5 n} (hp : P p) : P (pairSmul c p) := by
  have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by revert c; decide
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · rw [pairSmul_zero]; exact h0
  · rw [pairSmul_one]; exact hp
  · have h2 : pairSmul (2 : Fin 5) p = AbGroup.add p p := by
      change pairSmul (1 + 1) p = _; rw [pairSmul_add_left, pairSmul_one]
    rw [h2]; exact hadd p p hp hp
  · have h3 : pairSmul (3 : Fin 5) p = AbGroup.add p (AbGroup.add p p) := by
      change pairSmul (1 + (1 + 1)) p = _; rw [pairSmul_add_left, pairSmul_add_left, pairSmul_one]
    rw [h3]; exact hadd p _ hp (hadd p p hp hp)
  · have h4 : pairSmul (4 : Fin 5) p = AbGroup.add p (AbGroup.add p (AbGroup.add p p)) := by
      change pairSmul (1 + (1 + (1 + 1))) p = _
      rw [pairSmul_add_left, pairSmul_add_left, pairSmul_add_left, pairSmul_one]
    rw [h4]; exact hadd p _ hp (hadd p _ hp (hadd p p hp hp))

/-- **Ruzsa-Freiman Theorem in `F_5^n × F_5^n` (5-line proof via Plünnecke-Ruzsa + Ruzsa Covering):**
    If `B ⊆ F_5^n × F_5^n` contains `(0, 0)` and satisfies `|B - B| ≤ K * |B|` (`K ≥ 1`),
    then there exists an `F_5`-linear subspace `W ⊆ F_5^n × F_5^n` containing `B` with
    `|W| ≤ 5^(K^5) * K * |B|`. -/
theorem ruzsa_freiman_f5_pair {n K : Nat} (B : FSet (Vec5 n × Vec5 n))
    (h0 : (0, 0) ∈ B) (hBpos : 0 < B.card) (_hK : 1 ≤ K)
    (hdiff : (diffset B B).card ≤ K * B.card) :
    ∃ W : FSet (Vec5 n × Vec5 n),
      B ⊆ᶠ W ∧
      (0, 0) ∈ W ∧
      (∀ p q, p ∈ W → q ∈ W → AbGroup.add p q ∈ W) ∧
      (∀ c p, p ∈ W → pairSmul c p ∈ W) ∧
      W.card ≤ 5 ^ (K ^ 5) * K * B.card := by
  let D := diffset B B
  let A := sumset D D
  -- Step 1: |A + B| ≤ K^5 * |B| via Plünnecke-Ruzsa on B + (-B)
  have hsum_neg : (sumset B (negset B)).card ≤ K * B.card := by
    rw [← card_diffset_eq_sumset_neg]; exact hdiff
  have hPR := plunnecke_ruzsa_mixed B (negset B) K 2 3 hBpos hsum_neg
  have hAB_sub : sumset A B ⊆ᶠ diffset (iterSum (negset B) 2) (iterSum (negset B) 3) := by
    intro x hx
    rcases mem_sumset.mp hx with ⟨a, b5, ha, hb5, rfl⟩
    rcases mem_sumset.mp ha with ⟨d1, d2, hd1, hd2, rfl⟩
    rcases mem_diffset.mp hd1 with ⟨b1, b2, hb1, hb2, rfl⟩
    rcases mem_diffset.mp hd2 with ⟨b3, b4, hb3, hb4, rfl⟩
    have hnb : ∀ b, b ∈ B → AbGroup.neg b ∈ negset B := fun b hb =>
      mem_negset.mpr (by rw [AbGroup.neg_neg]; exact hb)
    have h2 : AbGroup.add (AbGroup.neg b2) (AbGroup.neg b4) ∈ iterSum (negset B) 2 := by
      refine mem_sumset.mpr ⟨AbGroup.neg b2, AbGroup.neg b4, ?_, hnb b4 hb4, rfl⟩
      exact mem_sumset.mpr ⟨(0, 0), AbGroup.neg b2, FSet.mem_singleton.mpr rfl, hnb b2 hb2, AbGroup.zero_add _⟩
    have h3 : AbGroup.add (AbGroup.add (AbGroup.neg b1) (AbGroup.neg b3)) (AbGroup.neg b5) ∈
        iterSum (negset B) 3 := by
      refine mem_sumset.mpr ⟨AbGroup.add (AbGroup.neg b1) (AbGroup.neg b3), AbGroup.neg b5, ?_, hnb b5 hb5, rfl⟩
      refine mem_sumset.mpr ⟨AbGroup.neg b1, AbGroup.neg b3, ?_, hnb b3 hb3, rfl⟩
      exact mem_sumset.mpr ⟨(0, 0), AbGroup.neg b1, FSet.mem_singleton.mpr rfl, hnb b1 hb1, AbGroup.zero_add _⟩
    refine mem_diffset.mpr ⟨_, _, h2, h3, ?_⟩
    apply Prod.ext
    · funext i
      change (-b2.1 i + -b4.1 i) + -((-b1.1 i + -b3.1 i) + -b5.1 i) =
             ((b1.1 i + -b2.1 i) + (b3.1 i + -b4.1 i)) + b5.1 i
      generalize b1.1 i = x1; generalize b2.1 i = x2; generalize b3.1 i = x3
      generalize b4.1 i = x4; generalize b5.1 i = x5
      revert x1 x2 x3 x4 x5; decide
    · funext i
      change (-b2.2 i + -b4.2 i) + -((-b1.2 i + -b3.2 i) + -b5.2 i) =
             ((b1.2 i + -b2.2 i) + (b3.2 i + -b4.2 i)) + b5.2 i
      generalize b1.2 i = x1; generalize b2.2 i = x2; generalize b3.2 i = x3
      generalize b4.2 i = x4; generalize b5.2 i = x5
      revert x1 x2 x3 x4 x5; decide
  have hAB_card : (sumset A B).card ≤ K ^ 5 * B.card :=
    Nat.le_trans (FSet.card_le_card_of_subset hAB_sub) hPR
  -- Step 2: Ruzsa Covering Lemma: ∃ X ⊆ A, |X| ≤ K^5 ∧ A ⊆ X + D
  rcases ruzsa_covering_lemma A B (K ^ 5) hBpos hAB_card with ⟨X, _, hXcard, hAcov⟩
  -- Step 3: W := spanList X.elems + D is an F_5-subspace containing B!
  let U := spanList X.elems
  let W := sumset U D
  have h0D : (0, 0) ∈ D := mem_diffset.mpr ⟨(0, 0), (0, 0), h0, h0, AbGroup.sub_self (0, 0)⟩
  have h0W : (0, 0) ∈ W := mem_sumset.mpr ⟨(0, 0), (0, 0), zero_mem_spanList _, h0D, AbGroup.zero_add _⟩
  have hBW : B ⊆ᶠ W := by
    intro b hb
    have hbD : b ∈ D := mem_diffset.mpr ⟨b, (0, 0), hb, h0, by
      change AbGroup.sub b AbGroup.zero = b
      unfold AbGroup.sub; rw [AbGroup.neg_zero, AbGroup.add_zero]⟩
    exact mem_sumset.mpr ⟨(0, 0), b, zero_mem_spanList _, hbD, AbGroup.zero_add b⟩
  have hWadd : ∀ p q, p ∈ W → q ∈ W → AbGroup.add p q ∈ W := by
    intro p q hp hq
    rcases mem_sumset.mp hp with ⟨u1, d1, hu1, hd1, rfl⟩
    rcases mem_sumset.mp hq with ⟨u2, d2, hu2, hd2, rfl⟩
    have hd12 : AbGroup.add d1 d2 ∈ A := mem_sumset.mpr ⟨d1, d2, hd1, hd2, rfl⟩
    rcases mem_sumset.mp (hAcov _ hd12) with ⟨x, d3, hxX, hd3, hxd⟩
    have hxU : x ∈ U := mem_spanList_of_mem hxX
    refine mem_sumset.mpr ⟨AbGroup.add (AbGroup.add u1 u2) x, d3,
      add_mem_spanList (add_mem_spanList hu1 hu2) hxU, hd3, ?_⟩
    calc AbGroup.add (AbGroup.add (AbGroup.add u1 u2) x) d3
      _ = AbGroup.add (AbGroup.add u1 u2) (AbGroup.add x d3) := AbGroup.add_assoc ..
      _ = AbGroup.add (AbGroup.add u1 u2) (AbGroup.add d1 d2) := by rw [hxd]
      _ = AbGroup.add (AbGroup.add u1 d1) (AbGroup.add u2 d2) := by
          rw [AbGroup.add_assoc, ← AbGroup.add_assoc u2 d1 d2, AbGroup.add_comm u2 d1,
              AbGroup.add_assoc d1 u2 d2, ← AbGroup.add_assoc]
  have hWsmul : ∀ c p, p ∈ W → pairSmul c p ∈ W :=
    fun c _ hp => smul_closed_of_add_closed h0W hWadd c hp
  have hWcard : W.card ≤ 5 ^ (K ^ 5) * K * B.card := by
    have h1 : W.card ≤ U.card * D.card := by
      rw [← FSet.card_prod]; exact FSet.card_image_le _ _
    have hU : U.card ≤ 5 ^ (K ^ 5) := by
      have hu1 := card_spanList_le X.elems
      have hpow : 5 ^ X.elems.length ≤ 5 ^ (K ^ 5) := Nat.pow_le_pow_right (by omega) hXcard
      exact Nat.le_trans hu1 hpow
    have h2 := Nat.mul_le_mul hU hdiff
    have hr : 5 ^ (K ^ 5) * (K * B.card) = 5 ^ (K ^ 5) * K * B.card := (Nat.mul_assoc ..).symm
    exact Nat.le_trans h1 (hr ▸ h2)
  exact ⟨W, hBW, h0W, hWadd, hWsmul, hWcard⟩

/-! ============================================================================
    SECTION 3: LINEAR SECTION EXTRACTION FOR SUBSPACES OF F_5^n × F_5^d
    ============================================================================ -/

/-- Any `F_5`-linear subspace `W ⊆ F_5^n × F_5^d` admits a globally defined `F_5`-linear
    section `L : Vec5 n → Vec5 d` such that `W (x, y) → W (x, L x)`. -/
theorem subspace_linear_section : ∀ (n d : Nat) (W : Vec5 n × Vec5 d → Prop),
    W (0, 0) →
    (∀ p q, W p → W q → W (p.1 + q.1, p.2 + q.2)) →
    (∀ c p, W p → W (vSmul c p.1, vSmul c p.2)) →
    ∃ L : Vec5 n → Vec5 d,
      L 0 = 0 ∧
      (∀ u v, L (u + v) = L u + L v) ∧
      (∀ c u, L (vSmul c u) = vSmul c (L u)) ∧
      (∀ x y, W (x, y) → W (x, L x))
  | 0, d, W, h0, _, _ => by
    refine ⟨fun _ => 0, rfl, fun _ _ => (vAdd_zero 0).symm, fun c _ => (vSmul_zero c).symm, ?_⟩
    intro x _ _
    have hx : x = 0 := by funext i; exact Fin.elim0 i
    subst hx; exact h0
  | n + 1, d, W, h0, hadd, hsmul => by
    by_cases hall : ∀ x y, W (x, y) → x = 0
    · refine ⟨fun _ => 0, rfl, fun _ _ => (vAdd_zero 0).symm, fun c _ => (vSmul_zero c).symm, ?_⟩
      intro x y hxy
      have hx := hall x y hxy
      subst hx; exact h0
    · have hex : ∃ v w, v ≠ 0 ∧ W (v, w) := by
        apply Classical.byContradiction
        intro hno
        apply hall
        intro x y hxy
        apply Classical.byContradiction
        intro hne
        exact hno ⟨x, y, hne, hxy⟩
      rcases hex with ⟨v, w, hvne, hvw⟩
      rcases complement_of_nonzero v hvne with ⟨Ψ, hΨcov, hΨuniq⟩
      let coord : Vec5 (n + 1) → Fin 5 := fun x => Classical.choose (hΨcov x)
      let proj : Vec5 (n + 1) → Vec5 n := fun x => Classical.choose (Classical.choose_spec (hΨcov x))
      have hdecomp : ∀ x, x = vSmul (coord x) v + Ψ.fn (proj x) :=
        fun x => Classical.choose_spec (Classical.choose_spec (hΨcov x))
      have hcoord0 : coord 0 = 0 ∧ proj 0 = 0 := by
        have h1 := hdecomp 0
        have h2 : vSmul (0 : Fin 5) v + Ψ.fn 0 = 0 := by rw [vZero_smul, Ψ.map_zero, vAdd_zero]
        exact hΨuniq _ _ _ _ (h1.symm.trans h2.symm)
      have hcoord_add : ∀ x1 x2, coord (x1 + x2) = coord x1 + coord x2 ∧ proj (x1 + x2) = proj x1 + proj x2 := by
        intro x1 x2
        have h1 := hdecomp x1
        have h2 := hdecomp x2
        have h12 := hdecomp (x1 + x2)
        have hre : vSmul (coord (x1 + x2)) v + Ψ.fn (proj (x1 + x2)) =
            vSmul (coord x1 + coord x2) v + Ψ.fn (proj x1 + proj x2) := by
          rw [← h12, vAdd_smul, Ψ.map_add]
          conv => lhs; rw [h1, h2]
          funext i; simp only [vAdd_apply]
          generalize (vSmul (coord x1) v) i = a; generalize (Ψ.fn (proj x1)) i = b
          generalize (vSmul (coord x2) v) i = c; generalize (Ψ.fn (proj x2)) i = e
          revert a b c e; decide
        exact hΨuniq _ _ _ _ hre
      have hcoord_smul : ∀ c x, coord (vSmul c x) = c * coord x ∧ proj (vSmul c x) = vSmul c (proj x) := by
        intro c x
        have h1 := hdecomp x
        have hcx := hdecomp (vSmul c x)
        have hre : vSmul (coord (vSmul c x)) v + Ψ.fn (proj (vSmul c x)) =
            vSmul (c * coord x) v + Ψ.fn (vSmul c (proj x)) := by
          rw [← hcx, Ψ.map_smul, ← vSmul_smul, ← vSmul_add, ← h1]
        exact hΨuniq _ _ _ _ hre
      -- Pull back W to Vec5 n × Vec5 d along Ψ
      let W' : Vec5 n × Vec5 d → Prop := fun p => W (Ψ.fn p.1, p.2)
      have hW'0 : W' (0, 0) := by dsimp only [W']; rw [Ψ.map_zero]; exact h0
      have hW'add : ∀ p q, W' p → W' q → W' (p.1 + q.1, p.2 + q.2) := by
        intro p q hp hq; dsimp only [W'] at hp hq ⊢; rw [Ψ.map_add]; exact hadd _ _ hp hq
      have hW'smul : ∀ c p, W' p → W' (vSmul c p.1, vSmul c p.2) := by
        intro c p hp; dsimp only [W'] at hp ⊢; rw [Ψ.map_smul]; exact hsmul c _ hp
      rcases subspace_linear_section n d W' hW'0 hW'add hW'smul with ⟨L', hL'0, hL'add, hL'smul, hL'sec⟩
      let L : Vec5 (n + 1) → Vec5 d := fun x => vSmul (coord x) w + L' (proj x)
      refine ⟨L, ?_, ?_, ?_, ?_⟩
      · dsimp only [L]; rw [hcoord0.1, hcoord0.2, vZero_smul, hL'0, vAdd_zero]
      · intro x1 x2
        dsimp only [L]
        rw [(hcoord_add x1 x2).1, (hcoord_add x1 x2).2, vAdd_smul, hL'add]
        funext i; simp only [vAdd_apply]
        generalize (vSmul (coord x1) w) i = a; generalize (vSmul (coord x2) w) i = b
        generalize L' (proj x1) i = c; generalize L' (proj x2) i = e
        revert a b c e; decide
      · intro c x
        dsimp only [L]
        rw [(hcoord_smul c x).1, (hcoord_smul c x).2, vSmul_add, vSmul_smul, hL'smul]
      · intro x y hxy
        have hsub : W (Ψ.fn (proj x), y - vSmul (coord x) w) := by
          have hneg := hsmul (-(coord x)) (v, w) hvw
          have hsum := hadd (x, y) (vSmul (-(coord x)) v, vSmul (-(coord x)) w) hxy hneg
          have h1 : x + vSmul (-(coord x)) v = Ψ.fn (proj x) := by
            calc x + vSmul (-(coord x)) v
              _ = (vSmul (coord x) v + Ψ.fn (proj x)) + vSmul (-(coord x)) v := by rw [← hdecomp x]
              _ = Ψ.fn (proj x) := by
                  funext i; simp only [vAdd_apply, vSmul_apply]
                  generalize coord x = c; generalize v i = a; generalize (Ψ.fn (proj x)) i = b
                  revert a b c; decide
          have h2 : y + vSmul (-(coord x)) w = y - vSmul (coord x) w := by
            funext i; simp only [vAdd_apply, vSub_apply, vSmul_apply]
            generalize coord x = c; generalize w i = a; generalize y i = b
            revert a b c; decide
          rw [h1, h2] at hsum; exact hsum
        have hsec : W (Ψ.fn (proj x), L' (proj x)) := hL'sec (proj x) (y - vSmul (coord x) w) hsub
        have hcvw : W (vSmul (coord x) v, vSmul (coord x) w) := hsmul (coord x) (v, w) hvw
        have htot := hadd _ _ hcvw hsec
        rw [← hdecomp x] at htot
        exact htot

/-- Convert any `F_5`-linear map `L : Vec5 n → Vec5 n` into its canonical matrix `M : Mat5 n`. -/
def linMapToMat {n : Nat} (L : Vec5 n → Vec5 n) : Mat5 n :=
  fun i j => L (stdBasis j) i

theorem mulVec_linMapToMat {n : Nat} (L : Vec5 n → Vec5 n)
    (h0 : L 0 = 0) (hadd : ∀ u v, L (u + v) = L u + L v)
    (hsmul : ∀ c u, L (vSmul c u) = vSmul c (L u)) (x : Vec5 n) :
    mulVec (linMapToMat L) x = L x := by
  have hfold : ∀ {α : Type} (l : List α) (g : α → Vec5 n),
      L (l.foldl (fun acc a => acc + g a) 0) = l.foldl (fun acc a => acc + L (g a)) 0 := by
    intro α l g
    have hgen : ∀ init, L (l.foldl (fun acc a => acc + g a) init) =
        l.foldl (fun acc a => acc + L (g a)) (L init) := by
      induction l with
      | nil => intro init; rfl
      | cons a t ih => intro init; simp only [List.foldl_cons]; rw [ih, hadd]
    rw [hgen 0, h0]
  have hL : L x = (List.finRange n).foldl (fun acc j => acc + vSmul (x j) (L (stdBasis j))) 0 := by
    calc L x
      _ = L ((List.finRange n).foldl (fun acc j => acc + vSmul (x j) (stdBasis j)) 0) :=
          congrArg L (LinEmb.vec_eq_sum_stdBasis x)
      _ = (List.finRange n).foldl (fun acc j => acc + L (vSmul (x j) (stdBasis j))) 0 :=
          hfold (List.finRange n) _
      _ = (List.finRange n).foldl (fun acc j => acc + vSmul (x j) (L (stdBasis j))) 0 := by
          have hcongr : ∀ (l : List (Fin n)) (init : Vec5 n),
              l.foldl (fun acc j => acc + L (vSmul (x j) (stdBasis j))) init =
              l.foldl (fun acc j => acc + vSmul (x j) (L (stdBasis j))) init := by
            intro l
            induction l with
            | nil => intro _; rfl
            | cons a t ih => intro init; simp only [List.foldl_cons, hsmul]
          exact hcongr (List.finRange n) 0
  funext i
  rw [hL]
  have heval : ∀ (l : List (Fin n)) (init : Vec5 n),
      (l.foldl (fun acc j => acc + vSmul (x j) (L (stdBasis j))) init) i =
      l.foldl (fun acc j => acc + L (stdBasis j) i * x j) (init i) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a t ih =>
      intro init; simp only [List.foldl_cons]
      rw [ih]; simp only [vAdd_apply, vSmul_apply]; rw [f5_mul_comm]
  rw [heval (List.finRange n) 0]
  rfl

/-! ============================================================================
    SECTION 4: FULL BSG + FREIMAN + LINEAR SECTION -> AFFINE GRAPH EXTRACTION
    ============================================================================ -/

/-- Exact closed-form loss factor from `U^3` parameter `M` to affine phase graph density `1 / affineLoss M`. -/
def affineLoss (M : Nat) : Nat :=
  let K0 := 32 * M ^ 5
  let K := 4194304 * K0 ^ 10
  16 * M * K0 * (5 ^ (K ^ 5) * K)

theorem affineLoss_pos (M : Nat) (hM : 1 ≤ M) : 0 < affineLoss M := by
  unfold affineLoss
  have hK0 : 0 < 32 * M ^ 5 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hK : 0 < 4194304 * (32 * M ^ 5) ^ 10 := Nat.mul_pos (by omega) (Nat.pow_pos hK0)
  have h5 : 0 < 5 ^ ((4194304 * (32 * M ^ 5) ^ 10) ^ 5) := Nat.pow_pos (by omega)
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hK0) (Nat.mul_pos h5 hK)) (by omega) |> fun _ => by
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hK0) (Nat.mul_pos h5 hK)

/-- Bridge lemma: `addEnergy` in `AdditiveCore` equals `addEnergyPair` in `GowersU3F5`
    for any duplicate-free phase graph `Γ = {(h, φ h) : h ∈ H}`. -/
theorem addEnergy_graph_eq_addEnergyPair {n : Nat} (H : List (Vec5 n)) (hHnd : H.Nodup)
    (φ : Vec5 n → Vec5 n) :
    let Γ : FSet (Vec5 n × Vec5 n) :=
      ⟨H.map (fun h => (h, φ h)),
       by
         have hinj : ∀ h1 h2 : Vec5 n, (h1, φ h1) = (h2, φ h2) → h1 = h2 :=
           fun _ _ heq => (Prod.mk.inj heq).1
         have aux : ∀ l : List (Vec5 n), l.Nodup → (l.map (fun h => (h, φ h))).Nodup := by
           intro l
           induction l with
           | nil => intro _; exact List.nodup_nil
           | cons a t ih =>
             intro hnd; rw [List.nodup_cons] at hnd
             rw [List.map_cons, List.nodup_cons]
             refine ⟨?_, ih hnd.2⟩
             intro hmem; rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
             exact hnd.1 (hinj b a hba ▸ hb)
         exact aux H hHnd⟩
    addEnergy Γ Γ = addEnergyPair H φ := by
  intro Γ
  -- Prove both equal ∑_{p1 ∈ Γ} ∑_{p2 ∈ Γ} ∑_{p3 ∈ Γ} ∑_{p4 ∈ Γ} [p1 + p2 = p3 + p4]
  have hL : addEnergy Γ Γ =
      Γ.sum (fun p1 => Γ.sum (fun p2 => Γ.sum (fun p3 => Γ.sum (fun p4 =>
        if AbGroup.add p1 p2 = AbGroup.add p3 p4 then 1 else 0)))) := by
    unfold addEnergy repCount
    have hsq : ∀ s : Vec5 n × Vec5 n,
        (FSet.filter (fun p => decide (AbGroup.add p.1 p.2 = s)) (FSet.prod Γ Γ)).card ^ 2 =
        Γ.sum (fun p1 => Γ.sum (fun p2 => Γ.sum (fun p3 => Γ.sum (fun p4 =>
          if AbGroup.add p1 p2 = s ∧ AbGroup.add p3 p4 = s then 1 else 0)))) := by
      intro s
      have hc : (FSet.filter (fun p => decide (AbGroup.add p.1 p.2 = s)) (FSet.prod Γ Γ)).card =
          Γ.sum (fun p1 => Γ.sum (fun p2 => if AbGroup.add p1 p2 = s then 1 else 0)) := by
        rw [← FSet.sum_eq_card_prod_filter Γ Γ (fun a b => decide (AbGroup.add a b = s))]
        apply FSet.sum_congr; intro p1 _
        rw [← FSet.sum_indicator_eq_card_filter]
        apply FSet.sum_congr; intro p2 _
        by_cases h : AbGroup.add p1 p2 = s <;> simp [h]
      rw [Nat.pow_succ, Nat.pow_one, hc]
      have hmul_sum : ∀ (A : FSet (Vec5 n × Vec5 n)) (f : Vec5 n × Vec5 n → Nat) (c : Nat),
          A.sum f * c = A.sum (fun x => f x * c) := by
        intro A f c
        have aux : ∀ l : List (Vec5 n × Vec5 n), (l.map f).sum * c = (l.map (fun x => f x * c)).sum := by
          intro l; induction l with
          | nil => simp
          | cons a t ih => simp [Nat.add_mul, ih]
        exact aux A.elems
      rw [hmul_sum]
      apply FSet.sum_congr; intro p1 _
      rw [hmul_sum]
      apply FSet.sum_congr; intro p2 _
      rw [← FSet.sum_mul_left]
      apply FSet.sum_congr; intro p3 _
      rw [← FSet.sum_mul_left]
      apply FSet.sum_congr; intro p4 _
      by_cases h1 : AbGroup.add p1 p2 = s <;> by_cases h2 : AbGroup.add p3 p4 = s <;> simp [h1, h2]
    rw [FSet.sum_congr (fun s _ => hsq s)]
    rw [FSet.sum_comm]; apply FSet.sum_congr; intro p1 hp1
    rw [FSet.sum_comm]; apply FSet.sum_congr; intro p2 hp2
    rw [FSet.sum_comm]; apply FSet.sum_congr; intro p3 hp3
    rw [FSet.sum_comm]; apply FSet.sum_congr; intro p4 hp4
    have hmem : AbGroup.add p1 p2 ∈ sumset Γ Γ := mem_sumset.mpr ⟨p1, p2, hp1, hp2, rfl⟩
    by_cases heq : AbGroup.add p1 p2 = AbGroup.add p3 p4
    · simp only [heq, ite_true]
      have hpt : ∀ s ∈ sumset Γ Γ,
          (if AbGroup.add p3 p4 = s ∧ AbGroup.add p3 p4 = s then 1 else 0) =
          if decide (s = AbGroup.add p3 p4) then 1 else 0 := by
        intro s _; by_cases hs : s = AbGroup.add p3 p4
        · subst hs; simp
        · have hs' : ¬(AbGroup.add p3 p4 = s) := fun h => hs h.symm
          simp [hs, hs']
      rw [FSet.sum_congr hpt, FSet.sum_indicator_eq_card_filter]
      have hsing : (FSet.filter (fun s => decide (s = AbGroup.add p3 p4)) (sumset Γ Γ)).card =
          (FSet.singleton (AbGroup.add p3 p4)).card :=
        FSet.card_eq_card_of_equiv fun s => by
          rw [FSet.mem_filter, FSet.mem_singleton]
          constructor
          · rintro ⟨_, h⟩; simpa using h
          · rintro rfl; exact ⟨heq ▸ hmem, by simp⟩
      rw [hsing, FSet.card_singleton]
    · simp only [heq, ite_false]
      have hzero : ∀ s ∈ sumset Γ Γ,
          (if AbGroup.add p1 p2 = s ∧ AbGroup.add p3 p4 = s then 1 else 0) = 0 := by
        intro s _
        by_cases h1 : AbGroup.add p1 p2 = s
        · have h2 : ¬(AbGroup.add p3 p4 = s) := fun h => heq (h1.trans h.symm)
          simp [h1, h2]
        · simp [h1]
      rw [FSet.sum_congr hzero, FSet.sum_const, Nat.mul_zero]
  rw [hL]
  apply Int.ofNat.inj
  rw [addEnergyPair_eq_sumInt]
  have hsum_eq : ∀ (g : Vec5 n × Vec5 n → Nat),
      Int.ofNat (Γ.sum g) = sumInt H (fun h => Int.ofNat (g (h, φ h))) := by
    intro g
    change Int.ofNat (((H.map (fun h => (h, φ h))).map g).sum) = _
    rw [List.map_map]
    have aux : ∀ l : List (Vec5 n), Int.ofNat ((l.map (fun h => g (h, φ h))).sum) =
        sumInt l (fun h => Int.ofNat (g (h, φ h))) := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih =>
        rw [List.map_cons, List.sum_cons, sumInt_cons, ← ih]
        simp only [Int.ofNat_eq_natCast, Int.natCast_add]
    exact aux H
  rw [hsum_eq]; apply sumInt_congr; intro h1 _
  rw [hsum_eq]; apply sumInt_congr; intro h2 _
  rw [hsum_eq]; apply sumInt_congr; intro h3 _
  rw [hsum_eq]; apply sumInt_congr; intro h4 _
  have hiff : AbGroup.add (h1, φ h1) (h2, φ h2) = AbGroup.add (h3, φ h3) (h4, φ h4) ↔
      h1 + h2 = h3 + h4 ∧ φ h1 + φ h2 = φ h3 + φ h4 := by
    constructor
    · intro h; exact ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
    · rintro ⟨e1, e2⟩; exact Prod.ext e1 e2
  by_cases hc : h1 + h2 = h3 + h4 ∧ φ h1 + φ h2 = φ h3 + φ h4
  · have hc' := hiff.mpr hc; simp [hc, hc']
  · have hc' : ¬(AbGroup.add (h1, φ h1) (h2, φ h2) = AbGroup.add (h3, φ h3) (h4, φ h4)) :=
      fun h => hc (hiff.mp h)
    simp [hc, hc']

/-- **MAIN BSG + RUZSA-FREIMAN + LINEAR SECTION THEOREM (`phase_graph_to_affine_map`):**
    From any popular shift list `H` (`H.Nodup`) and frequency map `φ` with
    `5^n ≤ 2 * M * |H|` and `|H|^3 ≤ 32 * M^5 * addEnergyPair H φ`,
    extracts a matrix `Mmat : Mat5 n`, shift `b : Vec5 n`, and dense subset `H1 ⊆ H`
    (`H1.Nodup`) such that:
      1. `∀ h ∈ H1, h ∈ H ∧ φ h = mulVec Mmat h + b`
      2. `5^n ≤ affineLoss M * H1.length`. -/
theorem phase_graph_to_affine_map {n M : Nat} (hM : 1 ≤ M)
    (H : List (Vec5 n)) (hHnd : H.Nodup) (φ : Vec5 n → Vec5 n)
    (hHsize : 5 ^ n ≤ 2 * M * H.length)
    (hEnergy : H.length ^ 3 ≤ 32 * M ^ 5 * addEnergyPair H φ) :
    ∃ (Mmat : Mat5 n) (b : Vec5 n) (H1 : List (Vec5 n)),
      H1.Nodup ∧
      (∀ h ∈ H1, h ∈ H ∧ φ h = mulVec Mmat h + b) ∧
      5 ^ n ≤ affineLoss M * H1.length := by
  let K0 := 32 * M ^ 5
  let K := 4194304 * K0 ^ 10
  let C := 5 ^ (K ^ 5) * K
  have hK0pos : 0 < K0 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hKpos : 1 ≤ K := Nat.mul_pos (by omega) (Nat.pow_pos hK0pos)
  have hHpos : 0 < H.length := by
    have h5p : 0 < 5 ^ n := Nat.pow_pos (by omega)
    by_cases hz : H.length = 0
    · rw [hz, Nat.mul_zero] at hHsize; omega
    · omega
  -- 1. Build FSet Γ = {(h, φ h) : h ∈ H}
  have hΓnd : (H.map (fun h => (h, φ h))).Nodup := by
    have aux : ∀ l : List (Vec5 n), l.Nodup → (l.map (fun h => (h, φ h))).Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a t ih =>
        intro hnd; rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd.2⟩
        intro hmem; rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
        exact hnd.1 ((Prod.mk.inj hba).1 ▸ hb)
    exact aux H hHnd
  let Γ : FSet (Vec5 n × Vec5 n) := ⟨H.map (fun h => (h, φ h)), hΓnd⟩
  have hΓcard : Γ.card = H.length := List.length_map ..
  have hΓenergy : Γ.card ^ 3 ≤ K0 * addEnergy Γ Γ := by
    rw [hΓcard, addEnergy_graph_eq_addEnergyPair H hHnd φ]; exact hEnergy
  -- 2. Apply Unconditional Balog-Szemerédi-Gowers
  rcases balog_szemeredi_gowers_unconditional Γ K0 (hΓcard ▸ hHpos) hK0pos hΓenergy with
    ⟨Γ', hΓ'sub, hΓ'lb, hΓ'diff⟩
  have hΓ'pos : 0 < Γ'.card := by
    by_cases hz : Γ'.card = 0
    · rw [hz, Nat.mul_zero] at hΓ'lb; rw [hΓcard] at hΓ'lb; omega
    · omega
  have hΓ'doub : (diffset Γ' Γ').card ≤ K * Γ'.card := by
    have h1 := Nat.mul_le_mul_left (524288 * K0 ^ 9) hΓ'lb
    have h2 := Nat.le_trans hΓ'diff h1
    have hconst : 524288 * K0 ^ 9 * (8 * K0 * Γ'.card) = K * Γ'.card := by
      dsimp only [K]
      have hK10 : K0 ^ 9 * K0 = K0 ^ 10 := (Nat.pow_succ K0 9).symm
      calc 524288 * K0 ^ 9 * (8 * K0 * Γ'.card)
        _ = (524288 * 8) * (K0 ^ 9 * K0) * Γ'.card := by ac_rfl
        _ = 4194304 * K0 ^ 10 * Γ'.card := by rw [hK10]
    rwa [hconst] at h2
  -- 3. Translate Γ' by a point p0 = (h0, φ h0) ∈ Γ' so (0, 0) ∈ B
  have hΓ'ne : Γ'.elems ≠ [] := by
    intro h; unfold FSet.card at hΓ'pos; rw [h] at hΓ'pos; simp at hΓ'pos
  have hex_p0 : ∃ p0, p0 ∈ Γ' := by
    cases he : Γ'.elems with
    | nil => exact absurd he hΓ'ne
    | cons p0 _ => exact ⟨p0, by change p0 ∈ Γ'.elems; rw [he]; exact List.mem_cons_self ..⟩
  rcases hex_p0 with ⟨p0, hp0Γ'⟩
  let B := translate (AbGroup.neg p0) Γ'
  have hB0 : (0, 0) ∈ B := mem_translate.mpr ⟨p0, hp0Γ', AbGroup.add_neg_cancel p0⟩
  have hBcard : B.card = Γ'.card := card_translate _ Γ'
  have hBdiff : (diffset B B).card ≤ K * B.card := by
    have heq : (diffset B B).card = (diffset Γ' Γ').card :=
      FSet.card_eq_card_of_equiv fun d => by
        rw [mem_diffset, mem_diffset]
        constructor
        · rintro ⟨b1, b2, hb1, hb2, rfl⟩
          rcases mem_translate.mp hb1 with ⟨g1, hg1, rfl⟩
          rcases mem_translate.mp hb2 with ⟨g2, hg2, rfl⟩
          refine ⟨g1, g2, hg1, hg2, ?_⟩
          unfold AbGroup.sub
          rw [AbGroup.neg_add, AbGroup.neg_neg, AbGroup.add_assoc,
              ← AbGroup.add_assoc (AbGroup.neg p0) (AbGroup.neg g2) p0,
              AbGroup.add_comm (AbGroup.neg p0) (AbGroup.neg g2),
              AbGroup.add_assoc (AbGroup.neg g2) (AbGroup.neg p0) p0,
              AbGroup.neg_add_cancel, AbGroup.add_zero]
        · rintro ⟨g1, g2, hg1, hg2, rfl⟩
          refine ⟨AbGroup.add g1 (AbGroup.neg p0), AbGroup.add g2 (AbGroup.neg p0),
                  mem_translate.mpr ⟨g1, hg1, rfl⟩, mem_translate.mpr ⟨g2, hg2, rfl⟩, ?_⟩
          unfold AbGroup.sub
          rw [AbGroup.neg_add, AbGroup.neg_neg, AbGroup.add_assoc,
              ← AbGroup.add_assoc (AbGroup.neg p0) (AbGroup.neg g2) p0,
              AbGroup.add_comm (AbGroup.neg p0) (AbGroup.neg g2),
              AbGroup.add_assoc (AbGroup.neg g2) (AbGroup.neg p0) p0,
              AbGroup.neg_add_cancel, AbGroup.add_zero]
    rw [heq, hBcard]; exact hΓ'doub
  -- B is a graph: (x, y1) ∈ B ∧ (x, y2) ∈ B → y1 = y2
  have hBgraph : ∀ x y1 y2, (x, y1) ∈ B → (x, y2) ∈ B → y1 = y2 := by
    intro x y1 y2 h1 h2
    rcases mem_translate.mp h1 with ⟨g1, hg1, he1⟩
    rcases mem_translate.mp h2 with ⟨g2, hg2, he2⟩
    have hg1Γ : g1 ∈ Γ := hΓ'sub g1 hg1
    have hg2Γ : g2 ∈ Γ := hΓ'sub g2 hg2
    rcases List.mem_map.mp hg1Γ with ⟨h1, _, rfl⟩
    rcases List.mem_map.mp hg2Γ with ⟨h2, _, rfl⟩
    have hx1 : h1 + -p0.1 = x := (Prod.mk.inj he1).1
    have hx2 : h2 + -p0.1 = x := (Prod.mk.inj he2).1
    have hh : h1 = h2 := AbGroup.add_right_cancel (hx1.trans hx2.symm)
    subst hh
    have hy1 : φ h1 + -p0.2 = y1 := (Prod.mk.inj he1).2
    have hy2 : φ h1 + -p0.2 = y2 := (Prod.mk.inj he2).2
    exact hy1.symm.trans hy2
  -- 4. Apply 5-line Ruzsa-Freiman to B -> subspace W containing B with |W| ≤ C * |B|
  rcases ruzsa_freiman_f5_pair B hB0 (hBcard ▸ hΓ'pos) hKpos hBdiff with
    ⟨W, hBW, hW0, hWadd, hWsmul, hWcard⟩
  -- 5. Bound vertical fiber W0 = {w : (0, w) ∈ W} via injection B × W0 → W
  let W0 := FSet.image Prod.snd (FSet.filter (fun p => decide (p.1 = 0)) W)
  have hmemW0 : ∀ w, w ∈ W0 ↔ (0, w) ∈ W := by
    intro w
    dsimp only [W0]
    rw [FSet.mem_image]
    constructor
    · rintro ⟨⟨x, y⟩, hf, rfl⟩
      rcases FSet.mem_filter.mp hf with ⟨hW, hx⟩
      have hx0 : x = 0 := by simpa using hx
      subst hx0; exact hW
    · intro hW
      exact ⟨(0, w), FSet.mem_filter.mpr ⟨hW, by simp⟩, rfl⟩
  have hW0card : W0.card ≤ C := by
    have hinj_le : (FSet.prod B W0).card ≤ W.card := by
      apply FSet.card_le_of_inj (fun q : (Vec5 n × Vec5 n) × Vec5 n => (q.1.1, q.1.2 + q.2))
      · intro ⟨⟨x, y⟩, w⟩ hq
        rcases FSet.mem_prod.mp hq with ⟨hxy, hw⟩
        have h1 : (x, y) ∈ W := hBW _ hxy
        have h2 : (0, w) ∈ W := (hmemW0 w).mp hw
        have hsum := hWadd (x, y) (0, w) h1 h2
        simpa [AbGroup.add, vAdd_zero] using hsum
      · intro ⟨⟨x1, y1⟩, w1⟩ ⟨⟨x2, y2⟩, w2⟩ hq1 hq2 heq
        have hx : x1 = x2 := (Prod.mk.inj heq).1
        subst hx
        have hy : y1 = y2 := hBgraph x1 y1 y2 (FSet.mem_prod.mp hq1).1 (FSet.mem_prod.mp hq2).1
        subst hy
        have hwy : y1 + w1 = y1 + w2 := (Prod.mk.inj heq).2
        have hw : w1 = w2 := AbGroup.add_left_cancel hwy
        subst hw; rfl
    rw [FSet.card_prod] at hinj_le
    have hmul : B.card * W0.card ≤ C * B.card := Nat.le_trans hinj_le hWcard
    rw [Nat.mul_comm] at hmul
    exact Nat.le_of_mul_le_mul_right hmul (hBcard ▸ hΓ'pos)
  -- 6. Extract linear section Mmat : Mat5 n on W
  rcases subspace_linear_section n n (fun p => p ∈ W) hW0 hWadd hWsmul with
    ⟨L, hL0, hLadd, hLsmul, hLsec⟩
  let Mmat := linMapToMat L
  have hMmat : ∀ x, mulVec Mmat x = L x := fun x => mulVec_linMapToMat L hL0 hLadd hLsmul x
  -- Every (x, y) ∈ B satisfies y - mulVec Mmat x ∈ W0
  have hB_in_W0 : ∀ p, p ∈ B → p.2 - mulVec Mmat p.1 ∈ W0 := by
    intro ⟨x, y⟩ hxy
    have h1 : (x, y) ∈ W := hBW _ hxy
    have h2 : (x, mulVec Mmat x) ∈ W := by rw [hMmat]; exact hLsec x y h1
    have hneg2 : (-x, -(mulVec Mmat x)) ∈ W := by
      have h4 := hWsmul 4 (x, mulVec Mmat x) h2
      have e : pairSmul (4 : Fin 5) (x, mulVec Mmat x) = (-x, -(mulVec Mmat x)) := by
        apply Prod.ext
        · funext i; simp only [pairSmul, vSmul_apply, vNeg_apply]; generalize x i = a; revert a; decide
        · funext i; simp only [pairSmul, vSmul_apply, vNeg_apply]; generalize mulVec Mmat x i = a; revert a; decide
      rwa [e] at h4
    have hsum := hWadd (x, y) (-x, -(mulVec Mmat x)) h1 hneg2
    have hfst : x + -x = 0 := AbGroup.add_neg_cancel x
    have hsnd : y + -(mulVec Mmat x) = y - mulVec Mmat x := (vSub_eq_add_neg y _).symm
    change (x + -x, y + -(mulVec Mmat x)) ∈ W at hsum
    rw [hfst, hsnd] at hsum
    exact (hmemW0 _).mpr hsum
  -- 7. Pigeonhole over b0 ∈ W0
  have hsum_fib : W0.sum (fun b0 => (FSet.filter (fun p => decide (p.2 - mulVec Mmat p.1 = b0)) B).card) = B.card := by
    rw [FSet.sum_eq_card_prod_filter W0 B (fun b0 p => decide (p.2 - mulVec Mmat p.1 = b0))]
    apply FSet.card_le_of_inj (fun p : Vec5 n × Vec5 n => (p.2 - mulVec Mmat p.1, p))
      (fun p hp => FSet.mem_filter.mpr ⟨FSet.mem_prod.mpr ⟨hB_in_W0 p hp, hp⟩, by simp⟩)
      (fun p1 p2 _ _ heq => (Prod.mk.inj heq).2) |> fun hge =>
    Nat.le_antisymm
      (FSet.card_le_of_inj Prod.snd
        (fun q hq => (FSet.mem_prod.mp (FSet.mem_filter.mp hq).1).2)
        (fun ⟨b1, p1⟩ ⟨b2, p2⟩ hq1 hq2 hp => by
          simp only at hp; subst hp
          have e1 : p1.2 - mulVec Mmat p1.1 = b1 := by simpa using (FSet.mem_filter.mp hq1).2
          have e2 : p1.2 - mulVec Mmat p1.1 = b2 := by simpa using (FSet.mem_filter.mp hq2).2
          rw [e1.symm.trans e2]))
      hge
  have hex_b0 : ∃ b0, b0 ∈ W0 ∧
      B.card ≤ W0.card * (FSet.filter (fun p => decide (p.2 - mulVec Mmat p.1 = b0)) B).card := by
    apply Classical.byContradiction
    intro hno
    have hlt : ∀ b0, b0 ∈ W0 →
        W0.card * (FSet.filter (fun p => decide (p.2 - mulVec Mmat p.1 = b0)) B).card < B.card := by
      intro b0 hb0
      apply Classical.byContradiction; intro hge; exact hno ⟨b0, hb0, by omega⟩
    have hW0pos : 0 < W0.card := by
      have h0W0 : (0 : Vec5 n) ∈ W0 := (hmemW0 0).mpr hW0
      have hle := FSet.card_le_card_of_subset (A := FSet.singleton (0 : Vec5 n)) (B := W0)
        (fun x hx => FSet.mem_singleton.mp hx ▸ h0W0)
      rw [FSet.card_singleton] at hle; omega
    have hW0ne : W0.elems ≠ [] := by
      intro h; unfold FSet.card at hW0pos; rw [h] at hW0pos; simp at hW0pos
    have hsum_lt : W0.sum (fun b0 => W0.card * (FSet.filter (fun p => decide (p.2 - mulVec Mmat p.1 = b0)) B).card) <
        W0.sum (fun _ => B.card) := by
      have aux : ∀ l : List (Vec5 n), l ≠ [] → (∀ b0 ∈ l,
          W0.card * (FSet.filter (fun p => decide (p.2 - mulVec Mmat p.1 = b0)) B).card < B.card) →
          (l.map (fun b0 => W0.card * (FSet.filter (fun p => decide (p.2 - mulVec Mmat p.1 = b0)) B).card)).sum <
          (l.map (fun _ => B.card)).sum := by
        intro l; induction l with
        | nil => intro h _; exact absurd rfl h
        | cons a t ih =>
          intro _ hall
          have ha := hall a (List.mem_cons_self ..)
          cases t with
          | nil => simp; exact ha
          | cons b tb =>
            have ht := ih (by simp) (fun x hx => hall x (List.mem_cons_of_mem _ hx))
            simp only [List.map_cons, List.sum_cons] at ht ⊢; omega
      exact aux W0.elems hW0ne hlt
    rw [FSet.sum_mul_left, hsum_fib, FSet.sum_const] at hsum_lt
    omega
  rcases hex_b0 with ⟨b0, _, hb0_card⟩
  -- 8. Translate back by p0 = (h0, φ h0): set b := b0 + p0.2 - mulVec Mmat p0.1
  let b : Vec5 n := b0 + p0.2 - mulVec Mmat p0.1
  let H1 : List (Vec5 n) := H.filter (fun h => decide (φ h = mulVec Mmat h + b))
  have hH1_nd : H1.Nodup := hHnd.filter _
  have hH1_spec : ∀ h ∈ H1, h ∈ H ∧ φ h = mulVec Mmat h + b := by
    intro h hh
    rcases List.mem_filter.mp hh with ⟨hhH, heq⟩
    exact ⟨hhH, of_decide_eq_true heq⟩
  -- Show |B_b0| ≤ H1.length via injection (x, y) ↦ x + p0.1
  let Bb0 := FSet.filter (fun p => decide (p.2 - mulVec Mmat p.1 = b0)) B
  let H1F : FSet (Vec5 n) := ⟨H1, hH1_nd⟩
  have hBb0_le : Bb0.card ≤ H1.length := by
    change Bb0.card ≤ H1F.card
    apply FSet.card_le_of_inj (fun p : Vec5 n × Vec5 n => p.1 + p0.1)
    · intro ⟨x, y⟩ hp
      rcases FSet.mem_filter.mp hp with ⟨hBmem, hyeq⟩
      have hyeq' : y - mulVec Mmat x = b0 := by simpa using hyeq
      rcases mem_translate.mp hBmem with ⟨g, hgΓ', hgeq⟩
      have hgΓ : g ∈ Γ := hΓ'sub g hgΓ'
      rcases List.mem_map.mp hgΓ with ⟨h, hhH, rfl⟩
      have hx : h + -p0.1 = x := (Prod.mk.inj hgeq).1
      have hy : φ h + -p0.2 = y := (Prod.mk.inj hgeq).2
      have hxp : x + p0.1 = h := by
        rw [← hx, vAdd_assoc, vAdd_comm (-p0.1) p0.1]
        have hz : p0.1 + -p0.1 = 0 := AbGroup.add_neg_cancel p0.1
        rw [hz, vAdd_zero]
      rw [hxp]
      change h ∈ H1
      apply List.mem_filter.mpr
      refine ⟨hhH, decide_eq_true ?_⟩
      -- φ h = mulVec Mmat h + b
      have hMx : mulVec Mmat x = mulVec Mmat h - mulVec Mmat p0.1 := by
        rw [← hx, mulVec_add, mulVec_neg, vSub_eq_add_neg]
      have hφ : φ h - p0.2 - (mulVec Mmat h - mulVec Mmat p0.1) = b0 := by
        rw [← hMx, ← hyeq', ← hy, ← vSub_eq_add_neg (φ h) p0.2]
      funext i
      have hi := congrFun hφ i
      simp only [vSub_apply, vAdd_apply, b] at hi ⊢
      generalize φ h i = a1 at hi ⊢; generalize p0.2 i = a2 at hi ⊢
      generalize mulVec Mmat h i = a3 at hi ⊢; generalize mulVec Mmat p0.1 i = a4 at hi ⊢
      generalize b0 i = a5 at hi ⊢
      revert a1 a2 a3 a4 a5 hi; decide
    · intro ⟨x1, y1⟩ ⟨x2, y2⟩ hp1 hp2 heq
      have hx : x1 = x2 := AbGroup.add_right_cancel heq
      subst hx
      have hy : y1 = y2 := hBgraph x1 y1 y2 (FSet.mem_filter.mp hp1).1 (FSet.mem_filter.mp hp2).1
      subst hy; rfl
  -- Combine density inequalities: 5^n ≤ 2*M*|H| ≤ 16*M*K0*|B| ≤ 16*M*K0*C*|H1| = affineLoss M * |H1|
  have hfinal : 5 ^ n ≤ affineLoss M * H1.length := by
    have h1 : B.card ≤ C * H1.length :=
      Nat.le_trans hb0_card (Nat.mul_le_mul hW0card hBb0_le)
    have h2 : H.length ≤ 8 * K0 * B.card := by rwa [hΓcard, ← hBcard] at hΓ'lb
    have h3 : 5 ^ n ≤ 2 * M * (8 * K0 * (C * H1.length)) :=
      Nat.le_trans hHsize (Nat.mul_le_mul_left (2 * M) (Nat.le_trans h2 (Nat.mul_le_mul_left (8 * K0) h1)))
    have hconst : 2 * M * (8 * K0 * (C * H1.length)) = affineLoss M * H1.length := by
      dsimp only [affineLoss, C, K, K0]
      calc 2 * M * (8 * (32 * M ^ 5) * (5 ^ ((4194304 * (32 * M ^ 5) ^ 10) ^ 5) *
              (4194304 * (32 * M ^ 5) ^ 10) * H1.length))
        _ = (2 * 8) * M * (32 * M ^ 5) * (5 ^ ((4194304 * (32 * M ^ 5) ^ 10) ^ 5) *
              (4194304 * (32 * M ^ 5) ^ 10)) * H1.length := by ac_rfl
        _ = 16 * M * (32 * M ^ 5) * (5 ^ ((4194304 * (32 * M ^ 5) ^ 10) ^ 5) *
              (4194304 * (32 * M ^ 5) ^ 10)) * H1.length := rfl
    rwa [hconst] at h3
  exact ⟨Mmat, b, H1, hH1_nd, hH1_spec, hfinal⟩

end M03Effective
