/-
  M03Effective/DarbouxSymplecticTwirl.lean
  ------------------------------------------------------------------------------
  Zero-Mathlib exact Darboux Symplectic Decomposition, 5-Line Elementary
  Darboux-Parseval-Cauchy-Schwarz Symplectic Twirl Bound, Coset Symmetrization,
  and the Unconditional Quantitative Gowers U^3(F_5^n) Inverse Theorem:
    From U3Sum n f * M >= (5^n)^4 * B^8  (|f| <= B),
    extracts symmetric S : Mat5 n and linear shift xi : Vec5 n with
      normSq (sum_x f(x) * omega(quadForm S x + dot xi x)) * u3InvLoss M >= (5^n * B)^2.

  Zero sorry, zero admit, zero custom axioms, zero Mathlib.
-/

import M03Effective.ZPhiZeta5
import M03Effective.F5Vec
import M03Effective.GowersU3F5
import M03Effective.BSGAndRuzsaFreiman

namespace M03Effective

/-! ============================================================================
    SECTION 1: SKEW-SYMMETRIC LINEAR ALGEBRA & DARBOUX DECOMPOSITION OVER F_5^n
    ============================================================================ -/

theorem dot_mulVec_skew {n : Nat} {A : Mat5 n} (hA : IsSkew A) (u v : Vec5 n) :
    dot u (mulVec A v) = -(dot v (mulVec A u)) := by
  rw [dot_mulVec_transpose, dot_comm]
  have ht : transpose A = fun i j => -(A i j) := by
    funext i j; unfold transpose
    have h := hA j i
    generalize A j i = a at h ⊢; generalize A i j = b at h ⊢
    revert a b h; decide
  have hmul : mulVec (transpose A) u = -(mulVec A u) := by
    rw [ht]; funext i
    simp only [vNeg_apply, mulVec]
    have hrow : (fun j => -(A i j)) = -(A i) := rfl
    rw [hrow, dot_neg_left]
  rw [hmul, dot_neg_right]

theorem dot_mulVec_skew_self {n : Nat} {A : Mat5 n} (hA : IsSkew A) (u : Vec5 n) :
    dot u (mulVec A u) = 0 := by
  have h := dot_mulVec_skew hA u u
  generalize dot u (mulVec A u) = a at h ⊢
  revert a h; decide

theorem pullbackMat_skew {m n : Nat} (Φ : LinEmb m n) {A : Mat5 n} (hA : IsSkew A) :
    IsSkew (LinEmb.pullbackMat Φ A) := by
  intro i j; unfold LinEmb.pullbackMat; exact dot_mulVec_skew hA _ _

/-- Helper: any linear functional `w : Vec5 n` pulled back along `Φ : LinEmb m n`. -/
def pullbackVec {m n : Nat} (Φ : LinEmb m n) (w : Vec5 n) : Vec5 m :=
  fun j => dot w (Φ.fn (stdBasis j))

theorem dot_pullbackVec {m n : Nat} (Φ : LinEmb m n) (w : Vec5 n) (z : Vec5 m) :
    dot (pullbackVec Φ w) z = dot w (Φ.fn z) := by
  have hcongr : ∀ {α : Type} (l : List α) (f1 f2 : α → Vec5 n) (init : Vec5 n),
      (∀ x ∈ l, f1 x = f2 x) → l.foldl (fun acc x => acc + f1 x) init = l.foldl (fun acc x => acc + f2 x) init := by
    intro α l f1 f2 init h
    induction l generalizing init with
    | nil => rfl
    | cons a t ih =>
      simp only [List.foldl_cons]
      rw [h a (List.mem_cons_self ..)]
      exact ih _ (fun x hx => h x (List.mem_cons_of_mem a hx))
  have hΦz : Φ.fn z = (List.finRange m).foldl (fun acc j => acc + vSmul (z j) (Φ.fn (stdBasis j))) 0 := by
    calc Φ.fn z
      _ = Φ.fn ((List.finRange m).foldl (fun acc j => acc + vSmul (z j) (stdBasis j)) 0) :=
          congrArg Φ.fn (LinEmb.vec_eq_sum_stdBasis z)
      _ = (List.finRange m).foldl (fun acc j => acc + Φ.fn (vSmul (z j) (stdBasis j))) 0 :=
          LinEmb.apply_foldl_add Φ _ _
      _ = (List.finRange m).foldl (fun acc j => acc + vSmul (z j) (Φ.fn (stdBasis j))) 0 :=
          hcongr (List.finRange m) _ _ 0 (fun j _ => Φ.map_smul (z j) (stdBasis j))
  have hdot_foldl : ∀ (l : List (Fin m)) (g : Fin m → Vec5 n),
      dot w (l.foldl (fun acc j => acc + g j) 0) = l.foldl (fun acc j => acc + dot w (g j)) 0 := by
    intro l g
    have hgen : ∀ init, dot w (l.foldl (fun acc j => acc + g j) init) =
        l.foldl (fun acc j => acc + dot w (g j)) (dot w init) := by
      induction l with
      | nil => intro _; rfl
      | cons a t ih => intro init; simp only [List.foldl_cons]; rw [ih, dot_add_right]
    rw [hgen 0, dot_zero_right]
  rw [hΦz, hdot_foldl]
  change (List.finRange m).foldl (fun acc j => acc + dot w (Φ.fn (stdBasis j)) * z j) 0 =
         (List.finRange m).foldl (fun acc j => acc + dot w (vSmul (z j) (Φ.fn (stdBasis j)))) 0
  have hcongr5 : ∀ (l : List (Fin m)) (f1 f2 : Fin m → Fin 5) (init : Fin 5),
      (∀ j ∈ l, f1 j = f2 j) → l.foldl (fun acc j => acc + f1 j) init = l.foldl (fun acc j => acc + f2 j) init := by
    intro l f1 f2 init h
    induction l generalizing init with
    | nil => rfl
    | cons a t ih =>
      simp only [List.foldl_cons, h a (List.mem_cons_self ..)]
      exact ih _ (fun j hj => h j (List.mem_cons_of_mem a hj))
  apply hcongr5 (List.finRange m) _ _ 0
  intro j _
  rw [dot_smul_right, f5_mul_comm]

/-- Dimension-cast helper for `Vec5` avoiding dependent elimination on `Eq.rec`. -/
private def castVec {a b : Nat} (h : a = b) (v : Vec5 a) : Vec5 b :=
  fun i => v ⟨i.val, h ▸ i.isLt⟩

private theorem castVec_castVec {a b : Nat} (h : a = b) (v : Vec5 a) :
    castVec h.symm (castVec h v) = v := rfl

private theorem castVec_castVec' {a b : Nat} (h : a = b) (v : Vec5 b) :
    castVec h (castVec h.symm v) = v := rfl

private theorem castVec_zero {a b : Nat} (h : a = b) : castVec h (0 : Vec5 a) = 0 := rfl

private theorem castVec_add {a b : Nat} (h : a = b) (u v : Vec5 a) :
    castVec h (u + v) = castVec h u + castVec h v := rfl

private theorem castVec_smul {a b : Nat} (h : a = b) (c : Fin 5) (u : Vec5 a) :
    castVec h (vSmul c u) = vSmul c (castVec h u) := rfl

/-- Bundled canonical Darboux isomorphism for a skew-symmetric matrix `A : Mat5 n`. -/
structure DarbouxIso (n k : Nat) (A : Mat5 n) where
  hk : 2 * k ≤ n
  toFun : Vec5 k × Vec5 k × Vec5 (n - 2 * k) → Vec5 n
  invFun : Vec5 n → Vec5 k × Vec5 k × Vec5 (n - 2 * k)
  left_inv : ∀ t, invFun (toFun t) = t
  right_inv : ∀ x, toFun (invFun x) = x
  map_zero : toFun (0, 0, 0) = 0
  map_add : ∀ a1 b1 c1 a2 b2 c2,
    toFun (a1 + a2, b1 + b2, c1 + c2) = toFun (a1, b1, c1) + toFun (a2, b2, c2)
  map_smul : ∀ s a b c,
    toFun (vSmul s a, vSmul s b, vSmul s c) = vSmul s (toFun (a, b, c))
  symplectic : ∀ x1 x2 x3 h1 h2 h3,
    dot (toFun (x1, x2, x3)) (mulVec A (toFun (h1, h2, h3))) = dot x1 h2 - dot x2 h1

theorem DarbouxIso.ker_mem {n k : Nat} {A : Mat5 n} (D : DarbouxIso n k A)
    (w : Vec5 (n - 2 * k)) : mulVec A (D.toFun (0, 0, w)) = 0 := by
  funext i
  have h1 : dot (stdBasis i) (mulVec A (D.toFun (0, 0, w))) = 0 := by
    have hri := D.right_inv (stdBasis i)
    rcases hri_eq : D.invFun (stdBasis i) with ⟨x1, x2, x3⟩
    rw [hri_eq] at hri
    rw [← hri, D.symplectic, dot_zero_right, dot_zero_right]
    decide
  rwa [dot_stdBasis_left] at h1

/-- **Exact Darboux Symplectic Decomposition over `F_5^n`:**
    Every skew-symmetric matrix `A : Mat5 n` admits `k` with `2*k ≤ n` and a linear
    isomorphism `D : DarbouxIso n k A` bringing `(x, h) ↦ xᵀ A h` into canonical
    Darboux form `dot x1 h2 - dot x2 h1` with kernel `{(0, 0, w)}`. -/
theorem darboux_decomposition_f5 : ∀ (n : Nat) (A : Mat5 n), IsSkew A →
    ∃ k : Nat, Nonempty (DarbouxIso n k A) := by
  intro n
  -- Strong induction on n (we step down by 2!)
  have hstrong : ∀ m : Nat, ∀ n ≤ m, ∀ (A : Mat5 n), IsSkew A →
      ∃ k : Nat, Nonempty (DarbouxIso n k A) := by
    intro m
    induction m with
    | zero =>
      intro n hnm A _
      have hn0 : n = 0 := by omega
      subst hn0
      refine ⟨0, ⟨{
        hk := by omega
        toFun := fun t => t.2.2
        invFun := fun x => (0, 0, x)
        left_inv := fun ⟨a, b, c⟩ => Prod.ext (by funext i; exact Fin.elim0 i)
          (Prod.ext (by funext i; exact Fin.elim0 i) rfl)
        right_inv := fun _ => rfl
        map_zero := rfl
        map_add := fun _ _ _ _ _ _ => rfl
        map_smul := fun _ _ _ _ => rfl
        symplectic := fun x1 x2 x3 h1 h2 h3 => by
          have hz : ∀ v : Vec5 0, v = 0 := fun v => by funext i; exact Fin.elim0 i
          change dot x3 (mulVec A h3) = dot x1 h2 - dot x2 h1
          rw [hz x3, hz x1, hz x2, dot_zero_left, dot_zero_left, dot_zero_left]; decide
      }⟩⟩
    | succ m ih =>
      intro n hnm A hA
      by_cases hall : ∀ u v : Vec5 n, dot u (mulVec A v) = 0
      · -- Zero skew-form: k = 0!
        refine ⟨0, ⟨{
          hk := by omega
          toFun := fun t => t.2.2
          invFun := fun x => (0, 0, x)
          left_inv := fun ⟨a, b, c⟩ => Prod.ext (by funext i; exact Fin.elim0 i)
            (Prod.ext (by funext i; exact Fin.elim0 i) rfl)
          right_inv := fun _ => rfl
          map_zero := rfl
          map_add := fun _ _ _ _ _ _ => rfl
          map_smul := fun _ _ _ _ => rfl
          symplectic := fun x1 x2 x3 h1 h2 h3 => by
            rw [hall]
            have hz : ∀ v : Vec5 0, v = 0 := fun v => by funext i; exact Fin.elim0 i
            rw [hz x1, hz x2, dot_zero_left, dot_zero_left]; decide
        }⟩⟩
      · -- Exists u, v with dot u (mulVec A v) ≠ 0 -> n ≥ 2!
        have hex : ∃ u v : Vec5 n, dot u (mulVec A v) ≠ 0 := by
          apply Classical.byContradiction; intro hno; apply hall
          intro u v; apply Classical.byContradiction; intro hne; exact hno ⟨u, v, hne⟩
        rcases hex with ⟨u, v0, huv0⟩
        let v := vSmul (inv5 (dot u (mulVec A v0))) v0
        have huv : dot u (mulVec A v) = 1 := by
          dsimp only [v]; rw [mulVec_smul, dot_smul_right, inv5_mul _ huv0]
        have hvu : dot v (mulVec A u) = -1 := by rw [dot_mulVec_skew hA, huv]
        have huu : dot u (mulVec A u) = 0 := dot_mulVec_skew_self hA u
        have hvv : dot v (mulVec A v) = 0 := dot_mulVec_skew_self hA v
        -- Prove n ≥ 2 (if n ≤ 1 then any 2 vectors are proportional -> dot u (A v) = 0!)
        have hn2 : 2 ≤ n := by
          by_cases hlt : n < 2
          · exfalso
            match n, hlt, A, hA, u, v, huv with
            | 0, _, _, _, u, _, huv =>
              have : u = 0 := by funext i; exact Fin.elim0 i
              rw [this, dot_zero_left] at huv; cases huv
            | 1, _, A, hA, u, v, huv =>
              have hA0 : A 0 0 = 0 := by
                have h := hA 0 0
                generalize A 0 0 = a at h ⊢; revert a h; decide
              have hz : dot u (mulVec A v) = 0 := by
                simp only [dot, mulVec, List.finRange_succ, List.finRange_zero, List.map_nil,
                           List.foldl_cons, List.foldl_nil, f5_zero_add]
                change u 0 * (A 0 0 * v 0) = 0
                rw [hA0, f5_zero_mul, f5_mul_zero]
              rw [hz] at huv; cases huv
          · omega
        -- Write n = n' + 2
        match n, hnm, hn2, A, hA, u, v, huv, hvu, huu, hvv with
        | n' + 2, hnm', _, A, hA, u, v, huv, hvu, huu, hvv =>
          -- Intersect ker (A u) and ker (A v) via two hyperplane_decompositions!
          have hAu_ne : mulVec A u ≠ 0 := fun hz => by
            rw [hz, dot_zero_right] at hvu; cases hvu
          rcases hyperplane_decomposition (mulVec A u) with ⟨Ψ1, r1, hΨ1ker, hΨ1r, hΨ1cov, _⟩
          have hr1_ne : dot (mulVec A u) r1 ≠ 0 := hΨ1r hAu_ne
          -- Pull back (mulVec A v) along Ψ1
          let w' : Vec5 (n' + 1) := pullbackVec Ψ1 (mulVec A v)
          have hw'_ne : w' ≠ 0 := by
            -- Since u ∈ ker(A u), u = Ψ1.fn u', and dot w' u' = dot (A v) u = -dot u (A v) = -1 ≠ 0
            rcases hΨ1cov u with ⟨c, u', hu'⟩
            have hd : dot (mulVec A u) u = c * dot (mulVec A u) r1 := by
              calc dot (mulVec A u) u
                _ = dot (mulVec A u) (vSmul c r1 + Ψ1.fn u') := congrArg (dot (mulVec A u)) hu'
                _ = c * dot (mulVec A u) r1 := by rw [dot_add_right, dot_smul_right, hΨ1ker u', f5_add_zero]
            have hdu : dot (mulVec A u) u = 0 := by rw [dot_comm]; exact huu
            rw [hdu] at hd
            have hc0 : c = 0 := by
              have := congrArg (fun t => t * inv5 (dot (mulVec A u) r1)) hd.symm
              simpa [f5_mul_assoc, mul_inv5 _ hr1_ne, f5_mul_one, f5_zero_mul] using this
            subst hc0; rw [vZero_smul, vZero_add] at hu'
            intro hwz
            have h0 : dot w' u' = 0 := by rw [hwz, dot_zero_left]
            rw [dot_pullbackVec, ← hu', dot_comm, huv] at h0
            cases h0
          rcases hyperplane_decomposition w' with ⟨Ψ2, r2, hΨ2ker, hΨ2r, hΨ2cov, _⟩
          have hr2_ne : dot w' r2 ≠ 0 := hΨ2r hw'_ne
          let Ψ : LinEmb n' (n' + 2) := Ψ1.comp Ψ2
          have hΨu : ∀ z : Vec5 n', dot u (mulVec A (Ψ.fn z)) = 0 := by
            intro z; rw [dot_mulVec_skew hA, dot_comm]
            have h0 := hΨ1ker (Ψ2.fn z)
            change -(dot (mulVec A u) (Ψ1.fn (Ψ2.fn z))) = 0
            rw [h0]; decide
          have hΨv : ∀ z : Vec5 n', dot v (mulVec A (Ψ.fn z)) = 0 := by
            intro z; rw [dot_mulVec_skew hA, dot_comm]
            have h0 := hΨ2ker z
            rw [dot_pullbackVec] at h0
            change -(dot (mulVec A v) (Ψ1.fn (Ψ2.fn z))) = 0
            rw [h0]; decide
          -- Every x : Vec5 (n' + 2) has a unique decomposition x = a • u + b • v + Ψ.fn z!
          have hsplit : ∀ x : Vec5 (n' + 2), ∃ z : Vec5 n',
              x = vSmul (-(dot v (mulVec A x))) u + vSmul (dot u (mulVec A x)) v + Ψ.fn z := by
            intro x
            let a := -(dot v (mulVec A x))
            let b := dot u (mulVec A x)
            let rem := x - (vSmul a u + vSmul b v)
            have hrem_u : dot (mulVec A u) rem = 0 := by
              rw [dot_comm, dot_mulVec_skew hA]
              have h1 : dot u (mulVec A rem) = 0 := by
                dsimp only [rem]
                rw [vSub_eq_add_neg, mulVec_add, mulVec_neg, mulVec_add, mulVec_smul, mulVec_smul,
                    dot_add_right, dot_neg_right, dot_add_right, dot_smul_right, dot_smul_right,
                    huu, huv, f5_mul_zero, f5_zero_add, f5_mul_one]
                dsimp only [b]; exact f5_add_neg _
              rw [h1]; decide
            have hrem_v : dot (mulVec A v) rem = 0 := by
              rw [dot_comm, dot_mulVec_skew hA]
              have h1 : dot v (mulVec A rem) = 0 := by
                dsimp only [rem]
                rw [vSub_eq_add_neg, mulVec_add, mulVec_neg, mulVec_add, mulVec_smul, mulVec_smul,
                    dot_add_right, dot_neg_right, dot_add_right, dot_smul_right, dot_smul_right,
                    hvu, hvv, f5_mul_zero, f5_add_zero]
                dsimp only [a]
                generalize dot v (mulVec A x) = t; revert t; decide
              rw [h1]; decide
            rcases hΨ1cov rem with ⟨c1, z1, hz1⟩
            have hc1 : c1 = 0 := by
              have hd : dot (mulVec A u) rem = c1 * dot (mulVec A u) r1 := by
                calc dot (mulVec A u) rem
                  _ = dot (mulVec A u) (vSmul c1 r1 + Ψ1.fn z1) := congrArg (dot (mulVec A u)) hz1
                  _ = c1 * dot (mulVec A u) r1 := by rw [dot_add_right, dot_smul_right, hΨ1ker z1, f5_add_zero]
              rw [hrem_u] at hd
              have := congrArg (fun t => t * inv5 (dot (mulVec A u) r1)) hd.symm
              simpa [f5_mul_assoc, mul_inv5 _ hr1_ne, f5_mul_one, f5_zero_mul] using this
            subst hc1; rw [vZero_smul, vZero_add] at hz1
            rcases hΨ2cov z1 with ⟨c2, z2, hz2⟩
            have hc2 : c2 = 0 := by
              have hd : dot w' z1 = c2 * dot w' r2 := by
                calc dot w' z1
                  _ = dot w' (vSmul c2 r2 + Ψ2.fn z2) := congrArg (dot w') hz2
                  _ = c2 * dot w' r2 := by rw [dot_add_right, dot_smul_right, hΨ2ker z2, f5_add_zero]
              have hdw : dot w' z1 = 0 := by rw [dot_pullbackVec, ← hz1]; exact hrem_v
              rw [hdw] at hd
              have := congrArg (fun t => t * inv5 (dot w' r2)) hd.symm
              simpa [f5_mul_assoc, mul_inv5 _ hr2_ne, f5_mul_one, f5_zero_mul] using this
            subst hc2; rw [vZero_smul, vZero_add] at hz2
            refine ⟨z2, ?_⟩
            have hΨeq : Ψ.fn z2 = rem := by change Ψ1.fn (Ψ2.fn z2) = rem; rw [← hz2, ← hz1]
            rw [hΨeq]; dsimp only [rem]; rw [vAdd_comm, vSub_add_cancel]
          have huniq : ∀ a1 b1 z1 a2 b2 z2,
              vSmul a1 u + vSmul b1 v + Ψ.fn z1 = vSmul a2 u + vSmul b2 v + Ψ.fn z2 →
              a1 = a2 ∧ b1 = b2 ∧ z1 = z2 := by
            intro a1 b1 z1 a2 b2 z2 heq
            have hb : b1 = b2 := by
              have h1 := congrArg (fun x => dot u (mulVec A x)) heq
              simp only [mulVec_add, mulVec_smul, dot_add_right, dot_smul_right,
                         huu, huv, hΨu, f5_mul_zero, f5_zero_add, f5_add_zero, f5_mul_one] at h1
              exact h1
            have ha : a1 = a2 := by
              have h1 := congrArg (fun x => dot v (mulVec A x)) heq
              simp only [mulVec_add, mulVec_smul, dot_add_right, dot_smul_right,
                         hvu, hvv, hΨv, f5_mul_zero, f5_add_zero] at h1
              generalize a1 = x1 at h1 ⊢; generalize a2 = x2 at h1 ⊢; revert x1 x2 h1; decide
            subst ha; subst hb
            have hz : Ψ.fn z1 = Ψ.fn z2 := by
              have := congrArg (fun x => x - (vSmul a1 u + vSmul b1 v)) heq
              simpa [vAdd_comm (vSmul a1 u + vSmul b1 v), vAdd_sub_cancel] using this
            exact ⟨rfl, rfl, Ψ.inj z1 z2 hz⟩
          -- Recurse on A' = pullbackMat Ψ A on n' ≤ m!
          let A' := LinEmb.pullbackMat Ψ A
          have hA' : IsSkew A' := pullbackMat_skew Ψ hA
          rcases ih n' (by omega) A' hA' with ⟨k', ⟨D'⟩⟩
          -- Assemble DarbouxIso (n' + 2) (k' + 1) A
          have hsub_eq : n' + 2 - 2 * (k' + 1) = n' - 2 * k' := by omega
          let projZ : Vec5 (n' + 2) → Vec5 n' := fun x => Classical.choose (hsplit x)
          have hprojZ : ∀ x, x = vSmul (-(dot v (mulVec A x))) u + vSmul (dot u (mulVec A x)) v + Ψ.fn (projZ x) :=
            fun x => Classical.choose_spec (hsplit x)
          let toF : Vec5 (k' + 1) × Vec5 (k' + 1) × Vec5 (n' + 2 - 2 * (k' + 1)) → Vec5 (n' + 2) :=
            fun t => vSmul (vHead t.1) u + vSmul (vHead t.2.1) v +
                     Ψ.fn (D'.toFun (vTail t.1, vTail t.2.1, castVec hsub_eq t.2.2))
          let invF : Vec5 (n' + 2) → Vec5 (k' + 1) × Vec5 (k' + 1) × Vec5 (n' + 2 - 2 * (k' + 1)) :=
            fun x =>
              let t' := D'.invFun (projZ x)
              (vCons (-(dot v (mulVec A x))) t'.1,
               vCons (dot u (mulVec A x)) t'.2.1,
               castVec hsub_eq.symm t'.2.2)
          refine ⟨k' + 1, ⟨{
            hk := by have := D'.hk; omega
            toFun := toF
            invFun := invF
            left_inv := fun ⟨x1, x2, x3⟩ => by
              dsimp only [invF, toF]
              have hfx := hprojZ (vSmul (vHead x1) u + vSmul (vHead x2) v +
                          Ψ.fn (D'.toFun (vTail x1, vTail x2, castVec hsub_eq x3)))
              rcases huniq _ _ _ _ _ _ hfx with ⟨ha, hb, hz⟩
              have ht' : D'.invFun (projZ (vSmul (vHead x1) u + vSmul (vHead x2) v +
                          Ψ.fn (D'.toFun (vTail x1, vTail x2, castVec hsub_eq x3)))) =
                         (vTail x1, vTail x2, castVec hsub_eq x3) := by
                rw [← hz, D'.left_inv]
              rw [ht', ← ha, ← hb]
              exact Prod.ext (vCons_vHead_vTail x1) (Prod.ext (vCons_vHead_vTail x2) (castVec_castVec hsub_eq x3))
            right_inv := fun x => by
              dsimp only [toF, invF]
              have hv1 : vHead (vCons (-(dot v (mulVec A x))) (D'.invFun (projZ x)).1) = -(dot v (mulVec A x)) := by
                simp [vHead, vCons]
              have hv2 : vHead (vCons (dot u (mulVec A x)) (D'.invFun (projZ x)).2.1) = dot u (mulVec A x) := by
                simp [vHead, vCons]
              have ht1 : vTail (vCons (-(dot v (mulVec A x))) (D'.invFun (projZ x)).1) = (D'.invFun (projZ x)).1 := by
                funext i; simp [vTail, vCons]
              have ht2 : vTail (vCons (dot u (mulVec A x)) (D'.invFun (projZ x)).2.1) = (D'.invFun (projZ x)).2.1 := by
                funext i; simp [vTail, vCons]
              rw [hv1, hv2, ht1, ht2, castVec_castVec' hsub_eq, D'.right_inv]
              exact (hprojZ x).symm
            map_zero := by
              dsimp only [toF]
              have hh : vHead (0 : Vec5 (k' + 1)) = 0 := rfl
              have ht : vTail (0 : Vec5 (k' + 1)) = 0 := rfl
              rw [hh, ht, castVec_zero hsub_eq, D'.map_zero, Ψ.map_zero, vZero_smul, vZero_smul, vAdd_zero, vAdd_zero]
            map_add := fun a1 b1 c1 a2 b2 c2 => by
              dsimp only [toF]
              have hh1 : vHead (a1 + a2) = vHead a1 + vHead a2 := rfl
              have hh2 : vHead (b1 + b2) = vHead b1 + vHead b2 := rfl
              have ht1 : vTail (a1 + a2) = vTail a1 + vTail a2 := rfl
              have ht2 : vTail (b1 + b2) = vTail b1 + vTail b2 := rfl
              rw [hh1, hh2, ht1, ht2, castVec_add hsub_eq, D'.map_add, Ψ.map_add, vAdd_smul, vAdd_smul]
              funext i; simp only [vAdd_apply]
              generalize (vSmul (vHead a1) u) i = p1; generalize (vSmul (vHead a2) u) i = p2
              generalize (vSmul (vHead b1) v) i = q1; generalize (vSmul (vHead b2) v) i = q2
              generalize (Ψ.fn (D'.toFun (vTail a1, vTail b1, castVec hsub_eq c1))) i = r1
              generalize (Ψ.fn (D'.toFun (vTail a2, vTail b2, castVec hsub_eq c2))) i = r2
              revert p1 p2 q1 q2 r1 r2; decide
            map_smul := fun s a b c => by
              dsimp only [toF]
              have hh1 : vHead (vSmul s a) = s * vHead a := rfl
              have hh2 : vHead (vSmul s b) = s * vHead b := rfl
              have ht1 : vTail (vSmul s a) = vSmul s (vTail a) := rfl
              have ht2 : vTail (vSmul s b) = vSmul s (vTail b) := rfl
              rw [hh1, hh2, ht1, ht2, castVec_smul hsub_eq, D'.map_smul, Ψ.map_smul, vSmul_add, vSmul_add, vSmul_smul, vSmul_smul]
            symplectic := fun x1 x2 x3 h1 h2 h3 => by
              dsimp only [toF]
              let zX := D'.toFun (vTail x1, vTail x2, castVec hsub_eq x3)
              let zH := D'.toFun (vTail h1, vTail h2, castVec hsub_eq h3)
              have hz_u : ∀ z : Vec5 n', dot (Ψ.fn z) (mulVec A u) = 0 := by
                intro z; rw [dot_mulVec_skew hA, hΨu z]; decide
              have hz_v : ∀ z : Vec5 n', dot (Ψ.fn z) (mulVec A v) = 0 := by
                intro z; rw [dot_mulVec_skew hA, hΨv z]; decide
              have hquad : dot (Ψ.fn zX) (mulVec A (Ψ.fn zH)) = dot (vTail x1) (vTail h2) - dot (vTail x2) (vTail h1) := by
                rw [← LinEmb.pullbackMat_quadForm Ψ A zX zH]
                exact D'.symplectic (vTail x1) (vTail x2) (castVec hsub_eq x3) (vTail h1) (vTail h2) (castVec hsub_eq h3)
              rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul,
                  dot_add_left, dot_add_left,
                  dot_add_right, dot_add_right, dot_add_right, dot_add_right, dot_add_right, dot_add_right,
                  dot_smul_left, dot_smul_left, dot_smul_left, dot_smul_left, dot_smul_left, dot_smul_left,
                  dot_smul_right, dot_smul_right, dot_smul_right, dot_smul_right, dot_smul_right, dot_smul_right,
                  huu, huv, hvu, hvv, hΨu, hΨv, hz_u, hz_v, hquad]
              have hdx : dot x1 h2 = vHead x1 * vHead h2 + dot (vTail x1) (vTail h2) := by
                conv => lhs; rw [← vCons_vHead_vTail x1, ← vCons_vHead_vTail h2]
                exact dot_vCons ..
              have hdy : dot x2 h1 = vHead x2 * vHead h1 + dot (vTail x2) (vTail h1) := by
                conv => lhs; rw [← vCons_vHead_vTail x2, ← vCons_vHead_vTail h1]
                exact dot_vCons ..
              rw [hdx, hdy]
              generalize vHead x1 = a1; generalize vHead x2 = a2
              generalize vHead h1 = b1; generalize vHead h2 = b2
              generalize dot (vTail x1) (vTail h2) = d1; generalize dot (vTail x2) (vTail h1) = d2
              revert a1 a2 b1 b2 d1 d2; decide
          }⟩⟩
  exact hstrong n n (Nat.le_refl n)

/-! ============================================================================
    SECTION 2: 5-LINE ELEMENTARY DARBOUX-PARSEVAL-CS SYMPLECTIC TWIRL BOUND
    ============================================================================ -/

/-- Helper: triple sum over `allVec5 k × allVec5 k × allVec5 r` equals sum over `allVec5 n`
    under any bijection `D : DarbouxIso n k A`. -/
theorem perm_darboux {n k : Nat} {A : Mat5 n} (D : DarbouxIso n k A) :
    ((allVec5 k).flatMap (fun a => (allVec5 k).flatMap (fun b =>
      (allVec5 (n - 2 * k)).map (fun c => D.toFun (a, b, c))))).Perm (allVec5 n) := by
  let pairs := (allVec5 k).flatMap (fun a => (allVec5 k).map (fun b => (a, b)))
  have h1 : (allVec5 k).flatMap (fun a => (allVec5 k).flatMap (fun b =>
      (allVec5 (n - 2 * k)).map (fun c => D.toFun (a, b, c)))) =
      pairs.flatMap (fun p => (allVec5 (n - 2 * k)).map (fun c => D.toFun (p.1, p.2, c))) := by
    have haux : ∀ l : List (Vec5 k),
        l.flatMap (fun a => (allVec5 k).flatMap (fun b => (allVec5 (n - 2 * k)).map (fun c => D.toFun (a, b, c)))) =
        (l.flatMap (fun a => (allVec5 k).map (fun b => (a, b)))).flatMap
          (fun p => (allVec5 (n - 2 * k)).map (fun c => D.toFun (p.1, p.2, c))) := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [List.flatMap_cons, List.flatMap_append, ih, List.flatMap_map]
    exact haux (allVec5 k)
  rw [h1]
  have hp_nd : pairs.Nodup := by
    have haux : ∀ l : List (Vec5 k), l.Nodup →
        (l.flatMap (fun a => (allVec5 k).map (fun b => (a, b)))).Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a t ih =>
        intro hnd; rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨(allVec5_nodup k).map (fun b => (a, b)) (fun _ _ hne h => hne (Prod.mk.inj h).2),
                ih hnd.2, ?_⟩
        intro p hp q hq heq; subst heq
        rcases List.mem_map.mp hp with ⟨b1, _, rfl⟩
        rcases List.mem_flatMap.mp hq with ⟨a2, ha2, hq2⟩
        rcases List.mem_map.mp hq2 with ⟨b2, _, hba⟩
        exact hnd.1 ((Prod.mk.inj hba).1 ▸ ha2)
    exact haux (allVec5 k) (allVec5_nodup k)
  apply perm_flatMap_of_bij pairs (allVec5 (n - 2 * k)) hp_nd (allVec5_nodup _)
    (fun p c => D.toFun (p.1, p.2, c))
  · intro x
    let t := D.invFun x
    refine ⟨(t.1, t.2.1), ?_, t.2.2, mem_allVec5 _ _, (D.right_inv x).symm⟩
    exact List.mem_flatMap.mpr ⟨t.1, mem_allVec5 k _, List.mem_map.mpr ⟨t.2.1, mem_allVec5 k _, rfl⟩⟩
  · intro p1 p2 c1 c2 heq
    have hinv := congrArg D.invFun heq
    rw [D.left_inv, D.left_inv] at hinv
    exact ⟨Prod.ext (Prod.mk.inj hinv).1 (Prod.mk.inj (Prod.mk.inj hinv).2).1,
           (Prod.mk.inj (Prod.mk.inj hinv).2).2⟩

theorem sumZPhi_darboux {n k : Nat} {A : Mat5 n} (D : DarbouxIso n k A) (g : Vec5 n → ZPhi) :
    ZPhi.sum (allVec5 n) g =
    ZPhi.sum (allVec5 k) (fun a => ZPhi.sum (allVec5 k) (fun b =>
      ZPhi.sum (allVec5 (n - 2 * k)) (fun c => g (D.toFun (a, b, c))))) := by
  have hflat : ∀ (l : List (Vec5 k)),
      ZPhi.sum (l.flatMap (fun a => (allVec5 k).flatMap (fun b =>
        (allVec5 (n - 2 * k)).map (fun c => D.toFun (a, b, c))))) g =
      ZPhi.sum l (fun a => ZPhi.sum (allVec5 k) (fun b =>
        ZPhi.sum (allVec5 (n - 2 * k)) (fun c => g (D.toFun (a, b, c))))) := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.flatMap_cons, ZPhi.sum_append, ZPhi.sum_cons, ih, sumZPhi_flatMap_map]
  rw [← hflat (allVec5 k)]
  exact (sumZPhi_perm (perm_darboux D) g).symm

theorem sumZeta5_darboux {n k : Nat} {A : Mat5 n} (D : DarbouxIso n k A) (g : Vec5 n → Zeta5) :
    Zeta5.sum (allVec5 n) g =
    Zeta5.sum (allVec5 k) (fun a => Zeta5.sum (allVec5 k) (fun b =>
      Zeta5.sum (allVec5 (n - 2 * k)) (fun c => g (D.toFun (a, b, c))))) := by
  have hflat : ∀ (l : List (Vec5 k)),
      Zeta5.sum (l.flatMap (fun a => (allVec5 k).flatMap (fun b =>
        (allVec5 (n - 2 * k)).map (fun c => D.toFun (a, b, c))))) g =
      Zeta5.sum l (fun a => Zeta5.sum (allVec5 k) (fun b =>
        Zeta5.sum (allVec5 (n - 2 * k)) (fun c => g (D.toFun (a, b, c))))) := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.flatMap_cons, Zeta5.sum_append, Zeta5.sum_cons, ih, sumZeta5_flatMap_map]
  rw [← hflat (allVec5 k)]
  exact (sumZeta5_perm (perm_darboux D) g).symm

/-- **5-Line Elementary Darboux-Parseval-Cauchy-Schwarz Symplectic Twirl Bound:**
    For ANY `M : Mat5 n`, `b : Vec5 n`, `f : Vec5 n → Int`, and Darboux decomposition
    `D : DarbouxIso n k (fun i j => M i j - M j i)` of rank `2*k`:
      `5^k * ∑_h W f h (mulVec M h + b) ≤ 5^n * (∑_x f(x)^2)^2`. -/
theorem symplectic_twirl_bound_f5 {n k : Nat} (M : Mat5 n) (b : Vec5 n) (f : Vec5 n → Int)
    (D : DarbouxIso n k (fun i j => M i j - M j i)) :
    ZPhi.ofNat (5 ^ k) * ZPhi.sum (allVec5 n) (fun h => W f h (mulVec M h + b)) ≤
    ZPhi.ofNat (5 ^ n) * (ZPhi.ofInt (sumInt (allVec5 n) (fun x => f x * f x)) *
                          ZPhi.ofInt (sumInt (allVec5 n) (fun x => f x * f x))) := by
  let A : Mat5 n := fun i j => M i j - M j i
  let S : Mat5 n := fun i j => 3 * (M i j + M j i)
  have hS : IsSym S := fun i j => by dsimp only [S]; rw [f5_add_comm]
  -- Algebraic decomposition: -(dot (M h + b) x) = 3*Q(x) - 3*Q(x+h) + 3*Q(h) - dot b x + 2*dot x (A h)
  have hphase : ∀ x h : Vec5 n,
      -(dot (mulVec M h + b) x) =
      3 * quadForm S h + (3 * quadForm S x - dot b x) + (-(3 * quadForm S (x + h))) +
      2 * dot x (mulVec A h) := by
    intro x h
    have hMdecomp : dot x (mulVec M h) = dot x (mulVec S h) + 3 * dot x (mulVec A h) := by
      have hvec : mulVec M h = mulVec S h + vSmul 3 (mulVec A h) := by
        funext i
        simp only [vAdd_apply, vSmul_apply, mulVec]
        rw [← dot_smul_left, ← dot_add_left]
        congr 1; funext j; simp only [vAdd_apply, vSmul_apply, S, A]
        generalize M i j = a; generalize M j i = c; revert a c; decide
      rw [hvec, dot_add_right, dot_smul_right]
    have hQdiff : quadForm S (x + h) = quadForm S x + 2 * dot x (mulVec S h) + quadForm S h :=
      quadForm_add hS x h
    rw [dot_add_left, dot_comm (mulVec M h) x, hMdecomp, hQdiff]
    generalize dot x (mulVec S h) = s1; generalize dot x (mulVec A h) = s2
    generalize quadForm S x = qx; generalize quadForm S h = qh; generalize dot b x = bx
    revert s1 s2 qx qh bx; decide
  -- Define g1, g2 in Darboux coordinates (x1, x2, x3)
  let r := n - 2 * k
  let g1 : Vec5 k → Vec5 k → Vec5 r → Zeta5 := fun x1 x2 x3 =>
    let x := D.toFun (x1, x2, x3)
    Zeta5.ofInt (f x) * Zeta5.omega (3 * quadForm S x - dot b x)
  let g2 : Vec5 k → Vec5 k → Vec5 r → Zeta5 := fun x1 x2 x3 =>
    let x := D.toFun (x1, x2, x3)
    Zeta5.ofInt (f x) * Zeta5.omega (-(3 * quadForm S x))
  let I : Vec5 k → Vec5 k → Vec5 r → Zeta5 := fun h1 h2 h3 =>
    Zeta5.sum (allVec5 k) (fun x1 => Zeta5.sum (allVec5 k) (fun x2 => Zeta5.sum (allVec5 r) (fun x3 =>
      g1 x1 x2 x3 * g2 (x1 + h1) (x2 + h2) (x3 + h3) *
      Zeta5.omega (2 * dot x1 h2 - 2 * dot x2 h1))))
  -- Step 1: Show W f (D.toFun (h1, h2, h3)) (M h + b) = normSq (I h1 h2 h3)
  have hW_eq_I : ∀ h1 h2 h3,
      W f (D.toFun (h1, h2, h3)) (mulVec M (D.toFun (h1, h2, h3)) + b) =
      Zeta5.normSq (I h1 h2 h3) := by
    intro h1 h2 h3
    let h := D.toFun (h1, h2, h3)
    unfold W dft
    have hdft_eq : Zeta5.sum (allVec5 n) (fun x => Zeta5.ofInt (deriv f h x) * Zeta5.omega (-(dot (mulVec M h + b) x))) =
        Zeta5.omega (3 * quadForm S h) * I h1 h2 h3 := by
      rw [sumZeta5_darboux D]
      dsimp only [I]
      rw [← Zeta5.sum_mul_left]; apply Zeta5.sum_congr; intro x1 _
      rw [← Zeta5.sum_mul_left]; apply Zeta5.sum_congr; intro x2 _
      rw [← Zeta5.sum_mul_left]; apply Zeta5.sum_congr; intro x3 _
      let x := D.toFun (x1, x2, x3)
      have hxh : x + h = D.toFun (x1 + h1, x2 + h2, x3 + h3) := (D.map_add x1 x2 x3 h1 h2 h3).symm
      have hsymp : 2 * dot x (mulVec A h) = 2 * dot x1 h2 - 2 * dot x2 h1 := by
        rw [D.symplectic]
        generalize dot x1 h2 = u; generalize dot x2 h1 = v; revert u v; decide
      unfold deriv
      dsimp only [g1, g2]
      rw [← hxh, hphase x h, hsymp, Zeta5.ofInt_mul,
          Zeta5.omega_add, Zeta5.omega_add, Zeta5.omega_add]
      -- Commutative rearrangement in Zeta5
      let p0 := Zeta5.omega (3 * quadForm S h)
      let p1 := Zeta5.omega (3 * quadForm S x - dot b x)
      let p2 := Zeta5.omega (-(3 * quadForm S (x + h)))
      let p3 := Zeta5.omega (2 * dot x1 h2 - 2 * dot x2 h1)
      let a1 := Zeta5.ofInt (f x)
      let a2 := Zeta5.ofInt (f (x + h))
      change (a1 * a2) * (((p0 * p1) * p2) * p3) = p0 * (((a1 * p1) * (a2 * p2)) * p3)
      rw [Zeta5.mul_assoc, Zeta5.mul_assoc, Zeta5.mul_assoc, Zeta5.mul_assoc,
          Zeta5.mul_left_comm a2 p0, Zeta5.mul_left_comm a1 p0,
          Zeta5.mul_left_comm a2 p1]
      simp only [Zeta5.mul_assoc]
    rw [hdft_eq, Zeta5.normSq_mul, Zeta5.normSq_omega, ZPhi.one_mul]
  -- Define partial DFT in 2nd coordinate: g1hat, g2hat
  let g1hat : Vec5 k → Vec5 k → Vec5 r → Zeta5 := fun x1 ζ x3 =>
    dft (fun x2 => g1 x1 x2 x3) ζ
  let g2hat : Vec5 k → Vec5 k → Vec5 r → Zeta5 := fun x1 ζ x3 =>
    dft (fun x2 => g2 x1 x2 x3) ζ
  -- Step 2: Express 5^k * I h1 h2 h3 as Fourier series in h2!
  let coeff2 : Vec5 k → Vec5 r → Vec5 k → Zeta5 := fun h1 h3 ξ =>
    Zeta5.sum (allVec5 k) (fun x1 => Zeta5.sum (allVec5 r) (fun x3 =>
      g1hat x1 (vSmul 2 x1 + vSmul 2 h1 - ξ) x3 * g2hat (x1 + h1) (ξ - vSmul 2 x1) (x3 + h3)))
  have hI_fourier : ∀ h1 h2 h3,
      Zeta5.ofInt (Int.ofNat (5 ^ k)) * I h1 h2 h3 =
      dft (fun ξ => coeff2 h1 h3 (-ξ)) h2 := by
    intro h1 h2 h3
    dsimp only [I]
    rw [← Zeta5.sum_mul_left]
    -- Apply Fourier inversion to g2 (x1+h1) (x2+h2) (x3+h3) inside the x2-sum!
    have hinner : ∀ x1 x3,
        Zeta5.ofInt (Int.ofNat (5 ^ k)) *
          Zeta5.sum (allVec5 k) (fun x2 =>
            g1 x1 x2 x3 * g2 (x1 + h1) (x2 + h2) (x3 + h3) * Zeta5.omega (2 * dot x1 h2 - 2 * dot x2 h1)) =
        Zeta5.sum (allVec5 k) (fun ξ =>
          (g1hat x1 (vSmul 2 x1 + vSmul 2 h1 - ξ) x3 * g2hat (x1 + h1) (ξ - vSmul 2 x1) (x3 + h3)) *
          Zeta5.omega (dot ξ h2)) := by
      intro x1 x3
      rw [← Zeta5.sum_mul_left]
      have hsub1 : Zeta5.sum (allVec5 k) (fun x2 =>
          Zeta5.ofInt (Int.ofNat (5 ^ k)) *
            (g1 x1 x2 x3 * g2 (x1 + h1) (x2 + h2) (x3 + h3) * Zeta5.omega (2 * dot x1 h2 - 2 * dot x2 h1))) =
          Zeta5.sum (allVec5 k) (fun x2 => Zeta5.sum (allVec5 k) (fun η =>
            (g1 x1 x2 x3 * Zeta5.omega (dot η x2 - 2 * dot x2 h1)) *
            (g2hat (x1 + h1) η (x3 + h3) * Zeta5.omega (dot η h2 + 2 * dot x1 h2)))) := by
        apply Zeta5.sum_congr; intro x2 _
        have hinv := (fourier_inversion_f5 (fun y2 => g2 (x1 + h1) y2 (x3 + h3)) (x2 + h2)).symm
        have hre : Zeta5.ofInt (Int.ofNat (5 ^ k)) *
            (g1 x1 x2 x3 * g2 (x1 + h1) (x2 + h2) (x3 + h3) * Zeta5.omega (2 * dot x1 h2 - 2 * dot x2 h1)) =
            (g1 x1 x2 x3 * Zeta5.omega (2 * dot x1 h2 - 2 * dot x2 h1)) *
            (Zeta5.ofInt (Int.ofNat (5 ^ k)) * g2 (x1 + h1) (x2 + h2) (x3 + h3)) := by
          let K := Zeta5.ofInt (Int.ofNat (5 ^ k))
          let a := g1 x1 x2 x3
          let b' := g2 (x1 + h1) (x2 + h2) (x3 + h3)
          let c := Zeta5.omega (2 * dot x1 h2 - 2 * dot x2 h1)
          change K * (a * b' * c) = (a * c) * (K * b')
          rw [Zeta5.mul_assoc a b' c, Zeta5.mul_comm b' c, ← Zeta5.mul_assoc a c b',
              Zeta5.mul_left_comm K (a * c) b', ← Zeta5.mul_assoc (a * c) K b']
        rw [hre, hinv, ← Zeta5.sum_mul_left]
        apply Zeta5.sum_congr; intro η _
        rw [dot_add_right, Zeta5.omega_add]
        have hph : Zeta5.omega (2 * dot x1 h2 - 2 * dot x2 h1) * (Zeta5.omega (dot η x2) * Zeta5.omega (dot η h2)) =
            Zeta5.omega (dot η x2 - 2 * dot x2 h1) * Zeta5.omega (dot η h2 + 2 * dot x1 h2) := by
          rw [← Zeta5.omega_add, ← Zeta5.omega_add, ← Zeta5.omega_add]
          congr 1
          generalize dot x1 h2 = a; generalize dot x2 h1 = c
          generalize dot η x2 = d; generalize dot η h2 = e
          revert a c d e; decide
        have hre2 : (g1 x1 x2 x3 * Zeta5.omega (2 * dot x1 h2 - 2 * dot x2 h1)) *
            (g2hat (x1 + h1) η (x3 + h3) * (Zeta5.omega (dot η x2) * Zeta5.omega (dot η h2))) =
            g1 x1 x2 x3 * g2hat (x1 + h1) η (x3 + h3) *
            (Zeta5.omega (2 * dot x1 h2 - 2 * dot x2 h1) * (Zeta5.omega (dot η x2) * Zeta5.omega (dot η h2))) := by
          rw [Zeta5.mul_assoc, Zeta5.mul_left_comm (Zeta5.omega _) (g2hat ..), ← Zeta5.mul_assoc]
        rw [hre2, hph]
        rw [Zeta5.mul_assoc, Zeta5.mul_left_comm (g2hat ..) (Zeta5.omega (dot η x2 - 2 * dot x2 h1)),
            ← Zeta5.mul_assoc, Zeta5.mul_assoc]
      rw [hsub1, Zeta5.sum_comm]
      have hsub2 : Zeta5.sum (allVec5 k) (fun η => Zeta5.sum (allVec5 k) (fun x2 =>
          (g1 x1 x2 x3 * Zeta5.omega (dot η x2 - 2 * dot x2 h1)) *
          (g2hat (x1 + h1) η (x3 + h3) * Zeta5.omega (dot η h2 + 2 * dot x1 h2)))) =
          Zeta5.sum (allVec5 k) (fun η =>
            (g1hat x1 (vSmul 2 h1 - η) x3 * g2hat (x1 + h1) η (x3 + h3)) *
            Zeta5.omega (dot (η + vSmul 2 x1) h2)) := by
        apply Zeta5.sum_congr; intro η _
        rw [Zeta5.sum_mul_right]
        have hd1 : Zeta5.sum (allVec5 k) (fun x2 => g1 x1 x2 x3 * Zeta5.omega (dot η x2 - 2 * dot x2 h1)) =
            g1hat x1 (vSmul 2 h1 - η) x3 := by
          dsimp only [g1hat, dft]
          apply Zeta5.sum_congr; intro x2 _
          congr 2
          rw [dot_sub_left, dot_smul_left, dot_comm h1 x2]
          generalize dot η x2 = a; generalize dot x2 h1 = c; revert a c; decide
        have hd2 : dot η h2 + 2 * dot x1 h2 = dot (η + vSmul 2 x1) h2 := by
          rw [dot_add_left, dot_smul_left]
        rw [hd1, hd2, Zeta5.mul_assoc]
      rw [hsub2]
      -- Shift η = ξ - 2•x1 (bijection on Vec5 k!)
      rw [← sumZeta5_add_right (-(vSmul 2 x1)) (fun η =>
        (g1hat x1 (vSmul 2 h1 - η) x3 * g2hat (x1 + h1) η (x3 + h3)) *
        Zeta5.omega (dot (η + vSmul 2 x1) h2))]
      apply Zeta5.sum_congr; intro ξ _
      have e1 : ξ + -(vSmul 2 x1) = ξ - vSmul 2 x1 := (vSub_eq_add_neg ..).symm
      have e2 : vSmul 2 h1 - (ξ - vSmul 2 x1) = vSmul 2 x1 + vSmul 2 h1 - ξ := by
        funext i; simp only [vSub_apply, vAdd_apply, vSmul_apply]
        generalize h1 i = a; generalize ξ i = c; generalize x1 i = d; revert a c d; decide
      have e3 : (ξ - vSmul 2 x1) + vSmul 2 x1 = ξ := vSub_add_cancel ξ (vSmul 2 x1)
      rw [e1, e2, e3]
    have hpull : Zeta5.sum (allVec5 k) (fun x1 => Zeta5.ofInt (Int.ofNat (5 ^ k)) *
        Zeta5.sum (allVec5 k) (fun x2 => Zeta5.sum (allVec5 r) (fun x3 =>
          g1 x1 x2 x3 * g2 (x1 + h1) (x2 + h2) (x3 + h3) * Zeta5.omega (2 * dot x1 h2 - 2 * dot x2 h1)))) =
        Zeta5.sum (allVec5 k) (fun x1 => Zeta5.sum (allVec5 r) (fun x3 =>
          Zeta5.sum (allVec5 k) (fun ξ =>
            (g1hat x1 (vSmul 2 x1 + vSmul 2 h1 - ξ) x3 * g2hat (x1 + h1) (ξ - vSmul 2 x1) (x3 + h3)) *
            Zeta5.omega (dot ξ h2)))) := by
      apply Zeta5.sum_congr; intro x1 _
      rw [Zeta5.sum_comm, ← Zeta5.sum_mul_left]
      exact Zeta5.sum_congr (fun x3 _ => hinner x1 x3)
    rw [hpull]
    -- Pull ξ to the outside and negate ξ ↦ -ξ to match dft definition
    have houter : Zeta5.sum (allVec5 k) (fun x1 => Zeta5.sum (allVec5 r) (fun x3 =>
        Zeta5.sum (allVec5 k) (fun ξ =>
          (g1hat x1 (vSmul 2 x1 + vSmul 2 h1 - ξ) x3 * g2hat (x1 + h1) (ξ - vSmul 2 x1) (x3 + h3)) *
          Zeta5.omega (dot ξ h2)))) =
        Zeta5.sum (allVec5 k) (fun ξ => coeff2 h1 h3 ξ * Zeta5.omega (dot ξ h2)) := by
      have s1 : ∀ x1, Zeta5.sum (allVec5 r) (fun x3 => Zeta5.sum (allVec5 k) (fun ξ =>
          (g1hat x1 (vSmul 2 x1 + vSmul 2 h1 - ξ) x3 * g2hat (x1 + h1) (ξ - vSmul 2 x1) (x3 + h3)) *
          Zeta5.omega (dot ξ h2))) =
          Zeta5.sum (allVec5 k) (fun ξ => Zeta5.sum (allVec5 r) (fun x3 =>
            (g1hat x1 (vSmul 2 x1 + vSmul 2 h1 - ξ) x3 * g2hat (x1 + h1) (ξ - vSmul 2 x1) (x3 + h3)) *
            Zeta5.omega (dot ξ h2))) := fun _ => Zeta5.sum_comm ..
      rw [Zeta5.sum_congr (fun x1 _ => s1 x1), Zeta5.sum_comm]
      apply Zeta5.sum_congr; intro ξ _
      dsimp only [coeff2]
      rw [← Zeta5.sum_mul_right]
      apply Zeta5.sum_congr; intro x1 _
      rw [← Zeta5.sum_mul_right]
    rw [houter]
    rw [← sumZeta5_bij (fun ξ => -ξ) (fun ξ => -ξ) vNeg_neg vNeg_neg]
    unfold dft
    apply Zeta5.sum_congr; intro ξ _
    rw [dot_comm h2 ξ, dot_neg_left]
  -- Step 3: Parseval in h2 -> 5^k * ∑_{h2} |I(h1,h2,h3)|^2 = ∑_ξ |coeff2 h1 h3 ξ|^2
  have hpars_h2 : ∀ h1 h3,
      ZPhi.ofNat (5 ^ k) * ZPhi.sum (allVec5 k) (fun h2 => Zeta5.normSq (I h1 h2 h3)) =
      ZPhi.sum (allVec5 k) (fun ξ => Zeta5.normSq (coeff2 h1 h3 ξ)) := by
    intro h1 h3
    have h1eq : ZPhi.ofNat (5 ^ k) * (ZPhi.ofNat (5 ^ k) * ZPhi.sum (allVec5 k) (fun h2 => Zeta5.normSq (I h1 h2 h3))) =
        ZPhi.sum (allVec5 k) (fun h2 => Zeta5.normSq (dft (fun ξ => coeff2 h1 h3 (-ξ)) h2)) := by
      rw [← ZPhi.mul_assoc, ← ZPhi.sum_mul_left]
      apply ZPhi.sum_congr; intro h2 _
      rw [← hI_fourier h1 h2 h3, Zeta5.normSq_mul, Zeta5.normSq_ofInt, ZPhi.ofNat_eq_ofInt, ← ZPhi.ofInt_mul]
    rw [parseval_f5] at h1eq
    have hneg : ZPhi.sum (allVec5 k) (fun ξ => Zeta5.normSq (coeff2 h1 h3 (-ξ))) =
        ZPhi.sum (allVec5 k) (fun ξ => Zeta5.normSq (coeff2 h1 h3 ξ)) :=
      sumZPhi_bij (fun ξ => -ξ) (fun ξ => -ξ) vNeg_neg vNeg_neg (fun ξ => Zeta5.normSq (coeff2 h1 h3 ξ))
    rw [hneg] at h1eq
    have h5k : ZPhi.ofNat (5 ^ k) = ZPhi.ofInt (Int.ofNat (5 ^ k)) := ZPhi.ofNat_eq_ofInt _
    rw [h5k] at h1eq
    have hne : ((5 ^ k : Nat) : Int) ≠ 0 := by
      have := Nat.pow_pos (a := 5) (n := k) (by omega); omega
    apply ZPhi.ext
    · have ha := congrArg ZPhi.a h1eq; simp [ZPhi.ofNat, ZPhi.ofInt] at ha ⊢; exact Int.eq_of_mul_eq_mul_left hne ha
    · have hb := congrArg ZPhi.b h1eq; simp [ZPhi.ofNat, ZPhi.ofInt] at hb ⊢; exact Int.eq_of_mul_eq_mul_left hne hb
  -- Step 4: Cauchy-Schwarz in (x1, x3) on coeff2 h1 h3 ξ
  let xPairs := (allVec5 k).flatMap (fun x1 => (allVec5 r).map (fun x3 => (x1, x3)))
  have hcs_coeff : ∀ h1 h3 ξ,
      Zeta5.normSq (coeff2 h1 h3 ξ) ≤
      ZPhi.sum (allVec5 k) (fun x1 => ZPhi.sum (allVec5 r) (fun x3 =>
        Zeta5.normSq (g1hat x1 (vSmul 2 x1 + vSmul 2 h1 - ξ) x3))) *
      ZPhi.sum (allVec5 k) (fun y1 => ZPhi.sum (allVec5 r) (fun y3 =>
        Zeta5.normSq (g2hat (y1 + h1) (ξ - vSmul 2 y1) y3))) := by
    intro h1 h3 ξ
    have hcf : coeff2 h1 h3 ξ =
        Zeta5.sum xPairs (fun p =>
          g1hat p.1 (vSmul 2 p.1 + vSmul 2 h1 - ξ) p.2 *
          Zeta5.conj (Zeta5.conj (g2hat (p.1 + h1) (ξ - vSmul 2 p.1) (p.2 + h3)))) := by
      dsimp only [coeff2, xPairs]
      rw [sumZeta5_flatMap_map]
      apply Zeta5.sum_congr; intro x1 _; apply Zeta5.sum_congr; intro x3 _
      rw [Zeta5.conj_conj]
    rw [hcf]
    have hcs := Zeta5.cauchy_schwarz xPairs
      (fun p => g1hat p.1 (vSmul 2 p.1 + vSmul 2 h1 - ξ) p.2)
      (fun p => Zeta5.conj (g2hat (p.1 + h1) (ξ - vSmul 2 p.1) (p.2 + h3)))
    dsimp only [xPairs] at hcs
    rw [sumZPhi_flatMap_map, sumZPhi_flatMap_map] at hcs
    have h2eq : ZPhi.sum (allVec5 k) (fun y1 => ZPhi.sum (allVec5 r) (fun y3 =>
        Zeta5.normSq (Zeta5.conj (g2hat (y1 + h1) (ξ - vSmul 2 y1) (y3 + h3))))) =
        ZPhi.sum (allVec5 k) (fun y1 => ZPhi.sum (allVec5 r) (fun y3 =>
          Zeta5.normSq (g2hat (y1 + h1) (ξ - vSmul 2 y1) y3))) := by
      apply ZPhi.sum_congr; intro y1 _
      rw [ZPhi.sum_congr (fun y3 _ => Zeta5.normSq_conj _)]
      exact sumZPhi_add_right h3 (fun y3 => Zeta5.normSq (g2hat (y1 + h1) (ξ - vSmul 2 y1) y3))
    rwa [h2eq] at hcs
  -- Step 5: Exact bijection (y1, h1, ξ) ↦ (b1, α, β) for fixed x1!
  have hbij_3 : ∀ x1 : Vec5 k, ∀ (F : Vec5 k → Vec5 k → Vec5 k → ZPhi),
      ZPhi.sum (allVec5 k) (fun h1 => ZPhi.sum (allVec5 k) (fun ξ => ZPhi.sum (allVec5 k) (fun y1 =>
        F (y1 + h1) (vSmul 2 x1 + vSmul 2 h1 - ξ) (ξ - vSmul 2 y1)))) =
      ZPhi.sum (allVec5 k) (fun b1 => ZPhi.sum (allVec5 k) (fun α => ZPhi.sum (allVec5 k) (fun β =>
        F b1 α β))) := by
    intro x1 F
    -- Prove bijection on triple list all3 := allVec5 k × allVec5 k × allVec5 k
    let all3 := (allVec5 k).flatMap (fun a => (allVec5 k).flatMap (fun b => (allVec5 k).map (fun c => (a, b, c))))
    let fwd : Vec5 k × Vec5 k × Vec5 k → Vec5 k × Vec5 k × Vec5 k := fun t =>
      (t.2.2 + t.1, vSmul 2 x1 + vSmul 2 t.1 - t.2.1, t.2.1 - vSmul 2 t.2.2)
    let bwd : Vec5 k × Vec5 k × Vec5 k → Vec5 k × Vec5 k × Vec5 k := fun t =>
      let b1 := t.1; let α := t.2.1; let β := t.2.2
      let d := vSmul 3 (α + β) - x1
      let h1 := vSmul 3 (b1 + d)
      let y1 := vSmul 3 (b1 - d)
      let ξ := β + vSmul 2 y1
      (h1, ξ, y1)
    have hfb : ∀ t, bwd (fwd t) = t := by
      intro ⟨h1, ξ, y1⟩
      apply Prod.ext
      · funext i; simp only [bwd, fwd, vAdd_apply, vSub_apply, vSmul_apply]
        generalize x1 i = x; generalize h1 i = a; generalize ξ i = b; generalize y1 i = c
        revert x a b c; decide
      · apply Prod.ext
        · funext i; simp only [bwd, fwd, vAdd_apply, vSub_apply, vSmul_apply]
          generalize x1 i = x; generalize h1 i = a; generalize ξ i = b; generalize y1 i = c
          revert x a b c; decide
        · funext i; simp only [bwd, fwd, vAdd_apply, vSub_apply, vSmul_apply]
          generalize x1 i = x; generalize h1 i = a; generalize ξ i = b; generalize y1 i = c
          revert x a b c; decide
    have hbf : ∀ t, fwd (bwd t) = t := by
      intro ⟨b1, α, β⟩
      apply Prod.ext
      · funext i; simp only [bwd, fwd, vAdd_apply, vSub_apply, vSmul_apply]
        generalize x1 i = x; generalize b1 i = a; generalize α i = b; generalize β i = c
        revert x a b c; decide
      · apply Prod.ext
        · funext i; simp only [bwd, fwd, vAdd_apply, vSub_apply, vSmul_apply]
          generalize x1 i = x; generalize b1 i = a; generalize α i = b; generalize β i = c
          revert x a b c; decide
        · funext i; simp only [bwd, fwd, vAdd_apply, vSub_apply, vSmul_apply]
          generalize x1 i = x; generalize b1 i = a; generalize α i = b; generalize β i = c
          revert x a b c; decide
    have hall3_nd : all3.Nodup := by
      have h2 : ∀ a : Vec5 k, ((allVec5 k).flatMap (fun b => (allVec5 k).map (fun c => (a, b, c)))).Nodup := by
        intro a
        have aux : ∀ l : List (Vec5 k), l.Nodup → (l.flatMap (fun b => (allVec5 k).map (fun c => (a, b, c)))).Nodup := by
          intro l; induction l with
          | nil => intro _; exact List.nodup_nil
          | cons b t ih =>
            intro hnd; rw [List.nodup_cons] at hnd; rw [List.flatMap_cons, List.nodup_append]
            refine ⟨(allVec5_nodup k).map _ (fun _ _ hne h => hne (Prod.mk.inj (Prod.mk.inj h).2).2),
                    ih hnd.2, ?_⟩
            intro p hp q hq heq; subst heq
            rcases List.mem_map.mp hp with ⟨c1, _, rfl⟩
            rcases List.mem_flatMap.mp hq with ⟨b2, hb2, hq2⟩
            rcases List.mem_map.mp hq2 with ⟨c2, _, hba⟩
            exact hnd.1 ((Prod.mk.inj (Prod.mk.inj hba).2).1 ▸ hb2)
        exact aux (allVec5 k) (allVec5_nodup k)
      have aux : ∀ l : List (Vec5 k), l.Nodup →
          (l.flatMap (fun a => (allVec5 k).flatMap (fun b => (allVec5 k).map (fun c => (a, b, c))))).Nodup := by
        intro l; induction l with
        | nil => intro _; exact List.nodup_nil
        | cons a t ih =>
          intro hnd; rw [List.nodup_cons] at hnd; rw [List.flatMap_cons, List.nodup_append]
          refine ⟨h2 a, ih hnd.2, ?_⟩
          intro p hp q hq heq; subst heq
          rcases List.mem_flatMap.mp hp with ⟨b1, _, hp1⟩
          rcases List.mem_map.mp hp1 with ⟨c1, _, rfl⟩
          rcases List.mem_flatMap.mp hq with ⟨a2, ha2, hq1⟩
          rcases List.mem_flatMap.mp hq1 with ⟨b2, _, hq2⟩
          rcases List.mem_map.mp hq2 with ⟨c2, _, hba⟩
          exact hnd.1 ((Prod.mk.inj hba).1 ▸ ha2)
      exact aux (allVec5 k) (allVec5_nodup k)
    have hall3_mem : ∀ t : Vec5 k × Vec5 k × Vec5 k, t ∈ all3 := fun ⟨a, b, c⟩ =>
      List.mem_flatMap.mpr ⟨a, mem_allVec5 k _,
        List.mem_flatMap.mpr ⟨b, mem_allVec5 k _, List.mem_map.mpr ⟨c, mem_allVec5 k _, rfl⟩⟩⟩
    have hperm : (all3.map fwd).Perm all3 := by
      apply perm_of_nodup_iff
      · exact hall3_nd.map fwd (fun t1 t2 hne h => hne (by rw [← hfb t1, ← hfb t2, h]))
      · exact hall3_nd
      · intro t; constructor
        · intro _; exact hall3_mem t
        · intro _; exact List.mem_map.mpr ⟨bwd t, hall3_mem _, hbf t⟩
    have hsum3 : ∀ G : Vec5 k × Vec5 k × Vec5 k → ZPhi,
        ZPhi.sum all3 G =
        ZPhi.sum (allVec5 k) (fun a => ZPhi.sum (allVec5 k) (fun b => ZPhi.sum (allVec5 k) (fun c => G (a, b, c)))) := by
      intro G
      have aux : ∀ l : List (Vec5 k),
          ZPhi.sum (l.flatMap (fun a => (allVec5 k).flatMap (fun b => (allVec5 k).map (fun c => (a, b, c))))) G =
          ZPhi.sum l (fun a => ZPhi.sum (allVec5 k) (fun b => ZPhi.sum (allVec5 k) (fun c => G (a, b, c)))) := by
        intro l; induction l with
        | nil => rfl
        | cons a t ih =>
          simp only [List.flatMap_cons, ZPhi.sum_append, ZPhi.sum_cons, ih, sumZPhi_flatMap_map]
      exact aux (allVec5 k)
    have heq := sumZPhi_perm hperm (fun t => F t.1 t.2.1 t.2.2)
    rw [ZPhi.sum_map, hsum3, hsum3] at heq
    exact heq
  -- Combine Steps 1-5 and apply Parseval in α and β!
  rw [sumZPhi_darboux D]
  rw [← ZPhi.sum_mul_left]
  have hL : ZPhi.sum (allVec5 k) (fun h1 => ZPhi.ofNat (5 ^ k) *
      ZPhi.sum (allVec5 k) (fun h2 => ZPhi.sum (allVec5 r) (fun h3 =>
        W f (D.toFun (h1, h2, h3)) (mulVec M (D.toFun (h1, h2, h3)) + b)))) =
      ZPhi.sum (allVec5 k) (fun h1 => ZPhi.sum (allVec5 r) (fun h3 =>
        ZPhi.sum (allVec5 k) (fun ξ => Zeta5.normSq (coeff2 h1 h3 ξ)))) := by
    apply ZPhi.sum_congr; intro h1 _
    rw [ZPhi.sum_comm, ← ZPhi.sum_mul_left]
    apply ZPhi.sum_congr; intro h3 _
    rw [← hpars_h2 h1 h3]
    congr 1
    exact ZPhi.sum_congr (fun h2 _ => hW_eq_I h1 h2 h3)
  rw [hL]
  -- Apply hcs_coeff and sum over h3 (gives factor 5^r)
  have hstep_cs : ZPhi.sum (allVec5 k) (fun h1 => ZPhi.sum (allVec5 r) (fun h3 =>
      ZPhi.sum (allVec5 k) (fun ξ => Zeta5.normSq (coeff2 h1 h3 ξ)))) ≤
      ZPhi.ofNat (5 ^ r) *
      ZPhi.sum (allVec5 k) (fun h1 => ZPhi.sum (allVec5 k) (fun ξ =>
        ZPhi.sum (allVec5 k) (fun x1 => ZPhi.sum (allVec5 r) (fun x3 =>
          Zeta5.normSq (g1hat x1 (vSmul 2 x1 + vSmul 2 h1 - ξ) x3))) *
        ZPhi.sum (allVec5 k) (fun y1 => ZPhi.sum (allVec5 r) (fun y3 =>
          Zeta5.normSq (g2hat (y1 + h1) (ξ - vSmul 2 y1) y3))))) := by
    rw [← ZPhi.sum_mul_left]
    apply ZPhi.sum_le_sum; intro h1 _
    have hc : ZPhi.sum (allVec5 r) (fun _ =>
        ZPhi.sum (allVec5 k) (fun ξ =>
          ZPhi.sum (allVec5 k) (fun x1 => ZPhi.sum (allVec5 r) (fun x3 =>
            Zeta5.normSq (g1hat x1 (vSmul 2 x1 + vSmul 2 h1 - ξ) x3))) *
          ZPhi.sum (allVec5 k) (fun y1 => ZPhi.sum (allVec5 r) (fun y3 =>
            Zeta5.normSq (g2hat (y1 + h1) (ξ - vSmul 2 y1) y3))))) =
        ZPhi.ofNat (5 ^ r) *
        ZPhi.sum (allVec5 k) (fun ξ =>
          ZPhi.sum (allVec5 k) (fun x1 => ZPhi.sum (allVec5 r) (fun x3 =>
            Zeta5.normSq (g1hat x1 (vSmul 2 x1 + vSmul 2 h1 - ξ) x3))) *
          ZPhi.sum (allVec5 k) (fun y1 => ZPhi.sum (allVec5 r) (fun y3 =>
            Zeta5.normSq (g2hat (y1 + h1) (ξ - vSmul 2 y1) y3)))) := by
      rw [ZPhi.sum_const, allVec5_length]
    rw [← hc]
    apply ZPhi.sum_le_sum; intro h3 _
    exact ZPhi.sum_le_sum (fun ξ _ => hcs_coeff h1 h3 ξ)
  -- Expand product, pull out x1, apply hbij_3 x1, and evaluate via Parseval!
  have hRHS_eq :
      ZPhi.sum (allVec5 k) (fun h1 => ZPhi.sum (allVec5 k) (fun ξ =>
        ZPhi.sum (allVec5 k) (fun x1 => ZPhi.sum (allVec5 r) (fun x3 =>
          Zeta5.normSq (g1hat x1 (vSmul 2 x1 + vSmul 2 h1 - ξ) x3))) *
        ZPhi.sum (allVec5 k) (fun y1 => ZPhi.sum (allVec5 r) (fun y3 =>
          Zeta5.normSq (g2hat (y1 + h1) (ξ - vSmul 2 y1) y3))))) =
      ZPhi.sum (allVec5 k) (fun x1 =>
        ZPhi.sum (allVec5 k) (fun α => ZPhi.sum (allVec5 r) (fun x3 => Zeta5.normSq (g1hat x1 α x3)))) *
      ZPhi.sum (allVec5 k) (fun b1 =>
        ZPhi.sum (allVec5 k) (fun β => ZPhi.sum (allVec5 r) (fun y3 => Zeta5.normSq (g2hat b1 β y3)))) := by
    let P1 : Vec5 k → Vec5 k → ZPhi := fun x1 α =>
      ZPhi.sum (allVec5 r) (fun x3 => Zeta5.normSq (g1hat x1 α x3))
    let P2 : Vec5 k → Vec5 k → ZPhi := fun b1 β =>
      ZPhi.sum (allVec5 r) (fun y3 => Zeta5.normSq (g2hat b1 β y3))
    change ZPhi.sum (allVec5 k) (fun h1 => ZPhi.sum (allVec5 k) (fun ξ =>
        ZPhi.sum (allVec5 k) (fun x1 => P1 x1 (vSmul 2 x1 + vSmul 2 h1 - ξ)) *
        ZPhi.sum (allVec5 k) (fun y1 => P2 (y1 + h1) (ξ - vSmul 2 y1)))) =
      ZPhi.sum (allVec5 k) (fun x1 => ZPhi.sum (allVec5 k) (fun α => P1 x1 α)) *
      ZPhi.sum (allVec5 k) (fun b1 => ZPhi.sum (allVec5 k) (fun β => P2 b1 β))
    have h1 : ZPhi.sum (allVec5 k) (fun h1 => ZPhi.sum (allVec5 k) (fun ξ =>
        ZPhi.sum (allVec5 k) (fun x1 => P1 x1 (vSmul 2 x1 + vSmul 2 h1 - ξ)) *
        ZPhi.sum (allVec5 k) (fun y1 => P2 (y1 + h1) (ξ - vSmul 2 y1)))) =
        ZPhi.sum (allVec5 k) (fun x1 =>
          ZPhi.sum (allVec5 k) (fun h1 => ZPhi.sum (allVec5 k) (fun ξ => ZPhi.sum (allVec5 k) (fun y1 =>
            P1 x1 (vSmul 2 x1 + vSmul 2 h1 - ξ) * P2 (y1 + h1) (ξ - vSmul 2 y1))))) := by
      have stepA : ∀ h1, ZPhi.sum (allVec5 k) (fun ξ =>
          ZPhi.sum (allVec5 k) (fun x1 => P1 x1 (vSmul 2 x1 + vSmul 2 h1 - ξ)) *
          ZPhi.sum (allVec5 k) (fun y1 => P2 (y1 + h1) (ξ - vSmul 2 y1))) =
          ZPhi.sum (allVec5 k) (fun x1 => ZPhi.sum (allVec5 k) (fun ξ => ZPhi.sum (allVec5 k) (fun y1 =>
            P1 x1 (vSmul 2 x1 + vSmul 2 h1 - ξ) * P2 (y1 + h1) (ξ - vSmul 2 y1)))) := by
        intro h1
        have e1 : ∀ ξ,
            ZPhi.sum (allVec5 k) (fun x1 => P1 x1 (vSmul 2 x1 + vSmul 2 h1 - ξ)) *
            ZPhi.sum (allVec5 k) (fun y1 => P2 (y1 + h1) (ξ - vSmul 2 y1)) =
            ZPhi.sum (allVec5 k) (fun x1 => ZPhi.sum (allVec5 k) (fun y1 =>
              P1 x1 (vSmul 2 x1 + vSmul 2 h1 - ξ) * P2 (y1 + h1) (ξ - vSmul 2 y1))) := by
          intro ξ
          rw [← ZPhi.sum_mul_right]
          apply ZPhi.sum_congr; intro x1 _
          rw [← ZPhi.sum_mul_left]
        rw [ZPhi.sum_congr (fun ξ _ => e1 ξ), ZPhi.sum_comm]
      rw [ZPhi.sum_congr (fun h1 _ => stepA h1), ZPhi.sum_comm]
    rw [h1]
    have h2 : ∀ x1,
        ZPhi.sum (allVec5 k) (fun h1 => ZPhi.sum (allVec5 k) (fun ξ => ZPhi.sum (allVec5 k) (fun y1 =>
          P1 x1 (vSmul 2 x1 + vSmul 2 h1 - ξ) * P2 (y1 + h1) (ξ - vSmul 2 y1)))) =
        ZPhi.sum (allVec5 k) (fun α => P1 x1 α) *
        ZPhi.sum (allVec5 k) (fun b1 => ZPhi.sum (allVec5 k) (fun β => P2 b1 β)) := by
      intro x1
      rw [hbij_3 x1 (fun b1 α β => P1 x1 α * P2 b1 β)]
      rw [ZPhi.sum_comm]
      rw [← ZPhi.sum_mul_right]
      apply ZPhi.sum_congr; intro α _
      rw [← ZPhi.sum_mul_left]
      apply ZPhi.sum_congr; intro b1 _
      rw [← ZPhi.sum_mul_left]
    rw [ZPhi.sum_congr (fun x1 _ => h2 x1), ZPhi.sum_mul_right]
  -- Evaluate the two Parseval factors!
  have hg1_pars : ZPhi.sum (allVec5 k) (fun x1 => ZPhi.sum (allVec5 k) (fun α =>
      ZPhi.sum (allVec5 r) (fun x3 => Zeta5.normSq (g1hat x1 α x3)))) =
      ZPhi.ofNat (5 ^ k) * ZPhi.ofInt (sumInt (allVec5 n) (fun x => f x * f x)) := by
    have h1 : ∀ x1, ZPhi.sum (allVec5 k) (fun α => ZPhi.sum (allVec5 r) (fun x3 => Zeta5.normSq (g1hat x1 α x3))) =
        ZPhi.ofNat (5 ^ k) * ZPhi.sum (allVec5 k) (fun x2 => ZPhi.sum (allVec5 r) (fun x3 =>
          ZPhi.ofInt (f (D.toFun (x1, x2, x3)) * f (D.toFun (x1, x2, x3))))) := by
      intro x1
      rw [ZPhi.sum_comm]
      have h2 : ∀ x3, ZPhi.sum (allVec5 k) (fun α => Zeta5.normSq (g1hat x1 α x3)) =
          ZPhi.ofNat (5 ^ k) * ZPhi.sum (allVec5 k) (fun x2 =>
            ZPhi.ofInt (f (D.toFun (x1, x2, x3)) * f (D.toFun (x1, x2, x3)))) := by
        intro x3
        dsimp only [g1hat]
        rw [parseval_f5]
        congr 1
        apply ZPhi.sum_congr; intro x2 _
        dsimp only [g1]
        rw [Zeta5.normSq_mul, Zeta5.normSq_omega, ZPhi.mul_one, Zeta5.normSq_ofInt]
      rw [ZPhi.sum_congr (fun x3 _ => h2 x3), ZPhi.sum_mul_left, ZPhi.sum_comm]
    rw [ZPhi.sum_congr (fun x1 _ => h1 x1), ZPhi.sum_mul_left]
    congr 1
    rw [← sumZPhi_ofInt, sumZPhi_darboux D]
  have hg2_pars : ZPhi.sum (allVec5 k) (fun b1 => ZPhi.sum (allVec5 k) (fun β =>
      ZPhi.sum (allVec5 r) (fun y3 => Zeta5.normSq (g2hat b1 β y3)))) =
      ZPhi.ofNat (5 ^ k) * ZPhi.ofInt (sumInt (allVec5 n) (fun x => f x * f x)) := by
    have h1 : ∀ b1, ZPhi.sum (allVec5 k) (fun β => ZPhi.sum (allVec5 r) (fun y3 => Zeta5.normSq (g2hat b1 β y3))) =
        ZPhi.ofNat (5 ^ k) * ZPhi.sum (allVec5 k) (fun y2 => ZPhi.sum (allVec5 r) (fun y3 =>
          ZPhi.ofInt (f (D.toFun (b1, y2, y3)) * f (D.toFun (b1, y2, y3))))) := by
      intro b1
      rw [ZPhi.sum_comm]
      have h2 : ∀ y3, ZPhi.sum (allVec5 k) (fun β => Zeta5.normSq (g2hat b1 β y3)) =
          ZPhi.ofNat (5 ^ k) * ZPhi.sum (allVec5 k) (fun y2 =>
            ZPhi.ofInt (f (D.toFun (b1, y2, y3)) * f (D.toFun (b1, y2, y3)))) := by
        intro y3
        dsimp only [g2hat]
        rw [parseval_f5]
        congr 1
        apply ZPhi.sum_congr; intro y2 _
        dsimp only [g2]
        rw [Zeta5.normSq_mul, Zeta5.normSq_omega, ZPhi.mul_one, Zeta5.normSq_ofInt]
      rw [ZPhi.sum_congr (fun y3 _ => h2 y3), ZPhi.sum_mul_left, ZPhi.sum_comm]
    rw [ZPhi.sum_congr (fun b1 _ => h1 b1), ZPhi.sum_mul_left]
    congr 1
    rw [← sumZPhi_ofInt, sumZPhi_darboux D]
  rw [hRHS_eq, hg1_pars, hg2_pars] at hstep_cs
  have h5pow : ZPhi.ofNat (5 ^ r) *
      ((ZPhi.ofNat (5 ^ k) * ZPhi.ofInt (sumInt (allVec5 n) (fun x => f x * f x))) *
       (ZPhi.ofNat (5 ^ k) * ZPhi.ofInt (sumInt (allVec5 n) (fun x => f x * f x)))) =
      ZPhi.ofNat (5 ^ n) *
      (ZPhi.ofInt (sumInt (allVec5 n) (fun x => f x * f x)) *
       ZPhi.ofInt (sumInt (allVec5 n) (fun x => f x * f x))) := by
    have hexp : 5 ^ r * (5 ^ k * 5 ^ k) = 5 ^ n := by
      have hk := D.hk
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1; dsimp only [r]; omega
    have hmul : ZPhi.ofNat (5 ^ r) * (ZPhi.ofNat (5 ^ k) * ZPhi.ofNat (5 ^ k)) = ZPhi.ofNat (5 ^ n) := by
      rw [ZPhi.ofNat_eq_ofInt, ZPhi.ofNat_eq_ofInt, ZPhi.ofNat_eq_ofInt, ← ZPhi.ofInt_mul, ← ZPhi.ofInt_mul]
      congr 1
      change Int.ofNat (5 ^ r) * (Int.ofNat (5 ^ k) * Int.ofNat (5 ^ k)) = Int.ofNat (5 ^ n)
      simp only [Int.ofNat_eq_natCast, ← Int.natCast_mul]
      rw [hexp]
    let Q := ZPhi.ofInt (sumInt (allVec5 n) (fun x => f x * f x))
    change ZPhi.ofNat (5 ^ r) * ((ZPhi.ofNat (5 ^ k) * Q) * (ZPhi.ofNat (5 ^ k) * Q)) =
           ZPhi.ofNat (5 ^ n) * (Q * Q)
    rw [ZPhi.mul_assoc (ZPhi.ofNat (5 ^ k)) Q, ZPhi.mul_left_comm Q (ZPhi.ofNat (5 ^ k)) Q,
        ← ZPhi.mul_assoc (ZPhi.ofNat (5 ^ k)), ← ZPhi.mul_assoc (ZPhi.ofNat (5 ^ r)), hmul]
  rwa [h5pow] at hstep_cs

/-! ============================================================================
    SECTION 3: COSET SYMMETRIZATION & UNCONDITIONAL QUANTITATIVE U^3 INVERSE
    ============================================================================ -/

/-- Exact closed-form loss constant for the Unconditional Quantitative `U^3(F_5^n)` Inverse Theorem. -/
def u3InvLoss (M : Nat) : Nat :=
  8 * M ^ 3 * (affineLoss M) ^ 3

theorem u3InvLoss_pos (M : Nat) (hM : 1 ≤ M) : 0 < u3InvLoss M := by
  unfold u3InvLoss
  exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
    (Nat.pow_pos (affineLoss_pos M hM))

/-- **UNCONDITIONAL QUANTITATIVE GOWERS `U^3(F_5^n)` INVERSE THEOREM:**
    If `f : Vec5 n → Int` satisfies `|f(x)| ≤ B` (`B ≥ 1`) and
      `U3Sum n f * M ≥ (5^n)^4 * B^8` (`M ≥ 1`),
    then there exist a symmetric matrix `S : Mat5 n` (`IsSym S`) and a linear phase `ξ : Vec5 n`
    such that:
      `(5^n * B)^2 ≤ u3InvLoss M * |∑_x f(x) * ω(quadForm S x + dot ξ x)|^2`. -/
theorem u3_inverse_f5_unconditional {n B M : Nat} {f : Vec5 n → Int}
    (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hf : ∀ x, -Int.ofNat B ≤ f x ∧ f x ≤ Int.ofNat B)
    (hU3 : Int.ofNat (5 ^ n) ^ 4 * Int.ofNat B ^ 8 ≤ U3Sum n f * Int.ofNat M) :
    ∃ (S : Mat5 n) (ξ : Vec5 n),
      IsSym S ∧
      ZPhi.ofInt (Int.ofNat (5 ^ n) ^ 2 * Int.ofNat B ^ 2) ≤
      ZPhi.ofNat (u3InvLoss M) *
        Zeta5.normSq (Zeta5.sum (allVec5 n) (fun x =>
          Zeta5.ofInt (f x) * Zeta5.omega (quadForm S x + dot ξ x))) := by
  -- Step 1: Extract high-energy phase graph (H, φ)
  rcases u3_to_phase_graph_energy hB hM hf hU3 with ⟨H, φ, hHnd, hHsize, hHpop, hEnergy⟩
  -- Step 2: Apply BSG + Ruzsa-Freiman + Linear Section -> affine map (Mmat, b) on H1 ⊆ H
  rcases phase_graph_to_affine_map hM H hHnd φ hHsize hEnergy with ⟨Mmat, b, H1, hH1nd, hH1spec, hH1size⟩
  let L1 := affineLoss M
  have hL1pos : 0 < L1 := affineLoss_pos M hM
  -- Step 3: Lower-bound the global twirl sum ∑_h W f h (Mmat h + b)
  let N : Int := Int.ofNat (5 ^ n)
  let Bi : Int := Int.ofNat B
  have hNpos : 0 < N := by dsimp only [N]; rw [Int.ofNat_eq_natCast]; have := Nat.pow_pos (a := 5) (n := n) (by omega); omega
  have hBpos : 0 < Bi := by dsimp only [Bi]; rw [Int.ofNat_eq_natCast]; omega
  have hsum_H1_le_all : ZPhi.sum H1 (fun h => W f h (mulVec Mmat h + b)) ≤
      ZPhi.sum (allVec5 n) (fun h => W f h (mulVec Mmat h + b)) := by
    have hperm : H1.Perm ((allVec5 n).filter (fun x => decide (x ∈ H1))) := by
      apply perm_of_nodup_iff hH1nd ((allVec5_nodup n).filter _)
      intro x; rw [List.mem_filter]; simp [mem_allVec5 n x]
    rw [sumZPhi_perm hperm]
    have hfilt_le : ∀ (l : List (Vec5 n)) (p : Vec5 n → Bool) (g : Vec5 n → ZPhi),
        (∀ x ∈ l, 0 ≤ g x) → ZPhi.sum (l.filter p) g ≤ ZPhi.sum l g := by
      intro l p g hnn
      induction l with
      | nil => exact ZPhi.le_refl 0
      | cons a t ih =>
        rw [List.filter_cons, ZPhi.sum_cons]
        have ha : 0 ≤ g a := hnn a (List.mem_cons_self ..)
        have ht := ih (fun x hx => hnn x (List.mem_cons_of_mem a hx))
        cases p a
        · simp only [Bool.false_eq_true, ite_false]
          have hadd := ZPhi.add_le_add ha ht
          simpa [ZPhi.zero_add] using hadd
        · simp only [ite_true, ZPhi.sum_cons]
          exact ZPhi.add_le_add (ZPhi.le_refl (g a)) ht
    exact hfilt_le (allVec5 n) (fun x => decide (x ∈ H1)) _ (fun x _ => W_nonneg f x _)
  have htwirl_lb : ZPhi.ofInt (N ^ 3 * Bi ^ 4) ≤
      ZPhi.ofNat (2 * M * L1) * ZPhi.sum (allVec5 n) (fun h => W f h (mulVec Mmat h + b)) := by
    have hH1_sum : ZPhi.ofInt (Int.ofNat H1.length * (N ^ 2 * Bi ^ 4)) ≤
        ZPhi.ofNat (2 * M) * ZPhi.sum H1 (fun h => W f h (mulVec Mmat h + b)) := by
      rw [← ZPhi.sum_mul_left]
      calc ZPhi.ofInt (Int.ofNat H1.length * (N ^ 2 * Bi ^ 4))
        _ = ZPhi.sum H1 (fun _ => ZPhi.ofInt (N ^ 2 * Bi ^ 4)) := by
            rw [ZPhi.sum_const, ZPhi.ofNat_eq_ofInt, ← ZPhi.ofInt_mul]
        _ ≤ ZPhi.sum H1 (fun h => ZPhi.ofNat (2 * M) * W f h (mulVec Mmat h + b)) := by
            apply ZPhi.sum_le_sum; intro h hh
            rcases hH1spec h hh with ⟨hhH, hφeq⟩
            rw [← hφeq]; exact hHpop h hhH
    have hL1_nn : 0 ≤ ZPhi.ofNat L1 := by
      rw [ZPhi.ofNat_eq_ofInt]; exact ZPhi.zero_le_of_nonneg (ZPhi.nonneg_ofInt (Int.natCast_nonneg _))
    have h2M_nn : 0 ≤ ZPhi.ofNat (2 * M) := by
      rw [ZPhi.ofNat_eq_ofInt]; exact ZPhi.zero_le_of_nonneg (ZPhi.nonneg_ofInt (Int.natCast_nonneg _))
    have h1 := ZPhi.mul_le_mul_of_nonneg_left hL1_nn (ZPhi.le_trans hH1_sum
      (ZPhi.mul_le_mul_of_nonneg_left h2M_nn hsum_H1_le_all))
    have h2 : ZPhi.ofInt (N ^ 3 * Bi ^ 4) ≤ ZPhi.ofNat L1 * ZPhi.ofInt (Int.ofNat H1.length * (N ^ 2 * Bi ^ 4)) := by
      rw [ZPhi.ofNat_eq_ofInt, ← ZPhi.ofInt_mul, ZPhi.ofInt_le_ofInt_iff]
      have hle : N ≤ Int.ofNat L1 * Int.ofNat H1.length := by
        have := Int.ofNat_le.mpr hH1size
        simpa [N, L1, Int.ofNat_eq_natCast, Int.natCast_mul] using this
      have hN2B4_nn : 0 ≤ N ^ 2 * Bi ^ 4 := by
        have h1' : 0 < N * N := Int.mul_pos hNpos hNpos
        have h2' : 0 < Bi * Bi := Int.mul_pos hBpos hBpos
        have h4' : 0 < (Bi * Bi) * (Bi * Bi) := Int.mul_pos h2' h2'
        have hp := Int.mul_pos h1' h4'; grind
      have hm := Int.mul_le_mul_of_nonneg_right hle hN2B4_nn
      grind
    have h3 : ZPhi.ofNat L1 * (ZPhi.ofNat (2 * M) * ZPhi.sum (allVec5 n) (fun h => W f h (mulVec Mmat h + b))) =
        ZPhi.ofNat (2 * M * L1) * ZPhi.sum (allVec5 n) (fun h => W f h (mulVec Mmat h + b)) := by
      rw [← ZPhi.mul_assoc]
      have heq : ZPhi.ofNat L1 * ZPhi.ofNat (2 * M) = ZPhi.ofNat (2 * M * L1) := by
        rw [ZPhi.ofNat_eq_ofInt, ZPhi.ofNat_eq_ofInt, ZPhi.ofNat_eq_ofInt, ← ZPhi.ofInt_mul]
        congr 1; simp only [Int.ofNat_eq_natCast, ← Int.natCast_mul]; rw [Nat.mul_comm]
      rw [heq]
    exact ZPhi.le_trans h2 (h3 ▸ h1)
  -- Step 4: Darboux decomposition of A = Mmat - Mmat^T and rank bound 5^k ≤ 2 * M * L1
  let A : Mat5 n := fun i j => Mmat i j - Mmat j i
  have hA : IsSkew A := fun i j => by
    dsimp only [A]; generalize Mmat i j = u; generalize Mmat j i = v; revert u v; decide
  rcases darboux_decomposition_f5 n A hA with ⟨k, ⟨D⟩⟩
  have htwirl_ub : ZPhi.ofNat (5 ^ k) * ZPhi.sum (allVec5 n) (fun h => W f h (mulVec Mmat h + b)) ≤
      ZPhi.ofInt (N ^ 3 * Bi ^ 4) := by
    have htw := symplectic_twirl_bound_f5 Mmat b f D
    have hf2 : sumInt (allVec5 n) (fun x => f x * f x) ≤ N * (Bi * Bi) := by
      calc sumInt (allVec5 n) (fun x => f x * f x)
        _ ≤ sumInt (allVec5 n) (fun _ => Bi * Bi) := by
            apply sumInt_le_sumInt; intro x _
            have h1 : 0 ≤ (Bi - f x) * (Bi + f x) := Int.mul_nonneg (by have := (hf x).2; omega) (by have := (hf x).1; omega)
            grind
        _ = N * (Bi * Bi) := by rw [sumInt_const, allVec5_length]
    have hf2_nn : 0 ≤ sumInt (allVec5 n) (fun x => f x * f x) := by
      apply sumInt_nonneg; intro x _
      by_cases hx : 0 ≤ f x
      · exact Int.mul_nonneg hx hx
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hsq : ZPhi.ofInt (sumInt (allVec5 n) (fun x => f x * f x)) *
        ZPhi.ofInt (sumInt (allVec5 n) (fun x => f x * f x)) ≤ ZPhi.ofInt (N ^ 2 * Bi ^ 4) := by
      rw [← ZPhi.ofInt_mul, ZPhi.ofInt_le_ofInt_iff]
      have h1 := Int.mul_le_mul_of_nonneg_right hf2 hf2_nn
      have h2 := Int.mul_le_mul_of_nonneg_left hf2 (Int.mul_nonneg (by omega : 0 ≤ N) (Int.mul_nonneg (by omega : 0 ≤ Bi) (by omega : 0 ≤ Bi)))
      have h3 := Int.le_trans h1 h2
      grind
    have h5n_nn : 0 ≤ ZPhi.ofNat (5 ^ n) := by
      rw [ZPhi.ofNat_eq_ofInt]; exact ZPhi.zero_le_of_nonneg (ZPhi.nonneg_ofInt (Int.natCast_nonneg _))
    have hub2 := ZPhi.mul_le_mul_of_nonneg_left h5n_nn hsq
    have hfold : ZPhi.ofNat (5 ^ n) * ZPhi.ofInt (N ^ 2 * Bi ^ 4) = ZPhi.ofInt (N ^ 3 * Bi ^ 4) := by
      rw [ZPhi.ofNat_eq_ofInt, ← ZPhi.ofInt_mul]; congr 1; grind
    exact ZPhi.le_trans htw (hfold ▸ hub2)
  have h5k_le : 5 ^ k ≤ 2 * M * L1 := by
    have h5k_nn : 0 ≤ ZPhi.ofNat (5 ^ k) := by
      rw [ZPhi.ofNat_eq_ofInt]; exact ZPhi.zero_le_of_nonneg (ZPhi.nonneg_ofInt (Int.natCast_nonneg _))
    have h2ML_nn : 0 ≤ ZPhi.ofNat (2 * M * L1) := by
      rw [ZPhi.ofNat_eq_ofInt]; exact ZPhi.zero_le_of_nonneg (ZPhi.nonneg_ofInt (Int.natCast_nonneg _))
    have h1 := ZPhi.mul_le_mul_of_nonneg_left h5k_nn htwirl_lb
    have h2 := ZPhi.mul_le_mul_of_nonneg_left h2ML_nn htwirl_ub
    rw [ZPhi.mul_left_comm] at h1
    have h3 := ZPhi.le_trans h1 h2
    rw [ZPhi.ofNat_eq_ofInt, ZPhi.ofNat_eq_ofInt, ← ZPhi.ofInt_mul, ← ZPhi.ofInt_mul, ZPhi.ofInt_le_ofInt_iff] at h3
    have hN3B4_pos : 0 < N ^ 3 * Bi ^ 4 := by
      have hN3 : 0 < N * N * N := Int.mul_pos (Int.mul_pos hNpos hNpos) hNpos
      have hB4 : 0 < (Bi * Bi) * (Bi * Bi) := Int.mul_pos (Int.mul_pos hBpos hBpos) (Int.mul_pos hBpos hBpos)
      have hp := Int.mul_pos hN3 hB4; grind
    exact Int.ofNat_le.mp (Int.le_of_mul_le_mul_right h3 hN3B4_pos)
  -- Step 5: Pigeonhole over the 5^(2*k) cosets of ker A!
  let r := n - 2 * k
  let abPairs := (allVec5 k).flatMap (fun a => (allVec5 k).map (fun c => (a, c)))
  have hab_len : abPairs.length = 5 ^ (2 * k) := by
    have haux : ∀ (l : List (Vec5 k)), (l.flatMap (fun a => (allVec5 k).map (fun c => (a, c)))).length =
        l.length * 5 ^ k := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, allVec5_length, ih, List.length_cons]
        rw [Nat.succ_mul, Nat.add_comm]
    rw [haux (allVec5 k), allVec5_length, ← Nat.pow_add]
    congr 1; omega
  have hab_ne : abPairs ≠ [] := by
    intro h; rw [h, List.length_nil] at hab_len
    have : 0 < 5 ^ (2 * k) := Nat.pow_pos (by omega); omega
  let cosetSum : Vec5 k × Vec5 k → ZPhi := fun ab =>
    ZPhi.sum (allVec5 r) (fun w => W f (D.toFun (ab.1, ab.2, w)) (mulVec Mmat (D.toFun (ab.1, ab.2, w)) + b))
  rcases ZPhi.exists_max_mem abPairs hab_ne cosetSum with ⟨ab0, _, hab0_max⟩
  have hcoset_lb : ZPhi.ofInt (N ^ 3 * Bi ^ 4) ≤ ZPhi.ofNat (8 * M ^ 3 * L1 ^ 3) * cosetSum ab0 := by
    have htot_eq : ZPhi.sum (allVec5 n) (fun h => W f h (mulVec Mmat h + b)) = ZPhi.sum abPairs cosetSum := by
      rw [sumZPhi_darboux D]; dsimp only [abPairs, cosetSum]; rw [sumZPhi_flatMap_map]
    have hle_max : ZPhi.sum abPairs cosetSum ≤ ZPhi.ofNat (5 ^ (2 * k)) * cosetSum ab0 := by
      calc ZPhi.sum abPairs cosetSum
        _ ≤ ZPhi.sum abPairs (fun _ => cosetSum ab0) := ZPhi.sum_le_sum (fun ab hab => hab0_max ab hab)
        _ = ZPhi.ofNat (5 ^ (2 * k)) * cosetSum ab0 := by rw [ZPhi.sum_const, hab_len]
    have h52k : 5 ^ (2 * k) ≤ 4 * M ^ 2 * L1 ^ 2 := by
      have hsq := Nat.mul_le_mul h5k_le h5k_le
      have hl : 5 ^ k * 5 ^ k = 5 ^ (2 * k) := by rw [← Nat.pow_add]; congr 1; omega
      have hr : (2 * M * L1) * (2 * M * L1) = 4 * M ^ 2 * L1 ^ 2 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      rwa [hl, hr] at hsq
    have hcos_nn : 0 ≤ cosetSum ab0 := ZPhi.sum_nonneg (fun w _ => W_nonneg f _ _)
    have h2ML_nn : 0 ≤ ZPhi.ofNat (2 * M * L1) := by
      rw [ZPhi.ofNat_eq_ofInt]; exact ZPhi.zero_le_of_nonneg (ZPhi.nonneg_ofInt (Int.natCast_nonneg _))
    have h1 := ZPhi.le_trans htwirl_lb (ZPhi.mul_le_mul_of_nonneg_left h2ML_nn (htot_eq ▸ hle_max))
    have h2 : ZPhi.ofNat (2 * M * L1) * (ZPhi.ofNat (5 ^ (2 * k)) * cosetSum ab0) ≤
        ZPhi.ofNat (8 * M ^ 3 * L1 ^ 3) * cosetSum ab0 := by
      rw [← ZPhi.mul_assoc]
      apply ZPhi.mul_le_mul_of_nonneg_right hcos_nn
      rw [ZPhi.ofNat_eq_ofInt, ZPhi.ofNat_eq_ofInt, ZPhi.ofNat_eq_ofInt, ← ZPhi.ofInt_mul, ZPhi.ofInt_le_ofInt_iff]
      have hmul := Nat.mul_le_mul_left (2 * M * L1) h52k
      have hr : 2 * M * L1 * (4 * M ^ 2 * L1 ^ 2) = 8 * M ^ 3 * L1 ^ 3 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      rw [hr] at hmul
      have := Int.ofNat_le.mpr hmul
      simpa [Int.ofNat_eq_natCast, Int.natCast_mul] using this
    exact ZPhi.le_trans h1 h2
  -- Step 6: 3-line Parseval symmetrization on the winning coset h0 + ker A!
  let h0 : Vec5 n := D.toFun (ab0.1, ab0.2, 0)
  let S : Mat5 n := fun i j => 3 * (Mmat i j + Mmat j i)
  have hS : IsSym S := fun i j => by dsimp only [S]; rw [f5_add_comm]
  let S' : Mat5 n := fun i j => 2 * S i j
  have hS' : IsSym S' := fun i j => by dsimp only [S']; rw [hS i j]
  let b' : Vec5 n := mulVec Mmat h0 + b
  let G1 : Vec5 n → Zeta5 := fun x => Zeta5.ofInt (f x) * Zeta5.omega (3 * quadForm S x - dot b' x)
  let G2 : Vec5 n → Zeta5 := fun x => Zeta5.ofInt (f (x + h0)) * Zeta5.omega (-(3 * quadForm S x))
  let Conv : Vec5 n → Zeta5 := fun u => Zeta5.sum (allVec5 n) (fun x => G1 x * G2 (x + u))
  -- For every w : Vec5 r, setting u = D.toFun (0, 0, w) ∈ ker A, W f (h0 + u) (Mmat (h0 + u) + b) = |Conv u|^2!
  have hker_eq : ∀ w : Vec5 r,
      W f (D.toFun (ab0.1, ab0.2, w)) (mulVec Mmat (D.toFun (ab0.1, ab0.2, w)) + b) =
      Zeta5.normSq (Conv (D.toFun (0, 0, w))) := by
    intro w
    let u := D.toFun (0, 0, w)
    have hhu : D.toFun (ab0.1, ab0.2, w) = h0 + u := by
      dsimp only [h0, u]; rw [← D.map_add, vAdd_zero, vAdd_zero, vZero_add]
    have hAu : mulVec A u = 0 := D.ker_mem w
    have hMu : mulVec Mmat u = mulVec S u := by
      funext i
      have hAi := congrFun hAu i
      have hvec : mulVec Mmat u = mulVec S u + vSmul 3 (mulVec A u) := by
        funext j; simp only [vAdd_apply, vSmul_apply, mulVec]
        rw [← dot_smul_left, ← dot_add_left]
        congr 1; funext l; simp only [vAdd_apply, vSmul_apply, S, A]
        generalize Mmat j l = x1; generalize Mmat l j = x2; revert x1 x2; decide
      rw [hvec, hAu, vSmul_zero, vAdd_zero]
    have hMb : mulVec Mmat (h0 + u) + b = mulVec S u + b' := by
      rw [mulVec_add, hMu]; dsimp only [b']
      funext i; simp only [vAdd_apply]
      generalize mulVec Mmat h0 i = x1; generalize mulVec S u i = x2; generalize b i = x3
      revert x1 x2 x3; decide
    rw [hhu, hMb]
    unfold W dft
    have hsum_eq : Zeta5.sum (allVec5 n) (fun x =>
        Zeta5.ofInt (deriv f (h0 + u) x) * Zeta5.omega (-(dot (mulVec S u + b') x))) =
        Zeta5.omega (3 * quadForm S u) * Conv u := by
      dsimp only [Conv]
      rw [← Zeta5.sum_mul_left]
      apply Zeta5.sum_congr; intro x _
      unfold deriv; dsimp only [G1, G2]
      have hxh : x + (h0 + u) = (x + u) + h0 := by
        rw [vAdd_comm h0 u, ← vAdd_assoc]
      have hph : -(dot (mulVec S u + b') x) =
          3 * quadForm S u + (3 * quadForm S x - dot b' x) + (-(3 * quadForm S (x + u))) := by
        have hQ := quadForm_add hS x u
        rw [dot_add_left, dot_comm (mulVec S u) x, hQ]
        generalize dot x (mulVec S u) = s1; generalize quadForm S x = qx
        generalize quadForm S u = qu; generalize dot b' x = bx
        revert s1 qx qu bx; decide
      rw [hxh, hph, Zeta5.ofInt_mul, Zeta5.omega_add, Zeta5.omega_add]
      let p0 := Zeta5.omega (3 * quadForm S u)
      let p1 := Zeta5.omega (3 * quadForm S x - dot b' x)
      let p2 := Zeta5.omega (-(3 * quadForm S (x + u)))
      let a1 := Zeta5.ofInt (f x)
      let a2 := Zeta5.ofInt (f ((x + u) + h0))
      change (a1 * a2) * ((p0 * p1) * p2) = p0 * ((a1 * p1) * (a2 * p2))
      rw [Zeta5.mul_assoc, Zeta5.mul_assoc, Zeta5.mul_assoc,
          Zeta5.mul_left_comm a2 p0, Zeta5.mul_left_comm a1 p0, Zeta5.mul_left_comm a2 p1]
    rw [hsum_eq, Zeta5.normSq_mul, Zeta5.normSq_omega, ZPhi.one_mul]
  -- Bound cosetSum ab0 ≤ ∑_{u ∈ allVec5 n} |Conv u|^2
  have hcoset_le_conv : cosetSum ab0 ≤ ZPhi.sum (allVec5 n) (fun u => Zeta5.normSq (Conv u)) := by
    dsimp only [cosetSum]
    rw [ZPhi.sum_congr (fun w _ => hker_eq w)]
    let kerList := (allVec5 r).map (fun w => D.toFun (0, 0, w))
    have hker_nd : kerList.Nodup := by
      have hinj : ∀ w1 w2 : Vec5 r, D.toFun (0, 0, w1) = D.toFun (0, 0, w2) → w1 = w2 := by
        intro w1 w2 h; have := congrArg D.invFun h; rw [D.left_inv, D.left_inv] at this
        exact (Prod.mk.inj (Prod.mk.inj this).2).2
      exact (allVec5_nodup r).map _ (fun w1 w2 hne h => hne (hinj w1 w2 h))
    rw [← ZPhi.sum_map (allVec5 r) (fun w => D.toFun (0, 0, w)) (fun u => Zeta5.normSq (Conv u))]
    have hperm : kerList.Perm ((allVec5 n).filter (fun u => decide (u ∈ kerList))) := by
      apply perm_of_nodup_iff hker_nd ((allVec5_nodup n).filter _)
      intro u; rw [List.mem_filter]; simp [mem_allVec5 n u]
    rw [sumZPhi_perm hperm]
    have hfilt_le : ∀ (l : List (Vec5 n)) (p : Vec5 n → Bool) (g : Vec5 n → ZPhi),
        (∀ x ∈ l, 0 ≤ g x) → ZPhi.sum (l.filter p) g ≤ ZPhi.sum l g := by
      intro l p g hnn
      induction l with
      | nil => exact ZPhi.le_refl 0
      | cons a t ih =>
        rw [List.filter_cons, ZPhi.sum_cons]
        have ha : 0 ≤ g a := hnn a (List.mem_cons_self ..)
        have ht := ih (fun x hx => hnn x (List.mem_cons_of_mem a hx))
        cases p a
        · simp only [Bool.false_eq_true, ite_false]
          have hadd := ZPhi.add_le_add ha ht; simpa [ZPhi.zero_add] using hadd
        · simp only [ite_true, ZPhi.sum_cons]
          exact ZPhi.add_le_add (ZPhi.le_refl (g a)) ht
    exact hfilt_le (allVec5 n) _ _ (fun u _ => Zeta5.normSq_nonneg _)
  -- Compute dft Conv ξ = dft G1 (-ξ) * dft G2 ξ and apply Parseval!
  have hdft_conv : ∀ ξ : Vec5 n, dft Conv ξ = dft G1 (-ξ) * dft G2 ξ := by
    intro ξ
    unfold dft Conv
    have h1 : Zeta5.sum (allVec5 n) (fun u => Zeta5.sum (allVec5 n) (fun x => G1 x * G2 (x + u)) * Zeta5.omega (-(dot ξ u))) =
        Zeta5.sum (allVec5 n) (fun x => Zeta5.sum (allVec5 n) (fun u =>
          (G1 x * Zeta5.omega (dot ξ x)) * (G2 (x + u) * Zeta5.omega (-(dot ξ (x + u)))))) := by
      have ha : ∀ u, Zeta5.sum (allVec5 n) (fun x => G1 x * G2 (x + u)) * Zeta5.omega (-(dot ξ u)) =
          Zeta5.sum (allVec5 n) (fun x =>
            (G1 x * Zeta5.omega (dot ξ x)) * (G2 (x + u) * Zeta5.omega (-(dot ξ (x + u))))) := by
        intro u; rw [← Zeta5.sum_mul_right]
        apply Zeta5.sum_congr; intro x _
        have hph : Zeta5.omega (-(dot ξ u)) = Zeta5.omega (dot ξ x) * Zeta5.omega (-(dot ξ (x + u))) := by
          rw [← Zeta5.omega_add, dot_add_right]
          congr 1; generalize dot ξ x = a; generalize dot ξ u = c; revert a c; decide
        rw [hph, Zeta5.mul_assoc, Zeta5.mul_left_comm (G2 (x + u)) (Zeta5.omega (dot ξ x)), ← Zeta5.mul_assoc]
      rw [Zeta5.sum_congr (fun u _ => ha u), Zeta5.sum_comm]
    rw [h1]
    have h2 : ∀ x, Zeta5.sum (allVec5 n) (fun u =>
        (G1 x * Zeta5.omega (dot ξ x)) * (G2 (x + u) * Zeta5.omega (-(dot ξ (x + u))))) =
        (G1 x * Zeta5.omega (-(dot (-ξ) x))) * dft G2 ξ := by
      intro x
      rw [Zeta5.sum_mul_left, dot_neg_left, f5_neg_neg]
      congr 1
      have hcomm : Zeta5.sum (allVec5 n) (fun u => G2 (x + u) * Zeta5.omega (-(dot ξ (x + u)))) =
          Zeta5.sum (allVec5 n) (fun u => G2 (u + x) * Zeta5.omega (-(dot ξ (u + x)))) :=
        Zeta5.sum_congr (fun u _ => by rw [vAdd_comm])
      rw [hcomm]; exact sumZeta5_add_right x (fun y => G2 y * Zeta5.omega (-(dot ξ y)))
    rw [Zeta5.sum_congr (fun x _ => h2 x), Zeta5.sum_mul_right]
    rfl
  rcases ZPhi.exists_max_mem (allVec5 n) (allVec5_ne_nil n) (fun ξ => Zeta5.normSq (dft G2 ξ)) with
    ⟨ξ0, _, hξ0_max⟩
  have hconv_ub : ZPhi.sum (allVec5 n) (fun u => Zeta5.normSq (Conv u)) ≤
      ZPhi.ofInt (N * Bi ^ 2) * Zeta5.normSq (dft G2 ξ0) := by
    have h5n_pos : (0 : Int) < N := hNpos
    apply ZPhi.le_of_ofInt_mul_le h5n_pos
    rw [← ZPhi.ofNat_eq_ofInt, ← parseval_f5 Conv]
    have h1 : ZPhi.sum (allVec5 n) (fun ξ => Zeta5.normSq (dft Conv ξ)) ≤
        ZPhi.sum (allVec5 n) (fun ξ => Zeta5.normSq (dft G1 (-ξ))) * Zeta5.normSq (dft G2 ξ0) := by
      rw [← ZPhi.sum_mul_right]
      apply ZPhi.sum_le_sum; intro ξ _
      rw [hdft_conv ξ, Zeta5.normSq_mul]
      exact ZPhi.mul_le_mul_of_nonneg_left (Zeta5.normSq_nonneg _) (hξ0_max ξ (mem_allVec5 n ξ))
    have hG1_pars : ZPhi.sum (allVec5 n) (fun ξ => Zeta5.normSq (dft G1 (-ξ))) ≤
        ZPhi.ofInt (N ^ 2 * Bi ^ 2) := by
      have hnegG1 : ZPhi.sum (allVec5 n) (fun ξ => Zeta5.normSq (dft G1 (-ξ))) =
          ZPhi.sum (allVec5 n) (fun ξ => Zeta5.normSq (dft G1 ξ)) :=
        sumZPhi_bij (fun ξ => -ξ) (fun ξ => -ξ) vNeg_neg vNeg_neg (fun ξ => Zeta5.normSq (dft G1 ξ))
      rw [hnegG1, parseval_f5 G1]
      have hsumG1 : ZPhi.sum (allVec5 n) (fun x => Zeta5.normSq (G1 x)) ≤ ZPhi.ofInt (N * Bi ^ 2) := by
        calc ZPhi.sum (allVec5 n) (fun x => Zeta5.normSq (G1 x))
          _ = ZPhi.ofInt (sumInt (allVec5 n) (fun x => f x * f x)) := by
              rw [← sumZPhi_ofInt]; apply ZPhi.sum_congr; intro x _
              dsimp only [G1]; rw [Zeta5.normSq_mul, Zeta5.normSq_omega, ZPhi.mul_one, Zeta5.normSq_ofInt]
          _ ≤ ZPhi.ofInt (N * Bi ^ 2) := by
              rw [ZPhi.ofInt_le_ofInt_iff]
              calc sumInt (allVec5 n) (fun x => f x * f x)
                _ ≤ sumInt (allVec5 n) (fun _ => Bi * Bi) := by
                    apply sumInt_le_sumInt; intro x _
                    have h := Int.mul_nonneg (by have := (hf x).2; omega : 0 ≤ Bi - f x)
                                             (by have := (hf x).1; omega : 0 ≤ Bi + f x)
                    grind
                _ = N * Bi ^ 2 := by rw [sumInt_const, allVec5_length]; grind
      have h5n_nn : 0 ≤ ZPhi.ofNat (5 ^ n) := by
        rw [ZPhi.ofNat_eq_ofInt]; exact ZPhi.zero_le_of_nonneg (ZPhi.nonneg_ofInt (Int.natCast_nonneg _))
      have hm := ZPhi.mul_le_mul_of_nonneg_left h5n_nn hsumG1
      have hfold : ZPhi.ofNat (5 ^ n) * ZPhi.ofInt (N * Bi ^ 2) = ZPhi.ofInt (N ^ 2 * Bi ^ 2) := by
        rw [ZPhi.ofNat_eq_ofInt, ← ZPhi.ofInt_mul]; congr 1; grind
      exact hfold ▸ hm
    have h2 := ZPhi.le_trans h1 (ZPhi.mul_le_mul_of_nonneg_right (Zeta5.normSq_nonneg _) hG1_pars)
    have hfold : ZPhi.ofNat (5 ^ n) * (ZPhi.ofInt (N * Bi ^ 2) * Zeta5.normSq (dft G2 ξ0)) =
        ZPhi.ofInt (N ^ 2 * Bi ^ 2) * Zeta5.normSq (dft G2 ξ0) := by
      rw [← ZPhi.mul_assoc, ZPhi.ofNat_eq_ofInt, ← ZPhi.ofInt_mul]; congr 2; grind
    exact hfold ▸ h2
  -- Step 7: Shift x ↦ z - h0 inside dft G2 ξ0 to get exact pure quadratic correlation!
  let ξ' : Vec5 n := mulVec S h0 - ξ0
  have hG2_eq : Zeta5.normSq (dft G2 ξ0) =
      Zeta5.normSq (Zeta5.sum (allVec5 n) (fun z =>
        Zeta5.ofInt (f z) * Zeta5.omega (quadForm S' z + dot ξ' z))) := by
    unfold dft; dsimp only [G2]
    rw [← sumZeta5_add_right (-h0) (fun x =>
      (Zeta5.ofInt (f (x + h0)) * Zeta5.omega (-(3 * quadForm S x))) * Zeta5.omega (-(dot ξ0 x)))]
    have hshift : Zeta5.sum (allVec5 n) (fun z =>
        (Zeta5.ofInt (f ((z + -h0) + h0)) * Zeta5.omega (-(3 * quadForm S (z + -h0)))) *
        Zeta5.omega (-(dot ξ0 (z + -h0)))) =
        Zeta5.omega (-(3 * quadForm S h0) + dot ξ0 h0) *
        Zeta5.sum (allVec5 n) (fun z => Zeta5.ofInt (f z) * Zeta5.omega (quadForm S' z + dot ξ' z)) := by
      rw [← Zeta5.sum_mul_left]
      apply Zeta5.sum_congr; intro z _
      have hz : (z + -h0) + h0 = z := by
        rw [← vSub_eq_add_neg, vSub_add_cancel]
      have hQ' : quadForm S' z = 2 * quadForm S z := by
        unfold quadForm S'
        have hmv : mulVec (fun i j => 2 * S i j) z = vSmul 2 (mulVec S z) := by
          funext i; simp only [vSmul_apply, mulVec]; rw [← dot_smul_left]; rfl
        rw [hmv, dot_smul_right]
      have hQneg : quadForm S (-h0) = quadForm S h0 := by
        unfold quadForm; rw [mulVec_neg, dot_neg_left, dot_neg_right, f5_neg_neg]
      have hph : -(3 * quadForm S (z + -h0)) + -(dot ξ0 (z + -h0)) =
          (-(3 * quadForm S h0) + dot ξ0 h0) + (quadForm S' z + dot ξ' z) := by
        rw [quadForm_add hS z (-h0), hQneg, mulVec_neg, dot_neg_right,
            dot_add_right, dot_neg_right, hQ', dot_sub_left, dot_comm (mulVec S h0) z]
        generalize quadForm S z = qz; generalize quadForm S h0 = qh
        generalize dot z (mulVec S h0) = zh; generalize dot ξ0 z = xz; generalize dot ξ0 h0 = xh
        revert qz qh zh xz xh; decide
      rw [hz, Zeta5.mul_assoc, ← Zeta5.omega_add, hph, Zeta5.omega_add,
          Zeta5.mul_left_comm (Zeta5.ofInt (f z)) (Zeta5.omega (-(3 * quadForm S h0) + dot ξ0 h0))]
    rw [hshift, Zeta5.normSq_mul, Zeta5.normSq_omega, ZPhi.one_mul]
  -- Step 8: Combine hcoset_lb, hcoset_le_conv, hconv_ub, hG2_eq and cancel N * Bi^2 > 0!
  have h8_nn : 0 ≤ ZPhi.ofNat (8 * M ^ 3 * L1 ^ 3) := by
    rw [ZPhi.ofNat_eq_ofInt]; exact ZPhi.zero_le_of_nonneg (ZPhi.nonneg_ofInt (Int.natCast_nonneg _))
  have hcomb := ZPhi.le_trans hcoset_lb
    (ZPhi.mul_le_mul_of_nonneg_left h8_nn (ZPhi.le_trans hcoset_le_conv hconv_ub))
  rw [hG2_eq, ZPhi.mul_left_comm] at hcomb
  have hNB2_pos : 0 < N * Bi ^ 2 := by
    have hB2 : 0 < Bi * Bi := Int.mul_pos hBpos hBpos
    have hp := Int.mul_pos hNpos hB2; grind
  refine ⟨S', ξ', hS', ?_⟩
  apply ZPhi.le_of_ofInt_mul_le hNB2_pos
  have hl : ZPhi.ofInt (N * Bi ^ 2) * ZPhi.ofInt (N ^ 2 * Bi ^ 2) = ZPhi.ofInt (N ^ 3 * Bi ^ 4) := by
    rw [← ZPhi.ofInt_mul]; congr 1; grind
  rw [hl]; exact hcomb

end M03Effective
