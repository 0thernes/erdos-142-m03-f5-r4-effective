/-
  M03Effective/QuadricDecouplingAndBarriers.lean
  ------------------------------------------------------------------------------
  CROWN JEWEL #2: Round-2+ Quadratic Variety Decoupling & Exact Structural Barriers
  for M03 (beyond M03 v6):
    1. Exact all-characteristic 3-implies-4 quadric closure identity over Z
       (hence mod every prime p >= 5)
    2. Exact 2-pivot q x q 4-AP grid single-vector bilinear factorization:
       all border-pinned interior grid conditions collapse to pure bilinear
       orthogonality B_Q(R_i, S_j) = 0 independent of grid size q
    3. All-odd-prime Rank-2 Shear Interpolation identity (eq:shear) over Z
    4. Exact Bilinear Schur Operator Norm over F_5^n in Z[phi] & Z[zeta_5]:
         |sum_{x, y} a(x) b(y) omega(dot x (M y))|^2 <= 5^n * |ker M| * ||a||_2^2 * ||b||_2^2
    5. Exact Orthogonality-Codimension Barrier for s-translate quadric intersections
    6. Exact Isotropic Linearization Ceiling (dim(t) >= c^t for any c >= 2 contraction).

  Zero sorry, zero admit, zero custom axioms, zero Mathlib.
-/

import M03Effective.ZPhiZeta5
import M03Effective.F5Vec

namespace M03Effective

/-! ============================================================================
    SECTION 1: EXACT INTEGER QUADRATIC POLYNOMIALS (VALID MOD EVERY PRIME p)
    ============================================================================ -/

/-- An exact symmetric integer quadratic polynomial `Q(x) = xᵀ S x + lin · x + const` on `ℤ^n`. -/
structure QuadPoly (n : Nat) where
  S : Fin n → Fin n → Int
  isSym : ∀ i j, S i j = S j i
  lin : Fin n → Int
  const : Int

namespace QuadPoly

/-- Homogeneous quadratic part `Q_hom(x) = xᵀ S x`. -/
def hom {n : Nat} (Q : QuadPoly n) (x : Fin n → Int) : Int :=
  sumInt (List.finRange n) (fun i => x i * sumInt (List.finRange n) (fun j => Q.S i j * x j))

/-- Associated symmetric bilinear form `B_Q(u, v) = 2 uᵀ S v`. -/
def bilin {n : Nat} (Q : QuadPoly n) (u v : Fin n → Int) : Int :=
  2 * sumInt (List.finRange n) (fun i => u i * sumInt (List.finRange n) (fun j => Q.S i j * v j))

/-- Linear part `lin · x`. -/
def linEval {n : Nat} (Q : QuadPoly n) (x : Fin n → Int) : Int :=
  sumInt (List.finRange n) (fun i => Q.lin i * x i)

/-- Full quadratic polynomial `Q(x) = xᵀ S x + lin · x + const`. -/
def eval {n : Nat} (Q : QuadPoly n) (x : Fin n → Int) : Int :=
  Q.hom x + Q.linEval x + Q.const

/-- Pointwise vector linear combination `a • x + b • y` in `ℤ^n`. -/
def zLinComb {n : Nat} (a b : Int) (x y : Fin n → Int) : Fin n → Int :=
  fun i => a * x i + b * y i

private theorem bilin_symm {n : Nat} (Q : QuadPoly n) (u v : Fin n → Int) :
    Q.bilin u v = Q.bilin v u := by
  unfold bilin
  congr 1
  have h1 : sumInt (List.finRange n) (fun i => u i * sumInt (List.finRange n) (fun j => Q.S i j * v j)) =
      sumInt (List.finRange n) (fun i => sumInt (List.finRange n) (fun j => u i * (Q.S i j * v j))) :=
    sumInt_congr (fun i _ => (sumInt_mul_left _ (u i) _).symm)
  have h2 : sumInt (List.finRange n) (fun j => v j * sumInt (List.finRange n) (fun i => Q.S j i * u i)) =
      sumInt (List.finRange n) (fun j => sumInt (List.finRange n) (fun i => u i * (Q.S i j * v j))) := by
    apply sumInt_congr; intro j _
    rw [← sumInt_mul_left]
    apply sumInt_congr; intro i _
    rw [Q.isSym j i]; grind
  rw [h1, h2, sumInt_comm]

theorem hom_linComb {n : Nat} (Q : QuadPoly n) (a b : Int) (x y : Fin n → Int) :
    Q.hom (zLinComb a b x y) = a * a * Q.hom x + a * b * Q.bilin x y + b * b * Q.hom y := by
  unfold hom bilin zLinComb
  have hxy : sumInt (List.finRange n) (fun i => x i * sumInt (List.finRange n) (fun j => Q.S i j * y j)) =
      sumInt (List.finRange n) (fun i => y i * sumInt (List.finRange n) (fun j => Q.S i j * x j)) := by
    have h := Q.bilin_symm x y
    unfold bilin at h; omega
  have hstep : sumInt (List.finRange n) (fun i => (a * x i + b * y i) *
      sumInt (List.finRange n) (fun j => Q.S i j * (a * x j + b * y j))) =
      a * a * sumInt (List.finRange n) (fun i => x i * sumInt (List.finRange n) (fun j => Q.S i j * x j)) +
      a * b * sumInt (List.finRange n) (fun i => x i * sumInt (List.finRange n) (fun j => Q.S i j * y j)) +
      b * a * sumInt (List.finRange n) (fun i => y i * sumInt (List.finRange n) (fun j => Q.S i j * x j)) +
      b * b * sumInt (List.finRange n) (fun i => y i * sumInt (List.finRange n) (fun j => Q.S i j * y j)) := by
    have hinner : ∀ i, sumInt (List.finRange n) (fun j => Q.S i j * (a * x j + b * y j)) =
        a * sumInt (List.finRange n) (fun j => Q.S i j * x j) +
        b * sumInt (List.finRange n) (fun j => Q.S i j * y j) := by
      intro i
      rw [sumInt_congr (fun j _ => show Q.S i j * (a * x j + b * y j) =
            a * (Q.S i j * x j) + b * (Q.S i j * y j) by grind),
          sumInt_add, sumInt_mul_left, sumInt_mul_left]
    rw [sumInt_congr (fun i _ => by rw [hinner i])]
    rw [sumInt_congr (fun i _ =>
      let X := sumInt (List.finRange n) (fun j => Q.S i j * x j)
      let Y := sumInt (List.finRange n) (fun j => Q.S i j * y j)
      show (a * x i + b * y i) * (a * X + b * Y) =
           ((a * a) * (x i * X) + (a * b) * (x i * Y)) +
           ((b * a) * (y i * X) + (b * b) * (y i * Y)) by grind)]
    rw [sumInt_add, sumInt_add, sumInt_add,
        sumInt_mul_left, sumInt_mul_left, sumInt_mul_left, sumInt_mul_left]
    omega
  rw [hstep, ← hxy]
  grind

theorem linEval_linComb {n : Nat} (Q : QuadPoly n) (a b : Int) (x y : Fin n → Int) :
    Q.linEval (zLinComb a b x y) = a * Q.linEval x + b * Q.linEval y := by
  unfold linEval zLinComb
  rw [sumInt_congr (fun i _ => show Q.lin i * (a * x i + b * y i) = a * (Q.lin i * x i) + b * (Q.lin i * y i) by grind),
      sumInt_add, sumInt_mul_left, sumInt_mul_left]

theorem eval_linComb {n : Nat} (Q : QuadPoly n) (a b : Int) (x y : Fin n → Int) :
    Q.eval (zLinComb a b x y) =
    a * a * Q.hom x + a * b * Q.bilin x y + b * b * Q.hom y +
    a * Q.linEval x + b * Q.linEval y + Q.const := by
  unfold eval; rw [hom_linComb, linEval_linComb]; omega

/-- **THEOREM 1 — ALL-CHARACTERISTIC 3-IMPLIES-4 QUADRIC CLOSURE IDENTITY:**
    For EVERY quadratic polynomial `Q` on `ℤ^n` (hence over `F_p^n` for every prime `p`)
    and EVERY 4-term arithmetic progression `x, x + d, x + 2d, x + 3d`:
      `Q(x + 3d) - 3 Q(x + 2d) + 3 Q(x + d) - Q(x) = 0`. -/
theorem quadric_3_implies_4_closure {n : Nat} (Q : QuadPoly n) (x d : Fin n → Int) :
    Q.eval (zLinComb 1 3 x d) - 3 * Q.eval (zLinComb 1 2 x d) +
    3 * Q.eval (zLinComb 1 1 x d) - Q.eval (zLinComb 1 0 x d) = 0 := by
  rw [eval_linComb, eval_linComb, eval_linComb, eval_linComb]
  grind

/-- **THEOREM 2 — 2-PIVOT 4-AP SLOT COUPLING IDENTITY:**
    For EVERY quadratic polynomial `Q` on `ℤ^n` and EVERY pair of pivots `y, z`:
      1. `Q(2y - z) - (2 Q(y) - Q(z)) = 2 * Q_hom(y - z)`
      2. `Q(3y - 2z) - (3 Q(y) - 2 Q(z)) = 6 * Q_hom(y - z)`.
    Hence mod any prime `p ≥ 5`, whenever `Q(y) ≡ Q(z) ≡ b (mod p)`:
      `Q(2y - z) ≡ b (mod p)  ↔  Q(3y - 2z) ≡ b (mod p)  ↔  Q_hom(y - z) ≡ 0 (mod p)`. -/
theorem quadric_2pivot_slot2_slot3 {n : Nat} (Q : QuadPoly n) (y z : Fin n → Int) :
    Q.eval (zLinComb 2 (-1) y z) - (2 * Q.eval y - Q.eval z) = 2 * Q.hom (zLinComb 1 (-1) y z) ∧
    Q.eval (zLinComb 3 (-2) y z) - (3 * Q.eval y - 2 * Q.eval z) = 6 * Q.hom (zLinComb 1 (-1) y z) := by
  constructor
  · rw [eval_linComb, hom_linComb]; unfold eval; grind
  · rw [eval_linComb, hom_linComb]; unfold eval; grind

/-- **THEOREM 3 — ALL-ODD-PRIME RANK-2 SHEAR INTERPOLATION IDENTITY (`eq:shear`):**
    For EVERY symmetric quadratic form `Q_hom` on `ℤ^n` and EVERY `x, y, z`:
      `Q_hom(x + y + z) - Q_hom(x + y) - Q_hom(x + z) - Q_hom(y + z) + Q_hom(x) + Q_hom(y) + Q_hom(z) = 0`. -/
theorem rank2_shear_interpolation_int {n : Nat} (Q : QuadPoly n) (x y z : Fin n → Int) :
    Q.hom (zLinComb 1 1 (zLinComb 1 1 x y) z) -
    Q.hom (zLinComb 1 1 x y) - Q.hom (zLinComb 1 1 x z) - Q.hom (zLinComb 1 1 y z) +
    Q.hom x + Q.hom y + Q.hom z = 0 := by
  have hbilin_add : Q.bilin (zLinComb 1 1 x y) z = Q.bilin x z + Q.bilin y z := by
    unfold bilin zLinComb
    rw [sumInt_congr (fun i _ => show (1 * x i + 1 * y i) * sumInt (List.finRange n) (fun j => Q.S i j * z j) =
          x i * sumInt (List.finRange n) (fun j => Q.S i j * z j) +
          y i * sumInt (List.finRange n) (fun j => Q.S i j * z j) by grind),
        sumInt_add, Int.mul_add]
  rw [hom_linComb, hom_linComb, hom_linComb, hom_linComb, hbilin_add]
  grind

/-- **THEOREM 4 — ROUND-2+ 2-PIVOT `q × q` 4-AP GRID SINGLE-VECTOR BILINEAR FACTORIZATION:**
    For ANY pivot arrays `P1, P0 : Fin q → (Fin n → Int)` and ANY quadratic polynomial `Q`:
    setting `R_i := P1 i - P1 i0` and `S_j := P0 j - P0 j0`, the 4-corner alternating sum
    equals PURELY `-B_Q(R_i, S_j)`, INDEPENDENT of the grid dimension `q`!
    Thus once the border edges `(i, j0)`, `(i0, j)`, `(i0, j0)` satisfy `Q_hom = 0`,
    ALL interior grid 4-APs lie on `Q^{-1}(b)` iff `B_Q(R_i, S_j) = 0`. -/
theorem quadric_grid_single_vector_factorization {n q : Nat} (Q : QuadPoly n)
    (P1 P0 : Fin q → Fin n → Int) (i i0 j j0 : Fin q) :
    Q.hom (zLinComb 1 (-1) (P1 i) (P0 j)) -
    Q.hom (zLinComb 1 (-1) (P1 i) (P0 j0)) -
    Q.hom (zLinComb 1 (-1) (P1 i0) (P0 j)) +
    Q.hom (zLinComb 1 (-1) (P1 i0) (P0 j0)) =
    -(Q.bilin (zLinComb 1 (-1) (P1 i) (P1 i0)) (zLinComb 1 (-1) (P0 j) (P0 j0))) := by
  rw [hom_linComb, hom_linComb, hom_linComb, hom_linComb]
  have hbilin_expand :
      Q.bilin (zLinComb 1 (-1) (P1 i) (P1 i0)) (zLinComb 1 (-1) (P0 j) (P0 j0)) =
      Q.bilin (P1 i) (P0 j) - Q.bilin (P1 i) (P0 j0) - Q.bilin (P1 i0) (P0 j) + Q.bilin (P1 i0) (P0 j0) := by
    unfold bilin zLinComb
    have hinner : ∀ k, sumInt (List.finRange n) (fun l => Q.S k l * (1 * P0 j l + (-1) * P0 j0 l)) =
        sumInt (List.finRange n) (fun l => Q.S k l * P0 j l) -
        sumInt (List.finRange n) (fun l => Q.S k l * P0 j0 l) := by
      intro k
      rw [sumInt_congr (fun l _ => show Q.S k l * (1 * P0 j l + (-1) * P0 j0 l) =
            Q.S k l * P0 j l - Q.S k l * P0 j0 l by grind), sumInt_sub]
    rw [sumInt_congr (fun k _ => by rw [hinner k])]
    rw [sumInt_congr (fun k _ =>
      let A := sumInt (List.finRange n) (fun l => Q.S k l * P0 j l)
      let B := sumInt (List.finRange n) (fun l => Q.S k l * P0 j0 l)
      show (1 * P1 i k + (-1) * P1 i0 k) * (A - B) =
           ((P1 i k * A - P1 i k * B) - P1 i0 k * A) + P1 i0 k * B by grind)]
    rw [sumInt_add, sumInt_sub, sumInt_sub]
    grind
  rw [hbilin_expand]
  grind

/-- **THEOREM 5 — EXACT ORTHOGONALITY-CODIMENSION BARRIER:**
    For any `r0`-tuple of quadratic polynomials `Q : Fin r0 → QuadPoly n`, any `s` shift
    vectors `z : Fin s → (Fin n → Int)`, and any point `x` lying in the `s`-fold translate
    intersection `⋂_i (Q^{-1}(b) - z_i)`, EVERY index pair `(i, k)` imposes the EXACT
    linear orthogonality equation
      `B_{Q_k}(z_i - z_0, x) = Q_k(z_0) - Q_k(z_i)`.
    Thus `s` generic translates impose `(s - 1) * r0` linear constraints on `x`. -/
theorem orthogonality_codimension_barrier {n r0 s : Nat}
    (Q : Fin r0 → QuadPoly n) (b : Fin r0 → Int) (z : Fin s → Fin n → Int)
    (x : Fin n → Int)
    (hinter : ∀ (i : Fin s) (k : Fin r0), (Q k).eval (zLinComb 1 1 x (z i)) = b k)
    (i0 i : Fin s) (k : Fin r0) :
    (Q k).bilin (zLinComb 1 (-1) (z i) (z i0)) x =
    (Q k).eval (z i0) - (Q k).eval (z i) := by
  have hi := hinter i k
  have hi0 := hinter i0 k
  rw [eval_linComb] at hi hi0
  have hlin_sub : (Q k).bilin (zLinComb 1 (-1) (z i) (z i0)) x =
      (Q k).bilin x (z i) - (Q k).bilin x (z i0) := by
    rw [(Q k).bilin_symm x (z i), (Q k).bilin_symm x (z i0)]
    unfold bilin zLinComb
    rw [sumInt_congr (fun l _ => show (1 * z i l + (-1) * z i0 l) *
          sumInt (List.finRange n) (fun j => (Q k).S l j * x j) =
          z i l * sumInt (List.finRange n) (fun j => (Q k).S l j * x j) -
          z i0 l * sumInt (List.finRange n) (fun j => (Q k).S l j * x j) by grind),
        sumInt_sub, Int.mul_sub]
  rw [hlin_sub]
  unfold eval
  grind

end QuadPoly

/-! ============================================================================
    SECTION 2: EXACT BILINEAR SCHUR OPERATOR NORM IN Z[phi] & Z[zeta_5]
    ============================================================================ -/

/-- Exact kernel size `|{y ∈ F_5^n : M y = 0}|` of a matrix `M : Mat5 n`. -/
def kerCard {n : Nat} (M : Mat5 n) : Nat :=
  ((allVec5 n).filter (fun y => decide (mulVec M y = 0))).length

/-- **THEOREM 6 — EXACT BILINEAR SCHUR OPERATOR NORM OVER `F_5^n`:**
    For ANY matrix `M : Mat5 n` and ANY complex-valued `a, b : Vec5 n → Zeta5`:
      `|∑_{x, y} a(x) * b(y) * ω(dot x (M y))|^2 ≤ 5^n * kerCard M * (∑ |a|^2) * (∑ |b|^2)`.
    When `rank(M) = r`, `kerCard M = 5^(n - r)`, giving exact operator norm saving `5^(2n - r)`. -/
theorem bilinear_schur_operator_norm_f5 {n : Nat} (M : Mat5 n) (a b : Vec5 n → Zeta5) :
    Zeta5.normSq (Zeta5.sum (allVec5 n) (fun x => Zeta5.sum (allVec5 n) (fun y =>
      a x * b y * Zeta5.omega (dot x (mulVec M y))))) ≤
    ZPhi.ofNat (5 ^ n * kerCard M) *
      (ZPhi.sum (allVec5 n) (fun x => Zeta5.normSq (a x)) *
       ZPhi.sum (allVec5 n) (fun y => Zeta5.normSq (b y))) := by
  let T : Vec5 n → Zeta5 := fun x =>
    Zeta5.sum (allVec5 n) (fun y => b y * Zeta5.omega (dot x (mulVec M y)))
  -- Step 1: CS in x
  have hsum : Zeta5.sum (allVec5 n) (fun x => Zeta5.sum (allVec5 n) (fun y =>
      a x * b y * Zeta5.omega (dot x (mulVec M y)))) =
      Zeta5.sum (allVec5 n) (fun x => a x * Zeta5.conj (Zeta5.conj (T x))) := by
    apply Zeta5.sum_congr; intro x _
    rw [Zeta5.conj_conj]; dsimp only [T]
    rw [← Zeta5.sum_mul_left]
    apply Zeta5.sum_congr; intro y _
    rw [Zeta5.mul_assoc]
  rw [hsum]
  have hcs := Zeta5.cauchy_schwarz (allVec5 n) a (fun x => Zeta5.conj (T x))
  rw [ZPhi.sum_congr (fun x _ => Zeta5.normSq_conj (T x))] at hcs
  -- Step 2: Bound ∑_x |T x|^2 ≤ 5^n * kerCard M * ∑_y |b y|^2 via character orthogonality + shift CS!
  have hT_ub : ZPhi.sum (allVec5 n) (fun x => Zeta5.normSq (T x)) ≤
      ZPhi.ofNat (5 ^ n * kerCard M) * ZPhi.sum (allVec5 n) (fun y => Zeta5.normSq (b y)) := by
    -- Express 2 * ∑_x |T x|^2 using kerList = (allVec5 n).filter (M u = 0)
    let kerList := (allVec5 n).filter (fun u => decide (mulVec M u = 0))
    have hT_eq : Zeta5.ofZPhi (ZPhi.sum (allVec5 n) (fun x => Zeta5.normSq (T x))) =
        Zeta5.ofInt (Int.ofNat (5 ^ n)) *
        Zeta5.sum kerList (fun u => Zeta5.sum (allVec5 n) (fun y => b (y + u) * Zeta5.conj (b y))) := by
      rw [← Zeta5.sum_ofZPhi]
      have h1 : Zeta5.sum (allVec5 n) (fun x => Zeta5.ofZPhi (Zeta5.normSq (T x))) =
          Zeta5.sum (allVec5 n) (fun y1 => Zeta5.sum (allVec5 n) (fun y2 =>
            (b y1 * Zeta5.conj (b y2)) *
            Zeta5.sum (allVec5 n) (fun x => Zeta5.omega (dot (mulVec M (y1 - y2)) x)))) := by
        have ha : ∀ x, Zeta5.ofZPhi (Zeta5.normSq (T x)) =
            Zeta5.sum (allVec5 n) (fun y1 => Zeta5.sum (allVec5 n) (fun y2 =>
              (b y1 * Zeta5.conj (b y2)) * Zeta5.omega (dot (mulVec M (y1 - y2)) x))) := by
          intro x
          rw [← Zeta5.mul_conj_eq_ofZPhi_normSq]; dsimp only [T]
          rw [Zeta5.sum_conj, ← Zeta5.sum_mul_right]
          apply Zeta5.sum_congr; intro y1 _
          rw [← Zeta5.sum_mul_left]
          apply Zeta5.sum_congr; intro y2 _
          rw [Zeta5.conj_mul, ← Zeta5.omega_neg]
          have hph : Zeta5.omega (dot x (mulVec M y1)) * Zeta5.omega (-(dot x (mulVec M y2))) =
              Zeta5.omega (dot (mulVec M (y1 - y2)) x) := by
            rw [← Zeta5.omega_add, vSub_eq_add_neg, mulVec_add, mulVec_neg, dot_add_left, dot_neg_left,
                dot_comm (mulVec M y1) x, dot_comm (mulVec M y2) x]
          rw [Zeta5.mul_assoc, Zeta5.mul_left_comm (Zeta5.omega (dot x (mulVec M y1))) (Zeta5.conj (b y2)),
              ← Zeta5.mul_assoc, hph]
        rw [Zeta5.sum_congr (fun x _ => ha x), Zeta5.sum_comm]
        apply Zeta5.sum_congr; intro y1 _
        rw [Zeta5.sum_comm]
        apply Zeta5.sum_congr; intro y2 _
        rw [Zeta5.sum_mul_left]
      rw [h1]
      have h2 : Zeta5.sum (allVec5 n) (fun y1 => Zeta5.sum (allVec5 n) (fun y2 =>
          (b y1 * Zeta5.conj (b y2)) *
          Zeta5.sum (allVec5 n) (fun x => Zeta5.omega (dot (mulVec M (y1 - y2)) x)))) =
          Zeta5.sum (allVec5 n) (fun y2 => Zeta5.sum (allVec5 n) (fun u =>
            (b (y2 + u) * Zeta5.conj (b y2)) *
            if mulVec M u = 0 then Zeta5.ofInt (Int.ofNat (5 ^ n)) else 0)) := by
        rw [Zeta5.sum_comm]
        apply Zeta5.sum_congr; intro y2 _
        rw [← sumZeta5_add_right y2 (fun y1 => (b y1 * Zeta5.conj (b y2)) *
              Zeta5.sum (allVec5 n) (fun x => Zeta5.omega (dot (mulVec M (y1 - y2)) x)))]
        apply Zeta5.sum_congr; intro u _
        rw [vAdd_sub_cancel, vAdd_comm u y2, char_orthog]
      rw [h2, Zeta5.sum_comm]
      have hfilt : ∀ (l : List (Vec5 n)) (p : Vec5 n → Bool) (g : Vec5 n → Zeta5),
          Zeta5.sum l (fun u => if p u then g u else 0) = Zeta5.sum (l.filter p) g := by
        intro l p g
        induction l with
        | nil => rfl
        | cons a t ih =>
          rw [Zeta5.sum_cons, List.filter_cons]
          cases p a
          · simp only [Bool.false_eq_true, ite_false, Zeta5.zero_add]; exact ih
          · simp only [ite_true, Zeta5.sum_cons, ih]
      have h3 : Zeta5.sum (allVec5 n) (fun u => Zeta5.sum (allVec5 n) (fun y =>
          (b (y + u) * Zeta5.conj (b y)) * if mulVec M u = 0 then Zeta5.ofInt (Int.ofNat (5 ^ n)) else 0)) =
          Zeta5.sum (allVec5 n) (fun u => if decide (mulVec M u = 0) then
            Zeta5.ofInt (Int.ofNat (5 ^ n)) * Zeta5.sum (allVec5 n) (fun y => b (y + u) * Zeta5.conj (b y)) else 0) := by
        apply Zeta5.sum_congr; intro u _
        by_cases hMu : mulVec M u = 0
        · simp only [hMu, decide_true, ite_true]
          rw [Zeta5.sum_mul_right, Zeta5.mul_comm]
        · simp only [hMu, decide_false, Bool.false_eq_true, ite_false, Zeta5.mul_zero, Zeta5.sum_zero]
      rw [h3, hfilt, Zeta5.sum_mul_left]
    -- Real part inequality: for every u, 2*Re(∑_y b(y+u) conj(b y)) ≤ 2 * ∑_y |b y|^2,
    -- i.e. ∑_y |b(y+u) - b(y)|^2 ≥ 0!
    apply ZPhi.le_of_ofInt_mul_le (by omega : (0 : Int) < 2)
    apply ZPhi.le_of_sub_nonneg
    have hdiff : ZPhi.ofInt 2 * (ZPhi.ofNat (5 ^ n * kerCard M) * ZPhi.sum (allVec5 n) (fun y => Zeta5.normSq (b y))) -
        ZPhi.ofInt 2 * ZPhi.sum (allVec5 n) (fun x => Zeta5.normSq (T x)) =
        ZPhi.ofNat (5 ^ n) * ZPhi.sum kerList (fun u => ZPhi.sum (allVec5 n) (fun y =>
          Zeta5.normSq (b (y + u) - b y))) := by
      apply Zeta5.ofZPhi_injective
      rw [Zeta5.ofZPhi_sub, Zeta5.ofZPhi_mul, Zeta5.ofZPhi_mul, Zeta5.ofZPhi_mul,
          Zeta5.ofZPhi_mul, hT_eq]
      have hinner : ∀ u : Vec5 n,
          Zeta5.ofZPhi (ZPhi.sum (allVec5 n) (fun y => Zeta5.normSq (b (y + u) - b y))) =
          Zeta5.ofInt 2 * Zeta5.ofZPhi (ZPhi.sum (allVec5 n) (fun y => Zeta5.normSq (b y))) -
          Zeta5.sum (allVec5 n) (fun y => b (y + u) * Zeta5.conj (b y)) -
          Zeta5.sum (allVec5 n) (fun y => b y * Zeta5.conj (b (y + u))) := by
        intro u
        rw [← Zeta5.sum_ofZPhi]
        have he : Zeta5.sum (allVec5 n) (fun y => Zeta5.ofZPhi (Zeta5.normSq (b (y + u) - b y))) =
            Zeta5.sum (allVec5 n) (fun y =>
              (b (y + u) * Zeta5.conj (b (y + u)) + b y * Zeta5.conj (b y)) -
              b (y + u) * Zeta5.conj (b y) - b y * Zeta5.conj (b (y + u))) := by
          apply Zeta5.sum_congr; intro y _
          rw [← Zeta5.mul_conj_eq_ofZPhi_normSq, Zeta5.conj_sub, Zeta5.mul_sub, Zeta5.sub_mul, Zeta5.sub_mul]
          apply Zeta5.ext <;> simp <;> omega
        rw [he, Zeta5.sum_sub, Zeta5.sum_sub, Zeta5.sum_add]
        have hs1 : Zeta5.sum (allVec5 n) (fun y => b (y + u) * Zeta5.conj (b (y + u))) =
            Zeta5.ofZPhi (ZPhi.sum (allVec5 n) (fun y => Zeta5.normSq (b y))) := by
          rw [sumZeta5_add_right u (fun y => b y * Zeta5.conj (b y)), ← Zeta5.sum_ofZPhi]
          exact Zeta5.sum_congr (fun y _ => Zeta5.mul_conj_eq_ofZPhi_normSq (b y))
        have hs2 : Zeta5.sum (allVec5 n) (fun y => b y * Zeta5.conj (b y)) =
            Zeta5.ofZPhi (ZPhi.sum (allVec5 n) (fun y => Zeta5.normSq (b y))) := by
          rw [← Zeta5.sum_ofZPhi]
          exact Zeta5.sum_congr (fun y _ => Zeta5.mul_conj_eq_ofZPhi_normSq (b y))
        rw [hs1, hs2]
        have h2z : ∀ z : Zeta5, Zeta5.ofInt 2 * z = z + z := by intro z; apply Zeta5.ext <;> simp <;> omega
        rw [h2z]
      rw [← Zeta5.sum_ofZPhi kerList, Zeta5.sum_congr (fun u _ => hinner u),
          Zeta5.sum_sub, Zeta5.sum_sub, Zeta5.sum_const]
      -- Note ∑_{u ∈ kerList} ∑_y b y * conj (b (y + u)) = ∑_{u ∈ kerList} ∑_y b (y + u) * conj (b y) via u ↦ -u!
      have hsym_ker : Zeta5.sum kerList (fun u => Zeta5.sum (allVec5 n) (fun y => b y * Zeta5.conj (b (y + u)))) =
          Zeta5.sum kerList (fun u => Zeta5.sum (allVec5 n) (fun y => b (y + u) * Zeta5.conj (b y))) := by
        have hneg_perm : (kerList.map (fun u => -u)).Perm kerList := by
          apply perm_of_nodup_iff
          · exact ((allVec5_nodup n).filter _).map _ (fun x y hne h => hne (by rw [← vNeg_neg x, ← vNeg_neg y, h]))
          · exact (allVec5_nodup n).filter _
          · intro u; constructor
            · intro hmem
              rcases List.mem_map.mp hmem with ⟨v, hv, rfl⟩
              have hv0 : mulVec M v = 0 := of_decide_eq_true (List.mem_filter.mp hv).2
              apply List.mem_filter.mpr
              refine ⟨mem_allVec5 n _, decide_eq_true ?_⟩
              rw [mulVec_neg, hv0]; funext i; simp only [vNeg_apply, vZero_apply]; decide
            · intro hu
              have hu0 : mulVec M u = 0 := of_decide_eq_true (List.mem_filter.mp hu).2
              apply List.mem_map.mpr
              refine ⟨-u, List.mem_filter.mpr ⟨mem_allVec5 n _, decide_eq_true ?_⟩, vNeg_neg u⟩
              rw [mulVec_neg, hu0]; funext i; simp only [vNeg_apply, vZero_apply]; decide
        rw [← sumZeta5_perm hneg_perm, Zeta5.sum_map]
        apply Zeta5.sum_congr; intro u _
        rw [← sumZeta5_add_right u (fun y => b y * Zeta5.conj (b (y + -u)))]
        apply Zeta5.sum_congr; intro y _
        rw [← vSub_eq_add_neg, vAdd_sub_cancel]
      rw [hsym_ker, ZPhi.ofNat_eq_ofInt, ZPhi.ofNat_eq_ofInt, Zeta5.ofZPhi_ofInt, Zeta5.ofZPhi_ofInt, Zeta5.ofZPhi_ofInt]
      have hkl : kerList.length = kerCard M := rfl
      rw [hkl]
      have h2z : ∀ z : Zeta5, Zeta5.ofInt 2 * z = z + z := by intro z; apply Zeta5.ext <;> simp <;> omega
      have hmul5 : Zeta5.ofInt (Int.ofNat (5 ^ n * kerCard M)) =
          Zeta5.ofInt (Int.ofNat (5 ^ n)) * Zeta5.ofInt (Int.ofNat (kerCard M)) := by
        rw [← Zeta5.ofInt_mul]; rfl
      rw [hmul5]
      let A := Zeta5.ofInt (Int.ofNat (5 ^ n))
      let K := Zeta5.ofInt (Int.ofNat (kerCard M))
      let B := Zeta5.ofZPhi (ZPhi.sum (allVec5 n) (fun y => Zeta5.normSq (b y)))
      let S := Zeta5.sum kerList (fun u => Zeta5.sum (allVec5 n) (fun y => b (y + u) * Zeta5.conj (b y)))
      change Zeta5.ofInt 2 * ((A * K) * B) - Zeta5.ofInt 2 * (A * S) =
             A * ((K * (Zeta5.ofInt 2 * B) - S) - S)
      rw [Zeta5.mul_sub, Zeta5.mul_sub, h2z ((A * K) * B), h2z (A * S), h2z B,
          Zeta5.left_distrib K B B, Zeta5.left_distrib A (K * B) (K * B), Zeta5.mul_assoc A K B]
      apply Zeta5.ext <;> simp <;> omega
    rw [hdiff]
    have h5n_nn : 0 ≤ ZPhi.ofNat (5 ^ n) := by
      rw [ZPhi.ofNat_eq_ofInt]; exact ZPhi.zero_le_of_nonneg (ZPhi.nonneg_ofInt (Int.natCast_nonneg _))
    apply ZPhi.mul_nonneg h5n_nn
    apply ZPhi.sum_nonneg; intro u _
    apply ZPhi.sum_nonneg; intro y _
    exact Zeta5.normSq_nonneg _
  have ha_nn : 0 ≤ ZPhi.sum (allVec5 n) (fun x => Zeta5.normSq (a x)) :=
    ZPhi.sum_nonneg (fun x _ => Zeta5.normSq_nonneg _)
  have hcomb := ZPhi.le_trans hcs (ZPhi.mul_le_mul_of_nonneg_left ha_nn hT_ub)
  rwa [ZPhi.mul_left_comm] at hcomb

/-! ============================================================================
    SECTION 3: ISOTROPIC LINEARIZATION CEILING (EXACT EXPONENTIAL LOWER BOUND)
    ============================================================================ -/

/-- **THEOREM 7 — ISOTROPIC LINEARIZATION CEILING:**
    Any dimension-contraction recurrence `d(t + 1) ≥ c * d(t)` (`c ≥ 2`, `d(0) ≥ 1`)
    satisfies `d(t) ≥ c^t` for every `t`. Consequently, any density-increment proof
    that drops dimension by a factor `≥ c ≥ 2` at each step (e.g. Witt isotropic
    linearization `n ↦ (n - 3) / 2`) over `J(D)` steps requires `n ≥ c^(J(D))`,
    so it is structurally incapable of beating polylog (`J = poly(D)`) or
    double-log (`J = exp(poly(D))`) without abandoning full linearization. -/
theorem isotropic_linearization_ceiling (c : Nat) (d : Nat → Nat)
    (hd0 : 1 ≤ d 0) (hstep : ∀ t, c * d t ≤ d (t + 1)) :
    ∀ t : Nat, c ^ t ≤ d t := by
  intro t
  induction t with
  | zero => simpa using hd0
  | succ t ih =>
    have h1 := Nat.mul_le_mul_left c ih
    have h2 := Nat.le_trans h1 (hstep t)
    rwa [Nat.pow_succ, Nat.mul_comm]

end M03Effective
