module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

open scoped BigOperators Matrix.Norms.L2Operator Topology

namespace PC005156.Witness

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem entry_norm_le (A : Matrix ι ι ℂ) (p q : ι) : ‖A p q‖ ≤ ‖A‖ := by
  let v : EuclideanSpace ℂ ι := PiLp.single 2 q 1
  let w := (EuclideanSpace.equiv ι ℂ).symm (A.mulVec v)
  have hw : w p = A p q := by
    change (A.mulVec (Pi.single q (1 : ℂ))) p = A p q
    simp
  calc
    ‖A p q‖ = ‖w p‖ := by rw [hw]
    _ ≤ ‖w‖ := PiLp.norm_apply_le w p
    _ ≤ ‖A‖ * ‖v‖ := A.l2_opNorm_mulVec v
    _ = ‖A‖ := by simp [v, PiLp.norm_single]

theorem diagonal_commutator_entry (A : Matrix ι ι ℂ) (d : ι → ℂ) (p q : ι)
    (h : d p = d q) : (A * Matrix.diagonal d - Matrix.diagonal d * A) p q = 0 := by
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul, h, mul_comm]

theorem sparse_commutator_entry (A B : Matrix ι ι ℂ) (p q : ι) (γ : ℂ)
    (hCol : ∀ i, B i q = if i = p then γ else 0)
    (hRow : ∀ i, B p i = if i = q then γ else 0) :
    (A * B - B * A) p q = γ * (A p p - A q q) := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, hCol, hRow, mul_ite, ite_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem commutator_norm_le (A E : Matrix ι ι ℂ) :
    ‖A * E - E * A‖ ≤ 2 * ‖A‖ * ‖E‖ := by
  calc
    ‖A * E - E * A‖ ≤ ‖A * E‖ + ‖E * A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖E‖ + ‖E‖ * ‖A‖ := add_le_add (norm_mul_le A E) (norm_mul_le E A)
    _ = _ := by ring

/-- Equal diagonal phases isolate the diagonal gap of a commuting matrix. -/
theorem endpoint_gap_mul_le (A B E : Matrix ι ι ℂ) (d : ι → ℂ) (p q : ι) (β γ : ℂ)
    (hd : d p = d q)
    (hCol : ∀ i, B i q = if i = p then γ else 0)
    (hRow : ∀ i, B p i = if i = q then γ else 0)
    (hComm : Commute A (Matrix.diagonal d + β • B + E)) :
    ‖β‖ * ‖γ‖ * ‖A p p - A q q‖ ≤ 2 * ‖A‖ * ‖E‖ := by
  have h := congrArg (fun M : Matrix ι ι ℂ => M p q)
    (sub_eq_zero.mpr hComm.eq)
  have hd' := diagonal_commutator_entry A d p q hd
  have hb' := sparse_commutator_entry A B p q γ hCol hRow
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h hd' hb'
  have hgap : β * γ * (A p p - A q q) = -((A * E - E * A) p q) := by
    simp only [Matrix.sub_apply]
    linear_combination h - hd' - β * hb'
  calc
    ‖β‖ * ‖γ‖ * ‖A p p - A q q‖ = ‖β * γ * (A p p - A q q)‖ := by simp
    _ = ‖(A * E - E * A) p q‖ := by rw [hgap, norm_neg]
    _ ≤ ‖A * E - E * A‖ := entry_norm_le _ _ _
    _ ≤ 2 * ‖A‖ * ‖E‖ := commutator_norm_le _ _

theorem endpoint_gap_of_factored_error (A B E : Matrix ι ι ℂ) (d : ι → ℂ) (p q : ι)
    (β γ : ℂ) (hβ : β ≠ 0) (hd : d p = d q)
    (hCol : ∀ i, B i q = if i = p then γ else 0)
    (hRow : ∀ i, B p i = if i = q then γ else 0)
    (hComm : Commute A (Matrix.diagonal d + β • (B + E))) :
    ‖γ‖ * ‖A p p - A q q‖ ≤ 2 * ‖A‖ * ‖E‖ := by
  have h := endpoint_gap_mul_le A B (β • E) d p q β γ hd hCol hRow
    (by simpa only [smul_add, add_assoc] using hComm)
  rw [norm_smul] at h
  apply (mul_le_mul_iff_of_pos_left (norm_pos_iff.mpr hβ)).mp
  simpa only [mul_left_comm, mul_comm, mul_assoc] using h

omit [Fintype ι] in
theorem diagonal_gap_unchanged_by_scalar (A : Matrix ι ι ℂ) (p q : ι) (c : ℂ) :
    (A - c • 1) p p - (A - c • 1) q q = A p p - A q q := by
  simp [Matrix.sub_apply, Matrix.smul_apply]

theorem commute_sub_scalar_one (A U : Matrix ι ι ℂ) (c : ℂ) (h : Commute A U) :
    Commute (A - c • 1) U := by
  exact h.sub_left (by simp [Commute, SemiconjBy])

theorem conjugation_edge_upper (A U V : Matrix ι ι ℂ) (p q : ι) (r : ℝ)
    (hCol : ∀ i, V i q = if i = p then 1 else 0)
    (hRow : ∀ i, V p i = if i = q then 1 else 0)
    (hr : ‖star U * V * U - V - Complex.I • (A * V - V * A)‖ ≤ r) :
    ((star U * V * U - V) p q).im ≤ (A p p).re - (A q q).re + r := by
  have hc : ((Complex.I • (A * V - V * A)) p q).im = (A p p).re - (A q q).re := by
    rw [Matrix.smul_apply, sparse_commutator_entry A V p q 1 hCol hRow]
    simp [Complex.mul_im]
  let E := star U * V * U - V - Complex.I • (A * V - V * A)
  have h := (Complex.im_le_norm (E p q)).trans ((entry_norm_le E p q).trans hr)
  have hh : ((star U * V * U - V) p q).im - ((A p p).re - (A q q).re) ≤ r := by
    have he : (E p q).im =
        ((star U * V * U - V) p q).im - ((A p p).re - (A q q).re) := by
      change (((star U * V * U - V - Complex.I • (A * V - V * A)) p q)).im = _
      rw [Matrix.sub_apply, Complex.sub_im, hc]
    exact he ▸ h
  exact sub_le_iff_le_add'.mp hh

theorem diagonal_conjugation_entry (d : ι → ℂ) (V : Matrix ι ι ℂ) (p q : ι) :
    (star (Matrix.diagonal d) * V * Matrix.diagonal d - V) p q =
      (star (d p) * d q - 1) * V p q := by
  have hd : star (Matrix.diagonal d) = Matrix.diagonal (fun i => star (d i)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.star_apply]
    · simp [Matrix.star_apply, h, Ne.symm h]
  rw [hd, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

end Matrix

theorem telescope (a : ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, (a j - a (j + 1))) = a 0 - a N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

theorem summed_witness (a : ℕ → ℝ) (N : ℕ) (h r e : ℝ)
    (hedge : ∀ j ∈ Finset.range N, h ≤ a j - a (j + 1) + r)
    (hgap : a 0 - a N ≤ e) : (N : ℝ) * h ≤ e + (N : ℝ) * r := by
  calc
    (N : ℝ) * h = ∑ _j ∈ Finset.range N, h := by simp
    _ ≤ ∑ j ∈ Finset.range N, (a j - a (j + 1) + r) := Finset.sum_le_sum hedge
    _ = a 0 - a N + (N : ℝ) * r := by rw [Finset.sum_add_distrib, telescope]; simp
    _ ≤ _ := add_le_add hgap le_rfl

theorem conjugation_path_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A U : Matrix ι ι ℂ) (V : ℕ → Matrix ι ι ℂ) (p : ℕ → ι) (N : ℕ) (h r e : ℝ)
    (hCol : ∀ j < N, ∀ i, V j i (p (j + 1)) = if i = p j then 1 else 0)
    (hRow : ∀ j < N, ∀ i, V j (p j) i = if i = p (j + 1) then 1 else 0)
    (hrem : ∀ j < N, ‖star U * V j * U - V j - Complex.I • (A * V j - V j * A)‖ ≤ r)
    (hedge : ∀ j < N, h ≤ ((star U * V j * U - V j) (p j) (p (j + 1))).im)
    (hgap : ‖A (p 0) (p 0) - A (p N) (p N)‖ ≤ e) : (N : ℝ) * h ≤ e + (N : ℝ) * r := by
  apply summed_witness (fun j => (A (p j) (p j)).re)
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    exact (hedge j hj').trans (conjugation_edge_upper A U (V j) (p j) (p (j + 1)) r
      (hCol j hj') (hRow j hj') (hrem j hj'))
  · simpa only [Complex.sub_re] using (Complex.re_le_norm _).trans hgap

theorem overlap_sum_le {V : Type*} [DecidableEq V]
    (supports : Finset (Finset V)) (g : Finset V → ℝ) (hg : ∀ Y, 0 ≤ g Y)
    (b : ℝ) (hb : ∀ i, (∑ Y ∈ supports, if i ∈ Y then g Y else 0) ≤ b)
    (X : Finset V) :
    (∑ Y ∈ supports, if (X ∩ Y).Nonempty then g Y else 0) ≤ (X.card : ℝ) * b := by
  classical
  calc
    (∑ Y ∈ supports, if (X ∩ Y).Nonempty then g Y else 0) ≤
        ∑ Y ∈ supports, ∑ i ∈ X, if i ∈ Y then g Y else 0 := by
      apply Finset.sum_le_sum
      intro Y _
      by_cases h : (X ∩ Y).Nonempty
      · obtain ⟨i, hi⟩ := h
        have hiX := (Finset.mem_inter.mp hi).1
        have hiY := (Finset.mem_inter.mp hi).2
        rw [ite_eq_left ⟨i, hi⟩]
        have hs := Finset.single_le_sum (f := fun j => if j ∈ Y then g Y else 0)
          (fun j _ => by split_ifs; exacts [hg Y, le_rfl]) hiX
        simpa only [ite_eq_left hiY] using hs
      · rw [ite_eq_right h]
        exact Finset.sum_nonneg fun j _ => by split_ifs; exacts [hg Y, le_rfl]
    _ = ∑ i ∈ X, ∑ Y ∈ supports, if i ∈ Y then g Y else 0 := Finset.sum_comm
    _ ≤ ∑ _i ∈ X, b := Finset.sum_le_sum fun i _ => hb i
    _ = (X.card : ℝ) * b := by simp

section DoubleCommutator

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]

private def commutator (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ := A * B - B * A

omit [DecidableEq ι] in
private theorem commutator_sum_left {α : Type*} (s : Finset α)
    (f : α → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :
    commutator (∑ a ∈ s, f a) X = ∑ a ∈ s, commutator (f a) X := by
  simp [commutator, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

omit [DecidableEq ι] in
private theorem commutator_sum_right {α : Type*} (s : Finset α)
    (f : α → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :
    commutator X (∑ a ∈ s, f a) = ∑ a ∈ s, commutator X (f a) := by
  simp [commutator, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

theorem weighted_double_commutator_le (supports : Finset (Finset V))
    (terms : Finset V → Matrix ι ι ℂ) (A X : Matrix ι ι ℂ) (i : V) (b κ : ℝ)
    (hκ : 0 < κ) (hb : 0 ≤ b) (hX : ‖X‖ ≤ 1)
    (hA : A = ∑ Y ∈ supports, terms Y)
    (hi : ∀ Y, i ∉ Y → Commute (terms Y) X)
    (hdisj : ∀ Y Z, Disjoint Y Z → Commute (terms Z) (terms Y))
    (hbudget : ∀ j, (∑ Y ∈ supports,
      if j ∈ Y then Real.exp (κ * (Y.card : ℝ)) * ‖terms Y‖ else 0) ≤ b) :
    ‖A * (A * X - X * A) - (A * X - X * A) * A‖ ≤ 4 * b ^ 2 / κ := by
  classical
  have hb₀ (j : V) : (∑ Y ∈ supports, if j ∈ Y then ‖terms Y‖ else 0) ≤ b := by
    refine (Finset.sum_le_sum ?_).trans (hbudget j)
    intro Y _
    split_ifs
    · exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))
    · exact le_rfl
  have hterm (Y Z : Finset V) (hYi : i ∈ Y) :
      ‖commutator (terms Z) (commutator (terms Y) X)‖ ≤
        (4 * ‖terms Y‖) * (if (Y ∩ Z).Nonempty then ‖terms Z‖ else 0) := by
    by_cases h : (Y ∩ Z).Nonempty
    · rw [ite_eq_left h]
      calc
        _ ≤ (2 * ‖terms Z‖) * ‖commutator (terms Y) X‖ := commutator_norm_le _ _
        _ ≤ (2 * ‖terms Z‖) * ((2 * ‖terms Y‖) * ‖X‖) :=
          mul_le_mul_of_nonneg_left (commutator_norm_le _ _) (by positivity)
        _ ≤ (2 * ‖terms Z‖) * ((2 * ‖terms Y‖) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX (by positivity)) (by positivity)
        _ = _ := by ring
    · rw [ite_eq_right h, mul_zero]
      have hYZ : Disjoint Y Z := Finset.disjoint_left.mpr fun j hY hZ =>
        h ⟨j, Finset.mem_inter.mpr ⟨hY, hZ⟩⟩
      have hZ : i ∉ Z := Finset.disjoint_left.mp hYZ hYi
      have hZY := hdisj Y Z hYZ
      have hZX := hi Z hZ
      have hz : Commute (terms Z) (commutator (terms Y) X) :=
        (hZY.mul_right hZX).sub_right (hZX.mul_right hZY)
      have hz' : commutator (terms Z) (commutator (terms Y) X) = 0 := sub_eq_zero.mpr hz.eq
      rw [hz', norm_zero]
  have hinner (Y : Finset V) :
      (∑ Z ∈ supports, ‖commutator (terms Z) (commutator (terms Y) X)‖) ≤
        if i ∈ Y then (4 * ‖terms Y‖) * ((Y.card : ℝ) * b) else 0 := by
    by_cases h : i ∈ Y
    · rw [ite_eq_left h]
      calc
        _ ≤ ∑ Z ∈ supports, (4 * ‖terms Y‖) *
            (if (Y ∩ Z).Nonempty then ‖terms Z‖ else 0) :=
          Finset.sum_le_sum fun Z _ => hterm Y Z h
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (overlap_sum_le supports (fun Z => ‖terms Z‖)
            (fun _ => norm_nonneg _) b hb₀ Y) (by positivity)
    · rw [ite_eq_right h]
      have hy : commutator (terms Y) X = 0 := sub_eq_zero.mpr (hi Y h).eq
      simp only [hy]
      simp [commutator]
  have hweight (Y : Finset V) :
      (Y.card : ℝ) * ‖terms Y‖ ≤ (Real.exp (κ * (Y.card : ℝ)) * ‖terms Y‖) / κ := by
    refine (le_div_iff₀ hκ).2 ?_
    calc
      (Y.card : ℝ) * ‖terms Y‖ * κ = (κ * (Y.card : ℝ)) * ‖terms Y‖ := by ring
      _ ≤ Real.exp (κ * (Y.card : ℝ)) * ‖terms Y‖ :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (κ * (Y.card : ℝ))])
          (norm_nonneg _)
  change ‖commutator A (commutator A X)‖ ≤ _
  calc
    ‖commutator A (commutator A X)‖ =
        ‖∑ Y ∈ supports, ∑ Z ∈ supports, commutator (terms Z) (commutator (terms Y) X)‖ := by
      rw [hA, commutator_sum_left supports terms X, commutator_sum_right]
      simp only [commutator_sum_left]
    _ ≤ ∑ Y ∈ supports, ∑ Z ∈ supports, ‖commutator (terms Z) (commutator (terms Y) X)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ Y ∈ supports, if i ∈ Y then (4 * ‖terms Y‖) * ((Y.card : ℝ) * b) else 0 :=
      Finset.sum_le_sum fun Y _ => hinner Y
    _ ≤ ∑ Y ∈ supports, (4 * b / κ) *
        (if i ∈ Y then Real.exp (κ * (Y.card : ℝ)) * ‖terms Y‖ else 0) := by
      refine Finset.sum_le_sum fun Y _ => ?_
      split_ifs
      · calc
          _ = (4 * b) * ((Y.card : ℝ) * ‖terms Y‖) := by ring
          _ ≤ (4 * b) * ((Real.exp (κ * (Y.card : ℝ)) * ‖terms Y‖) / κ) :=
            mul_le_mul_of_nonneg_left (hweight Y) (by positivity)
          _ = _ := by ring
      · simp
    _ ≤ (4 * b / κ) * b := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hbudget i) (by positivity)
    _ = _ := by ring

end DoubleCommutator

section Remainder

open NormedSpace Set

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

theorem hasDerivAt_exp_conjugation (A X : 𝔸) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • A) * X * exp (s • (-A)))
      (exp (t • A) * (A * X - X * A) * exp (t • (-A))) t := by
  have hp := hasDerivAt_exp_smul_const A t
  have hn := hasDerivAt_exp_smul_const' (-A) t
  convert (hp.mul_const X).mul hn using 1
  simp only [mul_neg, sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_assoc]

/-- Two applications of the mean-value bound control the conjugation remainder. -/
theorem exp_conjugation_remainder [StarRing 𝔸] [CStarRing 𝔸] (A X : 𝔸)
    (hA : ∀ t : ℝ, t • A ∈ skewAdjoint 𝔸) :
    ‖exp A * X * exp (-A) - X - (A * X - X * A)‖ ≤
      ‖A * (A * X - X * A) - (A * X - X * A) * A‖ := by
  let f (t : ℝ) := exp (t • A) * X * exp (t • (-A))
  let c := A * X - X * A
  let df (t : ℝ) := exp (t • A) * c * exp (t • (-A))
  let d := A * c - c * A
  let ddf (t : ℝ) := exp (t • A) * d * exp (t • (-A))
  have hf (t : ℝ) : HasDerivAt f (df t) t := hasDerivAt_exp_conjugation A X t
  have hdf (t : ℝ) : HasDerivAt df (ddf t) t := hasDerivAt_exp_conjugation A c t
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hU (t : ℝ) : exp (t • A) ∈ unitary 𝔸 :=
    exp_mem_unitary_of_mem_skewAdjoint (hA t)
  have hUneg (t : ℝ) : exp (t • (-A)) ∈ unitary 𝔸 := by
    rw [smul_neg, ← neg_smul]
    exact hU (-t)
  have hnorm (t : ℝ) : ‖ddf t‖ = ‖d‖ := by
    dsimp only [ddf]
    rw [CStarRing.norm_mul_mem_unitary _ (hUneg t), CStarRing.norm_mem_unitary_mul _ (hU t)]
  let r (t : ℝ) := f t - t • df 0
  have hr (t : ℝ) : HasDerivAt r (df t - df 0) t := by
    simpa only [r, id_eq, one_smul] using (hf t).fun_sub ((hasDerivAt_id t).smul_const (df 0))
  have hb (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ‖df t - df 0‖ ≤ ‖d‖ := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s (_ : s ∈ Icc (0 : ℝ) 1) => (hdf s).hasDerivWithinAt)
      (fun s _ => (hnorm s).le) t (Ico_subset_Icc_self ht)
    rw [sub_zero] at h
    exact h.trans (mul_le_of_le_one_right (norm_nonneg _) ht.2.le)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hr t).hasDerivWithinAt) hb
  simpa [r, f, df, c, d, sub_right_comm] using h

end Remainder

theorem hermitian_conjugation_remainder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A X : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    ‖star (NormedSpace.exp ((-Complex.I) • A)) * X * NormedSpace.exp ((-Complex.I) • A)
      - X - Complex.I • (A * X - X * A)‖ ≤
      ‖A * (A * X - X * A) - (A * X - X * A) * A‖ := by
  let realAlgebra : NormedAlgebra ℝ (Matrix ι ι ℂ) := .restrictScalars ℝ ℂ (Matrix ι ι ℂ)
  have hskew : Complex.I • A ∈ skewAdjoint (Matrix ι ι ℂ) :=
    hA.isSelfAdjoint.smul_mem_skewAdjoint Complex.conj_I
  have hneg : -(Complex.I • A) = (-Complex.I) • A := (neg_smul _ _).symm
  have hstar : star (NormedSpace.exp ((-Complex.I) • A)) = NormedSpace.exp (Complex.I • A) := by
    rw [NormedSpace.star_exp, star_smul, hA.star_eq]
    simp
  have hc : (Complex.I • A) * X - X * (Complex.I • A) = Complex.I • (A * X - X * A) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_sub]
  have hd (Y : Matrix ι ι ℂ) :
      (Complex.I • A) * (Complex.I • Y) - (Complex.I • Y) * (Complex.I • A) =
        -(A * Y - Y * A) := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul]
    abel
  have h := @exp_conjugation_remainder (Matrix ι ι ℂ) _ realAlgebra _ _ _ (Complex.I • A) X (fun t => by
    have ht : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
    change (t : ℂ) • (Complex.I • A) ∈ skewAdjoint (Matrix ι ι ℂ)
    rw [skewAdjoint.mem_iff, star_smul, ht, skewAdjoint.mem_iff.mp hskew, smul_neg])
  rw [hneg, ← hstar, hc, hd, norm_neg] at h
  exact h

theorem sine_lower_bound (N : ℕ) (hN : 4 ≤ N) :
    4 / (N : ℝ) ≤ Real.sin (2 * Real.pi / N) := by
  have hn : 4 ≤ (N : ℝ) := by exact_mod_cast hN
  have hn' : (0 : ℝ) < N := lt_of_lt_of_le (by norm_num) hn
  have hle : 2 * Real.pi / N ≤ Real.pi / 2 := by
    apply (div_le_iff₀ hn').2
    nlinarith [Real.pi_pos]
  have h := Real.mul_le_sin (x := 2 * Real.pi / N) (by positivity) hle
  convert h using 1
  field_simp [Real.pi_ne_zero]
  ring

theorem eventually_conjugation_edge_lower {α ι : Type*} [Fintype ι] [DecidableEq ι]
    {l : Filter α} (U : α → Matrix ι ι ℂ) (D : Matrix ι ι ℂ) (hU : Filter.Tendsto U l (𝓝 D))
    (V : ℕ → Matrix ι ι ℂ) (p : ℕ → ι) (N : ℕ) (hN : 0 < N)
    (hD : ∀ j < N, 4 / (N : ℝ) ≤ ((star D * V j * D - V j) (p j) (p (j + 1))).im) :
    ∀ᶠ x in l, ∀ j < N, 3 / (N : ℝ) ≤ ((star (U x) * V j * U x - V j) (p j) (p (j + 1))).im := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [← Finset.mem_range]
  apply (Filter.eventually_all_finset (Finset.range N)).mpr
  intro j hj
  have hMatrix : Continuous (fun M : Matrix ι ι ℂ => star M * V j * M - V j) :=
    ((continuous_star.mul continuous_const).mul continuous_id).sub continuous_const
  have hEntry : Continuous (fun M : Matrix ι ι ℂ => ((star M * V j * M - V j) (p j) (p (j + 1))).im) :=
    Complex.continuous_im.comp (hMatrix.matrix_elem (p j) (p (j + 1)))
  have hD' := hD j (Finset.mem_range.mp hj)
  have ht : 3 / (N : ℝ) < ((star D * V j * D - V j) (p j) (p (j + 1))).im :=
    (div_lt_div_of_pos_right (by norm_num) hn).trans_le hD'
  exact ((hEntry.continuousAt.tendsto.comp hU).eventually (lt_mem_nhds ht)).mono fun _ h => h.le

theorem eventually_small_centered_error {α ι : Type*} [Fintype ι] [DecidableEq ι]
    {l : Filter α} (E : α → Matrix ι ι ℂ) (hE : Filter.Tendsto E l (𝓝 0))
    (M : ℝ) (γ : ℂ) (hγ : γ ≠ 0) : ∀ᶠ x in l, 2 * M * ‖E x‖ ≤ ‖γ‖ := by
  have h : Filter.Tendsto (fun x => (2 * M) * ‖E x‖) l (𝓝 0) := by
    simpa using Filter.Tendsto.const_mul (2 * M) hE.norm
  exact (h.eventually (gt_mem_nhds (norm_pos_iff.mpr hγ))).mono fun _ hx => hx.le

/-- The error in the tangent expansion and every edge increment can be estimated
before choosing a logarithm. These finite-size bounds rule out a small action. -/
theorem resonant_tangent_contradiction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A U B E : Matrix ι ι ℂ) (d : ι → ℂ) (c β γ : ℂ) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (V : ℕ → Matrix ι ι ℂ) (p : ℕ → ι) (N : ℕ) (hN : 0 < N) (r : ℝ)
    (hA : A.IsHermitian) (hExp : NormedSpace.exp ((-Complex.I) • A) = U)
    (hU : U = Matrix.diagonal d + β • (B + E)) (hd : d (p 0) = d (p N))
    (hBCol : ∀ i, B i (p N) = if i = p 0 then γ else 0)
    (hBRow : ∀ i, B (p 0) i = if i = p N then γ else 0)
    (hVCol : ∀ j < N, ∀ i, V j i (p (j + 1)) = if i = p j then 1 else 0)
    (hVRow : ∀ j < N, ∀ i, V j (p j) i = if i = p (j + 1) then 1 else 0)
    (hE : 2 * ‖A - c • 1‖ * ‖E‖ ≤ ‖γ‖)
    (hDouble : ∀ j < N, ‖A * (A * V j - V j * A) - (A * V j - V j * A) * A‖ ≤ r)
    (hEdge : ∀ j < N, 3 / (N : ℝ) ≤ ((star U * V j * U - V j) (p j) (p (j + 1))).im)
    (hSmall : (N : ℝ) * r < 2) : False := by
  let +nondep : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ (Matrix ι ι ℂ)
  have hComm : Commute (A - c • 1) (Matrix.diagonal d + β • (B + E)) := by
    rw [← hU, ← hExp]
    exact commute_sub_scalar_one _ _ c (((Commute.refl A).smul_right (-Complex.I)).exp_right)
  have hgap := endpoint_gap_of_factored_error (A - c • 1) B E d (p 0) (p N)
    β γ hβ hd hBCol hBRow hComm
  rw [diagonal_gap_unchanged_by_scalar] at hgap
  have hgap' : ‖A (p 0) (p 0) - A (p N) (p N)‖ ≤ 1 := by
    apply (mul_le_mul_iff_of_pos_left (norm_pos_iff.mpr hγ)).mp
    simpa only [mul_one] using hgap.trans hE
  have hrem (j : ℕ) (hj : j < N) :
      ‖star U * V j * U - V j - Complex.I • (A * V j - V j * A)‖ ≤ r := by
    rw [← hExp]
    exact (hermitian_conjugation_remainder A (V j) hA).trans (hDouble j hj)
  have hpath := conjugation_path_upper A U V p N (3 / (N : ℝ)) r 1
    hVCol hVRow hrem hEdge hgap'
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have heq : (N : ℝ) * (3 / (N : ℝ)) = 3 := by field_simp
  rw [heq] at hpath
  linarith

#print axioms endpoint_gap_of_factored_error
#print axioms conjugation_path_upper
#print axioms weighted_double_commutator_le
#print axioms hermitian_conjugation_remainder
#print axioms sine_lower_bound
#print axioms eventually_conjugation_edge_lower
#print axioms eventually_small_centered_error
#print axioms resonant_tangent_contradiction

end PC005156.Witness
