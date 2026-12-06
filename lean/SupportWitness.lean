module

public import ChallengeDefinitions
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Positivity.Basic

public section

open scoped BigOperators Matrix.Norms.L2Operator

namespace PC005156

theorem matrixEntry_norm_le_operatorNorm {N d : ℕ}
    (A : Operator N d) (a b : Configuration N d) : ‖A a b‖ ≤ ‖A‖ := by
  classical
  let e : EuclideanSpace ℂ (Configuration N d) := PiLp.single 2 b 1
  let w := (EuclideanSpace.equiv (Configuration N d) ℂ).symm (A.mulVec e)
  have hentry : w a = A a b := by
    change (A.mulVec (Pi.single b 1)) a = A a b
    rw [Matrix.mulVec_single_one]
    rfl
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  calc
    ‖A a b‖ = ‖w a‖ := by rw [hentry]
    _ ≤ ‖w‖ := PiLp.norm_apply_le w a
    _ ≤ ‖A‖ * ‖e‖ := A.l2_opNorm_mulVec e
    _ = ‖A‖ := by rw [he, mul_one]

theorem ActsOn.entry_eq_zero_of_diff_outside {N d : ℕ}
    {X : Finset (Fin N)} {A : Operator N d} (h : ActsOn X A)
    {a b : Configuration N d} {i : Fin N} (hi : i ∉ X) (hdiff : a i ≠ b i) :
    A a b = 0 := by
  obtain ⟨L, hL⟩ := h
  have hOutside : ¬ ∀ j : Fin N, j ∉ X → a j = b j := fun h => hdiff (h i hi)
  simpa [hOutside] using hL a b

theorem ActsOn.diagonal_eq_of_agrees_on_support {N d : ℕ}
    {X : Finset (Fin N)} {A : Operator N d} (h : ActsOn X A)
    {a b : Configuration N d} (hagree : ∀ i ∈ X, a i = b i) : A a a = A b b := by
  obtain ⟨L, hL⟩ := h
  have hRestrict : (fun i : {i : Fin N // i ∈ X} => a i.val) = fun i => b i.val := by
    funext i
    exact hagree i.val i.property
  calc
    A a a = L (fun i => a i.val) (fun i => a i.val) := by simpa using hL a a
    _ = L (fun i => b i.val) (fun i => b i.val) := by rw [hRestrict]
    _ = A b b := by simpa using (hL b b).symm

theorem ActsOn.empty_eq_smul_one {N d : ℕ} {A : Operator N d}
    (h : ActsOn ∅ A) : ∃ c : ℂ, A = c • (1 : Operator N d) := by
  classical
  obtain ⟨L, hL⟩ := h
  let z : {i : Fin N // i ∈ (∅ : Finset (Fin N))} → Fin d :=
    fun i => (Finset.notMem_empty i.val i.property).elim
  refine ⟨L z z, ?_⟩
  apply Matrix.ext
  intro a b
  have hRestrict : (fun i : {i : Fin N // i ∈ (∅ : Finset (Fin N))} => a i.val) = z := by
    funext i
    exact (Finset.notMem_empty i.val i.property).elim
  by_cases heq : a = b
  · subst b
    simpa [hRestrict, Matrix.smul_apply] using hL a a
  · have hOutside : ¬ ∀ i : Fin N, i ∉ (∅ : Finset (Fin N)) → a i = b i := by
      intro hSame
      exact heq (funext fun i => hSame i (Finset.notMem_empty i))
    rw [hL a b, ite_eq_right hOutside, Matrix.smul_apply, Matrix.one_apply_ne heq, smul_zero]

private theorem le_weighted_term_norm {N d : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    {X : Finset (Fin N)} (A : Operator N d) :
    ‖A‖ ≤ Real.exp (κ * (X.card : ℝ)) * ‖A‖ := by
  exact le_mul_of_one_le_left (norm_nonneg A) (Real.one_le_exp (by positivity))

theorem centeredSum_norm_le_totalBudget {N d : ℕ} {κ B : ℝ} (hκ : 0 ≤ κ)
    (terms : Finset (Fin N) → Operator N d)
    (hbudget : ∀ i : Fin N, (∑ X : Finset (Fin N),
      if i ∈ X then Real.exp (κ * (X.card : ℝ)) * ‖terms X‖ else 0) ≤ B) :
    ‖(∑ X, terms X) - terms ∅‖ ≤ (N : ℝ) * B := by
  classical
  let g (i : Fin N) (X : Finset (Fin N)) :=
    if i ∈ X then Real.exp (κ * (X.card : ℝ)) * ‖terms X‖ else 0
  have hg (i : Fin N) (X : Finset (Fin N)) : 0 ≤ g i X := by
    dsimp [g]
    split_ifs <;> positivity
  have hcount (X : Finset (Fin N)) (hX : X ∈ Finset.univ.erase ∅) :
      ‖terms X‖ ≤ ∑ i, g i X := by
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hX)
    have hsingle : g i X ≤ ∑ j, g j X :=
      Finset.single_le_sum (fun j _ => hg j X) (Finset.mem_univ i)
    exact (le_weighted_term_norm hκ (terms X)).trans (by simpa [g, hi] using hsingle)
  have hErase : (∑ X, terms X) - terms ∅ = ∑ X ∈ Finset.univ.erase ∅, terms X :=
    (eq_sub_iff_add_eq.mpr (Finset.sum_erase_add _ _ (Finset.mem_univ ∅))).symm
  calc
    ‖(∑ X, terms X) - terms ∅‖ = ‖∑ X ∈ Finset.univ.erase ∅, terms X‖ := by rw [hErase]
    _ ≤ ∑ X ∈ Finset.univ.erase ∅, ‖terms X‖ := norm_sum_le _ _
    _ ≤ ∑ X ∈ Finset.univ.erase ∅, ∑ i, g i X := Finset.sum_le_sum hcount
    _ ≤ ∑ X, ∑ i, g i X := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun X _ _ => Finset.sum_nonneg fun i _ => hg i X)
    _ = ∑ i, ∑ X, g i X := Finset.sum_comm
    _ ≤ ∑ _i : Fin N, B := Finset.sum_le_sum fun i _ => hbudget i
    _ = (N : ℝ) * B := by simp

theorem offDiagonalWitness_le_siteBudget {N d : ℕ} {κ B : ℝ} (hκ : 0 ≤ κ)
    (terms : Finset (Fin N) → Operator N d) (hsupp : ∀ X, ActsOn X (terms X))
    {a b : Configuration N d} {i : Fin N} (hdiff : a i ≠ b i)
    (hbudget : (∑ X : Finset (Fin N),
      if i ∈ X then Real.exp (κ * (X.card : ℝ)) * ‖terms X‖ else 0) ≤ B) :
    ‖(∑ X, terms X) a b‖ ≤ B := by
  calc
    ‖(∑ X, terms X) a b‖ = ‖∑ X, terms X a b‖ := by rw [Matrix.sum_apply]
    _ ≤ ∑ X, ‖terms X a b‖ := norm_sum_le _ _
    _ ≤ ∑ X : Finset (Fin N),
        if i ∈ X then Real.exp (κ * (X.card : ℝ)) * ‖terms X‖ else 0 := by
      apply Finset.sum_le_sum
      intro X _
      by_cases hi : i ∈ X
      · rw [ite_eq_left hi]
        exact (matrixEntry_norm_le_operatorNorm (terms X) a b).trans
          (le_weighted_term_norm hκ (terms X))
      · rw [ite_eq_right hi, (hsupp X).entry_eq_zero_of_diff_outside hi hdiff, norm_zero]
    _ ≤ B := hbudget

theorem diagonalFlipWitness_le_twice_siteBudget {N d : ℕ} {κ B : ℝ} (hκ : 0 ≤ κ)
    (terms : Finset (Fin N) → Operator N d) (hsupp : ∀ X, ActsOn X (terms X))
    {a b : Configuration N d} {i : Fin N} (hagree : ∀ j, j ≠ i → a j = b j)
    (hbudget : (∑ X : Finset (Fin N),
      if i ∈ X then Real.exp (κ * (X.card : ℝ)) * ‖terms X‖ else 0) ≤ B) :
    ‖(∑ X, terms X) a a - (∑ X, terms X) b b‖ ≤ 2 * B := by
  calc
    ‖(∑ X, terms X) a a - (∑ X, terms X) b b‖ =
        ‖∑ X, (terms X a a - terms X b b)‖ := by
      rw [Finset.sum_sub_distrib, Matrix.sum_apply, Matrix.sum_apply]
    _ ≤ ∑ X, ‖terms X a a - terms X b b‖ := norm_sum_le _ _
    _ ≤ ∑ X : Finset (Fin N),
        2 * (if i ∈ X then Real.exp (κ * (X.card : ℝ)) * ‖terms X‖ else 0) := by
      apply Finset.sum_le_sum
      intro X _
      by_cases hi : i ∈ X
      · rw [ite_eq_left hi]
        calc
          ‖terms X a a - terms X b b‖ ≤ ‖terms X a a‖ + ‖terms X b b‖ := norm_sub_le _ _
          _ ≤ ‖terms X‖ + ‖terms X‖ := add_le_add
            (matrixEntry_norm_le_operatorNorm (terms X) a a)
            (matrixEntry_norm_le_operatorNorm (terms X) b b)
          _ ≤ 2 * (Real.exp (κ * (X.card : ℝ)) * ‖terms X‖) := by
            rw [← two_mul]
            exact mul_le_mul_of_nonneg_left (le_weighted_term_norm hκ (terms X)) (by norm_num)
      · have heq : terms X a a = terms X b b :=
          (hsupp X).diagonal_eq_of_agrees_on_support fun j hj =>
            hagree j (fun hji => hi (hji ▸ hj))
        simp [hi, heq]
    _ ≤ 2 * B := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hbudget (by norm_num)

theorem noQuasiLocalLogarithm_of_matrixWitness {N d : ℕ} {U : Operator N d}
    {T κ B : ℝ} (hκ : 0 ≤ κ)
    (hWitness : ∀ K : Operator N d, K.IsHermitian →
      NormedSpace.exp ((-(T : ℂ) * Complex.I) • K) = U →
        ∃ (i : Fin N) (a b : Configuration N d),
          (a i ≠ b i ∧ B < ‖K a b‖) ∨
            ((∀ j, j ≠ i → a j = b j) ∧ 2 * B < ‖K a a - K b b‖)) :
    ¬ HasQuasiLocalLogarithm U T κ B := by
  rintro ⟨K, hHermitian, hexp, terms, hsupport, hK, hbudget⟩
  obtain ⟨i, a, b, hentry | hflip⟩ := hWitness K hHermitian hexp
  · obtain ⟨hdiff, hlarge⟩ := hentry
    rw [hK] at hlarge
    exact (not_le_of_gt hlarge) (offDiagonalWitness_le_siteBudget hκ terms hsupport hdiff (hbudget i))
  · obtain ⟨hagree, hlarge⟩ := hflip
    rw [hK] at hlarge
    exact (not_le_of_gt hlarge)
      (diagonalFlipWitness_le_twice_siteBudget hκ terms hsupport hagree (hbudget i))

#print axioms matrixEntry_norm_le_operatorNorm
#print axioms ActsOn.entry_eq_zero_of_diff_outside
#print axioms ActsOn.diagonal_eq_of_agrees_on_support
#print axioms ActsOn.empty_eq_smul_one
#print axioms centeredSum_norm_le_totalBudget
#print axioms offDiagonalWitness_le_siteBudget
#print axioms diagonalFlipWitness_le_twice_siteBudget
#print axioms noQuasiLocalLogarithm_of_matrixWitness

end PC005156
