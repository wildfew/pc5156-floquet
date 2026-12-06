import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.NoncommRing
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith

section

open Filter MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator Topology

namespace PC005156

abbrev Configuration (sites levels : Nat) := (i : Fin sites) → Fin levels

abbrev Operator (sites levels : Nat) :=
  Matrix (Configuration sites levels) (Configuration sites levels) Complex

/-- A local operator acts by a single kernel on the selected sites. The identity
on the remaining sites supplies the entrywise matching condition. -/
def ActsOn {N d : Nat} (sites : Finset (Fin N)) (M : Operator N d) : Prop := by
  classical
  let restrict (a : Configuration N d) (i : {j : Fin N // j ∈ sites}) : Fin d := a i.1
  exact ∃ K : Matrix (_ → Fin d) (_ → Fin d) Complex,
    ∀ (a b : Configuration N d), M a b =
      if ∀ i, i ∉ sites → a i = b i then K (restrict a) (restrict b) else 0

def totalHamiltonian {N d : Nat}
    (interaction : Finset (Fin N) → Real → Operator N d) (time : Real) : Operator N d :=
  Finset.univ.sum (fun support => interaction support time)

structure LocalDrive (N d k : Nat) (T J : Real) where
  terms : Finset (Fin N) → Real → Operator N d
  supported : ∀ support time, ActsOn support (terms support time)
  fewBody : ∀ support time, k < support.card → terms support time = 0
  localBound : ∀ (site : Fin N) (time : Real),
    Finset.univ.sum (fun support => if site ∈ support then ‖terms support time‖ else 0) ≤ J
  hermitian : ∀ time, Matrix.IsHermitian (totalHamiltonian terms time)
  periodic : Function.Periodic (totalHamiltonian terms) T
  integrable : IntervalIntegrable (totalHamiltonian terms) MeasureTheory.volume 0 T

/-- The period map is the value at the final time of the integral evolution. -/
def IsPropagator {N d : Nat} (generator path : Real → Operator N d) (period : Real) : Prop :=
  let timeWindow := Set.Icc (0 : Real) period
  let velocity := fun time : Real => (-Complex.I) • (generator time * path time)
  let integralEquation := fun time : Real =>
    path time = 1 + ∫ u in (0 : Real)..time, velocity u
  ContinuousOn path timeWindow ∧
    IntervalIntegrable velocity MeasureTheory.volume 0 period ∧
      ∀ time ∈ timeWindow, integralEquation time

def HasQuasiLocalLogarithm {N d : Nat} (periodMap : Operator N d)
    (period weight budget : Real) : Prop :=
  let localCost := fun (parts : Finset (Fin N) → Operator N d) (site : Fin N) =>
    Finset.univ.sum fun support =>
      if site ∈ support then Real.exp (weight * (support.card : Real)) * ‖parts support‖ else 0
  ∃ staticGenerator : Operator N d, Matrix.IsHermitian staticGenerator ∧
    NormedSpace.exp ((-(period : Complex) * Complex.I) • staticGenerator) = periodMap ∧
      ∃ parts : Finset (Fin N) → Operator N d,
        (∀ support, ActsOn support (parts support)) ∧
          staticGenerator = Finset.univ.sum parts ∧ ∀ site, localCost parts site ≤ budget

def UniformSublinearThreshold (d k : Nat) : Prop :=
  let works (threshold : Nat → Real) (constant weight : Real) :=
    ∀ (sites : Nat) (strength period : Real),
      0 < sites → 0 ≤ strength → 0 < period → strength * threshold sites ≤ period⁻¹ →
        ∀ (drive : LocalDrive sites d k period strength) (evolution : Real → Operator sites d),
          IsPropagator (totalHamiltonian drive.terms) evolution period →
            HasQuasiLocalLogarithm (evolution period) period weight (constant * strength)
  ∃ (threshold : Nat → Real) (constant weight : Real),
    (∀ sites, 0 ≤ threshold sites) ∧ 0 < constant ∧ 0 < weight ∧
      Tendsto (fun sites => threshold sites / (sites : Real)) atTop (𝓝 0) ∧
        works threshold constant weight

end PC005156

end

section

namespace PC005156

/-- A refutation at the fixed dimensions `d = 2` and `k = 2`. -/
def NegativeTarget : Prop := ¬ UniformSublinearThreshold 2 2

/-- The negation of the universally quantified registered assertion. -/
def UniversalNegativeTarget : Prop := ¬ ∀ (d k : ℕ), 0 < d → UniformSublinearThreshold d k

theorem universalNegativeTarget_of_negativeTarget (h : NegativeTarget) :
    UniversalNegativeTarget := by
  intro hPositive
  exact h (hPositive 2 2 (by decide))

#print axioms universalNegativeTarget_of_negativeTarget

end PC005156

end

section

open Filter
open scoped Topology

namespace PC005156

/-- Counterexamples at unbounded sizes whose frequency is at least a positive multiple of `NJ`.
The multiple may depend on the proposed constants `C` and `κ`. -/
def LinearCounterexamples : Prop :=
  ∀ C κ : ℝ, 0 < C → 0 < κ → ∃ a : ℝ, 0 < a ∧
    ∀ n₀ : ℕ, ∃ (N : ℕ) (J T : ℝ), n₀ ≤ N ∧ 0 < N ∧ 0 ≤ J ∧ 0 < T ∧
      J * (a * (N : ℝ)) ≤ T⁻¹ ∧
      ∃ (drive : LocalDrive N 2 2 T J) (U : ℝ → Operator N 2),
        IsPropagator (totalHamiltonian drive.terms) U T ∧
          ¬ HasQuasiLocalLogarithm (U T) T κ (C * J)

theorem negativeTarget_of_linearCounterexamples (hfam : LinearCounterexamples) :
    NegativeTarget := by
  rintro ⟨f, C, κ, _, hC, hκ, htendsto, hthreshold⟩
  obtain ⟨a, ha, hcounter⟩ := hfam C κ hC hκ
  have hevent : ∀ᶠ N in atTop, f N / (N : ℝ) < a :=
    htendsto.eventually (gt_mem_nhds ha)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hevent
  obtain ⟨N, J, T, hsize, hN, hJ, hT, hfreq, drive, U, hprop, hbad⟩ := hcounter n₀
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hfN : f N ≤ a * (N : ℝ) := ((div_lt_iff₀ hNreal).mp (hn₀ N hsize)).le
  have hhigh : J * f N ≤ T⁻¹ := (mul_le_mul_of_nonneg_left hfN hJ).trans hfreq
  exact hbad (hthreshold N J T hN hJ hT hhigh drive U hprop)

/-- A family at `J = 1` and `T = x / N` whose dimensionless logarithm budgets have
the lower bound `1 ≤ M * N * (T * B) ^ 2`. The constant `M` may depend on `κ`. -/
def HomogeneousNormFamily : Prop :=
  ∃ x : ℝ, 0 < x ∧ ∀ κ : ℝ, 0 < κ → ∃ M : ℝ, 0 ≤ M ∧
    ∀ N : ℕ, 4 ≤ N →
      ∃ (drive : LocalDrive N 2 2 (x / (N : ℝ)) 1) (U : ℝ → Operator N 2),
        IsPropagator (totalHamiltonian drive.terms) U (x / (N : ℝ)) ∧
          ∀ B : ℝ, HasQuasiLocalLogarithm (U (x / (N : ℝ))) (x / (N : ℝ)) κ B →
            1 ≤ M * (N : ℝ) * ((x / (N : ℝ)) * B) ^ 2

theorem linearCounterexamples_of_homogeneousNormFamily (hfam : HomogeneousNormFamily) :
    LinearCounterexamples := by
  obtain ⟨x, hx, hfamily⟩ := hfam
  intro C κ _ hκ
  obtain ⟨M, _, hnorm⟩ := hfamily κ hκ
  refine ⟨x⁻¹, inv_pos.mpr hx, ?_⟩
  intro n₀
  obtain ⟨m, hm⟩ := exists_nat_gt (M * (x * C) ^ 2)
  let N := max n₀ (max 4 m)
  have hn₀ : n₀ ≤ N := le_max_left _ _
  have hfour : 4 ≤ N := (le_max_left 4 m).trans (le_max_right n₀ _)
  have hmN : m ≤ N := (le_max_right 4 m).trans (le_max_right n₀ _)
  have hN : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hfour
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hNlarge : M * (x * C) ^ 2 < (N : ℝ) := hm.trans_le (by exact_mod_cast hmN)
  obtain ⟨drive, U, hprop, hbudget⟩ := hnorm N hfour
  refine ⟨N, 1, x / (N : ℝ), hn₀, hN, zero_le_one, div_pos hx hNreal, ?_,
    drive, U, hprop, ?_⟩
  · simp [div_eq_mul_inv, mul_comm]
  · intro hlog
    rw [mul_one] at hlog
    have hsmall := hbudget C hlog
    have heq : M * (N : ℝ) * ((x / (N : ℝ)) * C) ^ 2 =
        (M * (x * C) ^ 2) / (N : ℝ) := by
      field_simp
    rw [heq, le_div_iff₀ hNreal, one_mul] at hsmall
    exact (not_le_of_gt hNlarge) hsmall

theorem negativeTarget_of_homogeneousNormFamily (hfam : HomogeneousNormFamily) :
    NegativeTarget :=
  negativeTarget_of_linearCounterexamples (linearCounterexamples_of_homogeneousNormFamily hfam)

#print axioms negativeTarget_of_linearCounterexamples
#print axioms linearCounterexamples_of_homogeneousNormFamily
#print axioms negativeTarget_of_homogeneousNormFamily

end PC005156

end

section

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

end

section

open scoped BigOperators

namespace PC005156

private theorem ActsOn.entry_eq_of_restrictions {N d : ℕ}
    {X : Finset (Fin N)} {A : Operator N d} (hA : ActsOn X A)
    {a b c e : Configuration N d}
    (hab : ∀ i, i ∉ X → a i = b i) (hce : ∀ i, i ∉ X → c i = e i)
    (hac : ∀ i ∈ X, a i = c i) (hbe : ∀ i ∈ X, b i = e i) : A a b = A c e := by
  obtain ⟨L, hL⟩ := hA
  have hl : (fun i : {i : Fin N // i ∈ X} => a i.val) = fun i => c i.val :=
    funext fun i => hac i.val i.property
  have hr : (fun i : {i : Fin N // i ∈ X} => b i.val) = fun i => e i.val :=
    funext fun i => hbe i.val i.property
  rw [hL a b, hL c e, ite_eq_left hab, ite_eq_left hce]
  exact congrArg₂ (fun row col => L row col) hl hr

theorem ActsOn.mul_entry_eq_zero_of_diff_outside_union {N d : ℕ}
    {X Y : Finset (Fin N)} {A B : Operator N d} (hA : ActsOn X A) (hB : ActsOn Y B)
    {a b : Configuration N d} {i : Fin N} (hi : i ∉ X ∪ Y) (hdiff : a i ≠ b i) :
    (A * B) a b = 0 := by
  have hiX : i ∉ X := fun h => hi (Finset.mem_union.mpr (Or.inl h))
  have hiY : i ∉ Y := fun h => hi (Finset.mem_union.mpr (Or.inr h))
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro c _
  by_cases hac : a i = c i
  · have hcb : c i ≠ b i := fun h => hdiff (hac.trans h)
    rw [hB.entry_eq_zero_of_diff_outside hiY hcb, mul_zero]
  · rw [hA.entry_eq_zero_of_diff_outside hiX hac, zero_mul]

private theorem mul_apply_eq_splice {N d : ℕ}
    {X Y : Finset (Fin N)} {A B : Operator N d} (hA : ActsOn X A) (hB : ActsOn Y B)
    (hXY : Disjoint X Y) (a b : Configuration N d) :
    let c₀ : Configuration N d := fun i => if i ∈ X then b i else a i
    (A * B) a b = A a c₀ * B c₀ b := by
  classical
  let c₀ : Configuration N d := fun i => if i ∈ X then b i else a i
  change (A * B) a b = A a c₀ * B c₀ b
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_single c₀
  · intro c _ hne
    by_cases hac : ∀ i, i ∉ X → a i = c i
    · by_cases hcb : ∀ i, i ∉ Y → c i = b i
      · exfalso
        apply hne
        funext i
        by_cases hi : i ∈ X
        · have hiY : i ∉ Y := fun h => Finset.disjoint_left.mp hXY hi h
          simpa [c₀, hi] using hcb i hiY
        · simpa [c₀, hi] using (hac i hi).symm
      · obtain ⟨i, hi⟩ := not_forall.mp hcb
        obtain ⟨hiY, hdiff⟩ := not_imp.mp hi
        rw [hB.entry_eq_zero_of_diff_outside hiY hdiff, mul_zero]
    · obtain ⟨i, hi⟩ := not_forall.mp hac
      obtain ⟨hiX, hdiff⟩ := not_imp.mp hi
      rw [hA.entry_eq_zero_of_diff_outside hiX hdiff, zero_mul]
  · simp

/-- Matrix operators supported on disjoint sets of sites commute. -/
theorem ActsOn.commute_of_disjoint {N d : ℕ}
    {X Y : Finset (Fin N)} {A B : Operator N d} (hA : ActsOn X A) (hB : ActsOn Y B)
    (hXY : Disjoint X Y) : Commute A B := by
  classical
  show A * B = B * A
  apply Matrix.ext
  intro a b
  by_cases hab : ∀ i, i ∉ X ∪ Y → a i = b i
  · rw [mul_apply_eq_splice hA hB hXY, mul_apply_eq_splice hB hA hXY.symm]
    let s : Configuration N d := fun i => if i ∈ X then b i else a i
    let t : Configuration N d := fun i => if i ∈ Y then b i else a i
    change A a s * B s b = B a t * A t b
    have hAs : ∀ i, i ∉ X → a i = s i := fun i hi => by simp [s, hi]
    have hBt : ∀ i, i ∉ Y → a i = t i := fun i hi => by simp [t, hi]
    have hAt : ∀ i, i ∉ X → t i = b i := by
      intro i hi
      by_cases hiY : i ∈ Y
      · simp [t, hiY]
      · have hiUnion : i ∉ X ∪ Y := fun h => (Finset.mem_union.mp h).elim hi hiY
        simpa [t, hiY] using hab i hiUnion
    have hBs : ∀ i, i ∉ Y → s i = b i := by
      intro i hi
      by_cases hiX : i ∈ X
      · simp [s, hiX]
      · have hiUnion : i ∉ X ∪ Y := fun h => (Finset.mem_union.mp h).elim hiX hi
        simpa [s, hiX] using hab i hiUnion
    have hAeq : A a s = A t b := hA.entry_eq_of_restrictions hAs hAt
      (fun i hi => by have hy : i ∉ Y := fun hy => Finset.disjoint_left.mp hXY hi hy
                      simp [t, hy])
      (fun i hi => by simp [s, hi])
    have hBeq : B s b = B a t := hB.entry_eq_of_restrictions hBs hBt
      (fun i hi => by have hx : i ∉ X := fun hx => Finset.disjoint_left.mp hXY hx hi
                      simp [s, hx])
      (fun i hi => by simp [t, hi])
    rw [hAeq, hBeq, mul_comm]
  · obtain ⟨i, hi⟩ := not_forall.mp hab
    obtain ⟨hiUnion, hdiff⟩ := not_imp.mp hi
    rw [hA.mul_entry_eq_zero_of_diff_outside_union hB hiUnion hdiff,
      hB.mul_entry_eq_zero_of_diff_outside_union hA (by simpa [Finset.union_comm] using hiUnion) hdiff]

private theorem ActsOn.entry_eq_of_site_permutations {N d : ℕ}
    {X : Finset (Fin N)} {A : Operator N d} (hA : ActsOn X A)
    (p : Fin N → Equiv.Perm (Fin d)) (hp : ∀ i ∈ X, p i = Equiv.refl _)
    (a b : Configuration N d) :
    A a b = A ((Equiv.piCongrRight p) a) ((Equiv.piCongrRight p) b) := by
  let e := Equiv.piCongrRight p
  change A a b = A (e a) (e b)
  by_cases hab : ∀ i, i ∉ X → a i = b i
  · exact hA.entry_eq_of_restrictions hab
      (fun i hi => congrArg (p i) (hab i hi))
      (fun i hi => by change a i = p i (a i); simp [hp i hi])
      (fun i hi => by change b i = p i (b i); simp [hp i hi])
  · obtain ⟨i, hi⟩ := not_forall.mp hab
    obtain ⟨hiX, hdiff⟩ := not_imp.mp hi
    have hdiff' : e a i ≠ e b i := fun h => hdiff ((p i).injective h)
    rw [hA.entry_eq_zero_of_diff_outside hiX hdiff,
      hA.entry_eq_zero_of_diff_outside hiX hdiff']

/-- A product acts on the union of the supports of its factors. -/
theorem ActsOn.mul_union {N d : ℕ}
    {X Y : Finset (Fin N)} {A B : Operator N d} (hA : ActsOn X A) (hB : ActsOn Y B) :
    ActsOn (X ∪ Y) (A * B) := by
  classical
  by_cases hConfig : Nonempty (Configuration N d)
  · let base := Classical.choice hConfig
    let restore (a : {i : Fin N // i ∈ X ∪ Y} → Fin d) : Configuration N d :=
      fun i => if hi : i ∈ X ∪ Y then a ⟨i, hi⟩ else base i
    refine ⟨Matrix.of (fun a b => (A * B) (restore a) (restore b)), ?_⟩
    intro a b
    by_cases hab : ∀ i, i ∉ X ∪ Y → a i = b i
    · rw [ite_eq_left hab]
      let p (i : Fin N) : Equiv.Perm (Fin d) :=
        if i ∈ X ∪ Y then Equiv.refl _ else Equiv.swap (a i) (base i)
      let e := Equiv.piCongrRight p
      have heA : e a = restore (fun i => a i.val) := by
        funext i
        change p i (a i) = restore (fun j => a j.val) i
        by_cases hi : i ∈ X ∪ Y
        · simp only [p, restore, ite_eq_left hi, dite_eq_left hi, Equiv.refl_apply]
        · simp only [p, restore, ite_eq_right hi, dite_eq_right hi, Equiv.swap_apply_left]
      have heB : e b = restore (fun i => b i.val) := by
        funext i
        change p i (b i) = restore (fun j => b j.val) i
        by_cases hi : i ∈ X ∪ Y
        · simp only [p, restore, ite_eq_left hi, dite_eq_left hi, Equiv.refl_apply]
        · simp only [p, restore, ite_eq_right hi, dite_eq_right hi, ← hab i hi,
            Equiv.swap_apply_left]
      have hpX : ∀ i ∈ X, p i = Equiv.refl _ := fun i hi =>
        ite_eq_left (Finset.mem_union.mpr (Or.inl hi))
      have hpY : ∀ i ∈ Y, p i = Equiv.refl _ := fun i hi =>
        ite_eq_left (Finset.mem_union.mpr (Or.inr hi))
      change (A * B) a b = (A * B) (restore (fun i => a i.val)) (restore (fun i => b i.val))
      rw [← heA, ← heB, Matrix.mul_apply, Matrix.mul_apply]
      exact Fintype.sum_equiv e (fun c => A a c * B c b) (fun c => A (e a) c * B c (e b))
        (fun c => congrArg₂ (· * ·) (hA.entry_eq_of_site_permutations p hpX a c)
          (hB.entry_eq_of_site_permutations p hpY c b))
    · rw [ite_eq_right hab]
      obtain ⟨i, hi⟩ := not_forall.mp hab
      obtain ⟨hiUnion, hdiff⟩ := not_imp.mp hi
      exact hA.mul_entry_eq_zero_of_diff_outside_union hB hiUnion hdiff
  · exact ⟨0, fun a _ => (hConfig ⟨a⟩).elim⟩

theorem ActsOn.sub {N d : ℕ} {X : Finset (Fin N)} {A B : Operator N d}
    (hA : ActsOn X A) (hB : ActsOn X B) : ActsOn X (A - B) := by
  obtain ⟨LA, hLA⟩ := hA
  obtain ⟨LB, hLB⟩ := hB
  refine ⟨LA - LB, fun a b => ?_⟩
  rw [Matrix.sub_apply, hLA a b, hLB a b]
  split_ifs <;> simp only [Matrix.sub_apply, sub_zero]

theorem ActsOn.commutator_union {N d : ℕ}
    {X Y : Finset (Fin N)} {A B : Operator N d} (hA : ActsOn X A) (hB : ActsOn Y B) :
    ActsOn (X ∪ Y) (A * B - B * A) :=
  (hA.mul_union hB).sub (by simpa only [Finset.union_comm] using hB.mul_union hA)

#print axioms ActsOn.mul_entry_eq_zero_of_diff_outside_union
#print axioms ActsOn.commute_of_disjoint
#print axioms ActsOn.mul_union
#print axioms ActsOn.sub
#print axioms ActsOn.commutator_union

end PC005156

end

section

open MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace PC005156

/-- A solution of the differential equation with a continuous right-hand side satisfies
the integral equation required by `IsPropagator`. -/
theorem isPropagator_of_continuous_rhs {N d : ℕ} {H U : ℝ → Operator N d} {T : ℝ}
    (hT : 0 ≤ T) (hInit : U 0 = 1) (hU : ContinuousOn U (Icc 0 T))
    (hRhs : ContinuousOn (fun s => (-Complex.I) • (H s * U s)) (Icc 0 T))
    (hDeriv : ∀ t ∈ Ioo 0 T, HasDerivAt U ((-Complex.I) • (H t * U t)) t) :
    IsPropagator H U T := by
  let F := fun s => (-Complex.I) • (H s * U s)
  have hIntegrable : IntervalIntegrable F volume 0 T :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hT])
  refine ⟨hU, hIntegrable, ?_⟩
  intro t ht
  have hSubset : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hSubintegrable : IntervalIntegrable F volume 0 t :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht.1]; exact hRhs.mono hSubset)
  have hIntegral : (∫ s in 0..t, F s) = U t - U 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hU.mono hSubset)
      (fun s hs => hDeriv s ⟨hs.1, hs.2.trans_le ht.2⟩) hSubintegrable
  change U t = 1 + ∫ s in 0..t, F s
  rw [hIntegral, ← hInit, add_comm (U 0), sub_add_cancel]

theorem isPropagator_of_continuous_hamiltonian {N d : ℕ}
    {H U : ℝ → Operator N d} {T : ℝ} (hT : 0 ≤ T) (hInit : U 0 = 1)
    (hH : ContinuousOn H (Icc 0 T))
    (hDeriv : ∀ t ∈ Icc 0 T, HasDerivAt U ((-Complex.I) • (H t * U t)) t) :
    IsPropagator H U T := by
  have hU : ContinuousOn U (Icc 0 T) := fun t ht => (hDeriv t ht).continuousAt.continuousWithinAt
  exact isPropagator_of_continuous_rhs hT hInit hU
    ((hH.mul hU).const_smul (-Complex.I)) (fun t ht => hDeriv t (Ioo_subset_Icc_self ht))

#print axioms isPropagator_of_continuous_rhs
#print axioms isPropagator_of_continuous_hamiltonian

end PC005156

end

section

open Filter
open scoped Topology

namespace PC005156.TangentWord

variable {A : Type*} [Ring A]

/-- The additive commutator in an associative ring. -/
def bracket (a b : A) : A := a * b - b * a

/-- The multiplicative commutator with the same orientation as `bracket`. -/
def commutator (u v : Aˣ) : Aˣ := u * v * u⁻¹ * v⁻¹

theorem commutator_sub_one (u v : Aˣ) :
    (↑(commutator u v) : A) - 1 =
      bracket ((u : A) - 1) ((v : A) - 1) * (↑(u⁻¹) : A) * (↑(v⁻¹) : A) := by
  have hbracket : bracket ((u : A) - 1) ((v : A) - 1) = bracket (u : A) (v : A) := by
    unfold bracket
    noncomm_ring
  rw [hbracket]
  simp only [bracket, commutator, Units.val_mul, sub_mul]
  simp [mul_assoc]

section Algebra

variable {R : Type*} [CommRing R] [Algebra R A]

theorem commutator_sub_one_eq_smul (u v : Aˣ) (r s : R) (a b : A)
    (hu : (u : A) - 1 = r • a) (hv : (v : A) - 1 = s • b) :
    (↑(commutator u v) : A) - 1 = (r * s) • (bracket a b * (↑(u⁻¹) : A) * (↑(v⁻¹) : A)) := by
  rw [commutator_sub_one, hu, hv]
  have hbracket : bracket (r • a) (s • b) = (r * s) • bracket a b := by
    simp only [bracket, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub, mul_comm s r]
  rw [hbracket, smul_mul_assoc, smul_mul_assoc]

/-- Successive factors each anticommute with the product of all preceding factors. -/
def AnticommutesWithRunningProduct (a : A) : List A → Prop
  | [] => True
  | b :: bs => b * a = -(a * b) ∧ AnticommutesWithRunningProduct (a * b) bs

theorem foldl_bracket_eq_smul_foldl_mul (a : A) (bs : List A)
    (h : AnticommutesWithRunningProduct a bs) :
    bs.foldl bracket a = ((2 : R) ^ bs.length) • bs.foldl (· * ·) a := by
  have hscale (r : R) (x : A) (ys : List A) :
      ys.foldl bracket (r • x) = r • ys.foldl bracket x := by
    induction ys generalizing x with
    | nil => rfl
    | cons y ys ih =>
        have hs : bracket (r • x) y = r • bracket x y := by
          simp only [bracket, smul_mul_assoc, mul_smul_comm, smul_sub]
        simpa only [List.foldl_cons, hs] using ih (bracket x y)
  induction bs generalizing a with
  | nil => simp
  | cons b bs ih =>
      obtain ⟨hab, htail⟩ := h
      have hb : bracket a b = (2 : R) • (a * b) := by
        simp only [bracket, hab, sub_neg_eq_add, two_smul]
      rw [List.foldl_cons, hb, hscale, ih (a * b) htail, List.foldl_cons,
        List.length_cons, pow_succ, smul_smul, mul_comm (2 : R)]

end Algebra

section Expansion

variable [Algebra ℝ A] [TopologicalSpace A] [ContinuousMul A] [ContinuousSub A]

/-- An exact scaling identity with a limiting coefficient and inverse. Keeping the
coefficient as data of the existence statement avoids dividing by the parameter. -/
structure HasExpansion (L : Filter ℝ) (order : ℕ) (leading : A) (u : ℝ → Aˣ) : Prop where
  coefficient : ∃ c : ℝ → A,
    (∀ t : ℝ, (↑(u t) : A) - 1 = (t ^ order) • c t) ∧ Tendsto c L (𝓝 leading)
  forward : Tendsto (fun t => (↑(u t) : A)) L (𝓝 1)
  inverse : Tendsto (fun t => (↑((u t)⁻¹) : A)) L (𝓝 1)

theorem HasExpansion.commutator {L : Filter ℝ} {m n : ℕ} {a b : A} {u v : ℝ → Aˣ}
    (hu : HasExpansion L m a u) (hv : HasExpansion L n b v) :
    HasExpansion L (m + n) (bracket a b) (fun t => commutator (u t) (v t)) := by
  rcases hu.coefficient with ⟨x, hx, hxl⟩
  rcases hv.coefficient with ⟨y, hy, hyl⟩
  refine ⟨⟨fun t => bracket (x t) (y t) * (↑((u t)⁻¹) : A) * (↑((v t)⁻¹) : A), ?_, ?_⟩, ?_, ?_⟩
  · intro t
    rw [pow_add]
    exact commutator_sub_one_eq_smul (u t) (v t) (t ^ m) (t ^ n) (x t) (y t) (hx t) (hy t)
  · have hab : Tendsto (fun t => bracket (x t) (y t)) L (𝓝 (bracket a b)) :=
      (hxl.mul hyl).sub (hyl.mul hxl)
    simpa only [mul_one] using (hab.mul hu.inverse).mul hv.inverse
  · simpa only [TangentWord.commutator, Units.val_mul, one_mul] using
      ((hu.forward.mul hv.forward).mul hu.inverse).mul hv.inverse
  · simpa only [TangentWord.commutator, mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, one_mul] using
      ((hv.forward.mul hu.forward).mul hv.inverse).mul hu.inverse

/-- Appending first-order pulses to a seed adds one to the order at each commutator. -/
theorem HasExpansion.foldl_commutator {L : Filter ℝ} {m : ℕ} {a : A} {u : ℝ → Aˣ}
    (hu : HasExpansion L m a u) (pulses : List ((ℝ → Aˣ) × A))
    (hp : ∀ p ∈ pulses, HasExpansion L 1 p.2 p.1) :
    HasExpansion L (m + pulses.length) (pulses.foldl (fun c p => bracket c p.2) a)
      (pulses.foldl (fun acc p t => TangentWord.commutator (acc t) (p.1 t)) u) := by
  induction pulses generalizing m a u with
  | nil => simpa using hu
  | cons p ps ih =>
      have hhead := hu.commutator (hp p List.mem_cons_self)
      have htail : ∀ q ∈ ps, HasExpansion L 1 q.2 q.1 :=
        fun q hq => hp q (List.mem_cons_of_mem p hq)
      simpa only [List.length_cons, List.foldl_cons, Nat.add_assoc, Nat.add_comm 1 ps.length] using
        ih hhead htail

omit [ContinuousMul A] [ContinuousSub A] in
theorem HasExpansion.tendsto_scaled_sub_one {m : ℕ} {a : A} {u : ℝ → Aˣ}
    (hu : HasExpansion (𝓝[≠] (0 : ℝ)) m a u) :
    Tendsto (fun t => ((t ^ m)⁻¹ : ℝ) • ((↑(u t) : A) - 1)) (𝓝[≠] 0) (𝓝 a) := by
  rcases hu.coefficient with ⟨c, hc, hcl⟩
  refine hcl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
  rw [hc, smul_smul, inv_mul_cancel₀ (pow_ne_zero m ht'), one_smul]

end Expansion

section Exponential

open NormedSpace

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- The exponential pulse as a unit, with its exact reversed pulse as inverse. -/
noncomputable def exponentialUnit (a : B) (t : ℝ) : Bˣ := by
  have h (x : B) : x ∈ Metric.eball (0 : B) (expSeries ℝ B).radius := by
    rw [expSeries_radius_eq_top ℝ B]
    exact edist_lt_top _ _
  refine ⟨exp (t • a), exp (-(t • a)), ?_, ?_⟩
  · rw [← exp_add_of_commute_of_mem_ball (Commute.refl (t • a)).neg_right (h _) (h _),
      add_neg_cancel, exp_zero]
  · rw [← exp_add_of_commute_of_mem_ball (Commute.refl (t • a)).neg_left (h _) (h _),
      neg_add_cancel, exp_zero]

theorem hasExpansion_exponentialUnit (a : B) :
    HasExpansion (𝓝[≠] (0 : ℝ)) 1 a (exponentialUnit a) := by
  have hderiv : HasDerivAt (fun t : ℝ => exp (t • a)) a 0 := by
    simpa using hasDerivAt_exp_smul_const a (0 : ℝ)
  refine ⟨⟨slope (fun t : ℝ => exp (t • a)) 0, ?_, hderiv.tendsto_slope⟩, ?_, ?_⟩
  · intro t
    simpa [exponentialUnit] using (sub_smul_slope (fun t : ℝ => exp (t • a)) 0 t).symm
  · simpa [exponentialUnit] using hderiv.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  · have hneg : HasDerivAt (fun t : ℝ => exp (t • -a)) (-a) 0 := by
      simpa using hasDerivAt_exp_smul_const (-a) (0 : ℝ)
    simpa [exponentialUnit, smul_neg] using hneg.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)

/-- A nonempty left-nested word of exponential pulses has the corresponding
left-nested additive commutator as its leading coefficient. -/
theorem hasExpansion_exponentialWord (a : B) (pulses : List B) :
    HasExpansion (𝓝[≠] (0 : ℝ)) (1 + pulses.length)
      (pulses.foldl bracket a)
      (pulses.foldl (fun acc p t => commutator (acc t) (exponentialUnit p t)) (exponentialUnit a)) := by
  have hp : ∀ p ∈ pulses.map (fun b => (exponentialUnit b, b)),
      HasExpansion (𝓝[≠] (0 : ℝ)) 1 p.2 p.1 := by
    intro p h
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
    exact hasExpansion_exponentialUnit b
  simpa only [List.length_map, List.foldl_map, Function.comp_def] using
    (hasExpansion_exponentialUnit a).foldl_commutator
      (pulses.map fun b => (exponentialUnit b, b)) hp

/-- The generators in the product order of a multiplicative commutator. -/
def commutatorPulses (xs ys : List B) : List B :=
  ((xs ++ ys) ++ (xs.reverse.map Neg.neg)) ++ (ys.reverse.map Neg.neg)

/-- Expand a nested commutator into signed exponential generators. -/
def nestedPulses (a : B) (pulses : List B) : List B :=
  pulses.foldl (fun xs p => commutatorPulses xs [p]) [a]

omit [NormedAlgebra ℝ B] [CompleteSpace B] in
/-- Expanding the word preserves any pulse admissibility condition closed under negation. -/
theorem mem_nestedPulses (allowed : B → Prop) (hneg : ∀ b, allowed b → allowed (-b))
    (a : B) (pulses : List B) (ha : allowed a) (hp : ∀ b ∈ pulses, allowed b) :
    ∀ b ∈ nestedPulses a pulses, allowed b := by
  have hreverse (xs : List B) (hx : ∀ b ∈ xs, allowed b) :
      ∀ b ∈ xs.reverse.map Neg.neg, allowed b := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    exact hneg c (hx c (List.mem_reverse.mp hc))
  have hstep (xs ys : List B) (hx : ∀ b ∈ xs, allowed b) (hy : ∀ b ∈ ys, allowed b) :
      ∀ b ∈ commutatorPulses xs ys, allowed b := by
    intro b hb
    simp only [commutatorPulses, List.mem_append] at hb
    rcases hb with ((hb | hb) | hb) | hb
    · exact hx b hb
    · exact hy b hb
    · exact hreverse xs hx b hb
    · exact hreverse ys hy b hb
  have hfold (xs ys : List B) (hx : ∀ b ∈ xs, allowed b) (hy : ∀ b ∈ ys, allowed b) :
      ∀ b ∈ ys.foldl (fun zs p => commutatorPulses zs [p]) xs, allowed b := by
    induction ys generalizing xs with
    | nil => exact hx
    | cons p ps ih =>
        rw [List.foldl_cons]
        apply ih
        · exact hstep xs [p] hx (by simpa using hy p List.mem_cons_self)
        · exact fun b hb => hy b (List.mem_cons_of_mem p hb)
  exact hfold [a] pulses (by simpa using ha) hp

/-- Each entry has the common exponential parameter `t`. -/
noncomputable def evaluatePulses (t : ℝ) (pulses : List B) : Bˣ :=
  (pulses.map (fun a => exponentialUnit a t)).prod

theorem exponentialUnit_neg (a : B) (t : ℝ) :
    exponentialUnit (-a) t = (exponentialUnit a t)⁻¹ := by
  apply Units.ext
  simp [exponentialUnit, smul_neg]

theorem evaluatePulses_append (t : ℝ) (xs ys : List B) :
    evaluatePulses t (xs ++ ys) = evaluatePulses t xs * evaluatePulses t ys := by
  simp [evaluatePulses]

theorem evaluatePulses_reverse_neg (t : ℝ) (xs : List B) :
    evaluatePulses t (xs.reverse.map Neg.neg) = (evaluatePulses t xs)⁻¹ := by
  induction xs with
  | nil => simp [evaluatePulses]
  | cons a xs ih =>
      rw [List.reverse_cons, List.map_append, evaluatePulses_append, ih]
      simp [evaluatePulses, exponentialUnit_neg, mul_inv_rev]

theorem evaluatePulses_commutatorPulses (t : ℝ) (xs ys : List B) :
    evaluatePulses t (commutatorPulses xs ys) = commutator (evaluatePulses t xs) (evaluatePulses t ys) := by
  simp only [commutatorPulses, evaluatePulses_append, evaluatePulses_reverse_neg, commutator]

theorem evaluatePulses_nestedPulses (a : B) (pulses : List B) :
    (fun t => evaluatePulses t (nestedPulses a pulses)) =
      pulses.foldl (fun acc p t => commutator (acc t) (exponentialUnit p t)) (exponentialUnit a) := by
  have hfold (xs ys : List B) :
      (fun t => evaluatePulses t (ys.foldl (fun zs p => commutatorPulses zs [p]) xs)) =
        ys.foldl (fun acc p t => commutator (acc t) (exponentialUnit p t)) (fun t => evaluatePulses t xs) := by
    induction ys generalizing xs with
    | nil => rfl
    | cons p ps ih =>
        rw [List.foldl_cons, ih, List.foldl_cons]
        congr 1
        funext t
        rw [evaluatePulses_commutatorPulses]
        simp [evaluatePulses]
  rw [nestedPulses, hfold]
  congr 1
  funext t
  simp [evaluatePulses]

theorem hasExpansion_nestedPulses (a : B) (pulses : List B) :
    HasExpansion (𝓝[≠] (0 : ℝ)) (1 + pulses.length) (pulses.foldl bracket a)
      (fun t => evaluatePulses t (nestedPulses a pulses)) := by
  rw [evaluatePulses_nestedPulses]
  exact hasExpansion_exponentialWord a pulses

end Exponential

end PC005156.TangentWord

end

section

namespace PC005156.SingleSitePauli

abbrev Bits (N : ℕ) := Configuration N 2
abbrev QubitOperator (N : ℕ) := Operator N 2

variable {N : ℕ}

def bitFlip (b : Fin 2) : Fin 2 := if b = 0 then 1 else 0

def bitSign (b : Fin 2) : ℂ := if b = 0 then 1 else -1

@[simp]
theorem bitFlip_bitFlip (b : Fin 2) : bitFlip (bitFlip b) = b := by
  fin_cases b <;> decide

@[simp]
theorem bitSign_bitFlip (b : Fin 2) : bitSign (bitFlip b) = -bitSign b := by
  fin_cases b <;> norm_num [bitFlip, bitSign]

@[simp]
theorem bitSign_mul_self (b : Fin 2) : bitSign b * bitSign b = 1 := by
  by_cases h : b = 0 <;> simp [bitSign, h]

/-- Flip one coordinate of a computational-basis string. -/
def flip (i : Fin N) (a : Bits N) : Bits N := Function.update a i (bitFlip (a i))

@[simp]
theorem flip_apply_same (i : Fin N) (a : Bits N) : flip i a i = bitFlip (a i) := by
  simp [flip]

theorem flip_apply_ne {i j : Fin N} (h : j ≠ i) (a : Bits N) : flip i a j = a j := by
  simp [flip, Function.update_of_ne h]

@[simp]
theorem flip_flip (i : Fin N) (a : Bits N) : flip i (flip i a) = a := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [flip_apply_ne h]

theorem flip_commute {i j : Fin N} (h : i ≠ j) (a : Bits N) :
    flip i (flip j a) = flip j (flip i a) := by
  unfold flip
  rw [Function.update_of_ne h, Function.update_of_ne h.symm]
  exact Function.update_comm h.symm _ _ _

def flipEquiv (i : Fin N) : Bits N ≃ Bits N where
  toFun := flip i
  invFun := flip i
  left_inv := flip_flip i
  right_inv := flip_flip i

/-- Pauli X on site `i`. -/
def X (i : Fin N) : QubitOperator N := (flipEquiv i).toPEquiv.toMatrix

/-- Pauli Z on site `i`. -/
def Z (i : Fin N) : QubitOperator N := Matrix.diagonal (fun a => bitSign (a i))

theorem X_apply (i : Fin N) (a b : Bits N) : X i a b = if flip i a = b then 1 else 0 := by
  simp [X, flipEquiv, eq_comm]

theorem X_mul_apply (i : Fin N) (M : QubitOperator N) (a b : Bits N) :
    (X i * M) a b = M (flip i a) b := by
  rw [X, PEquiv.toMatrix_toPEquiv_mul]
  rfl

theorem mul_X_apply (i : Fin N) (M : QubitOperator N) (a b : Bits N) :
    (M * X i) a b = M a (flip i b) := by
  rw [X, PEquiv.mul_toMatrix_toPEquiv]
  rfl

theorem X_mul_Z_apply (i j : Fin N) (a b : Bits N) :
    (X i * Z j) a b = if flip i a = b then bitSign (flip i a j) else 0 := by
  rw [X_mul_apply, Z, Matrix.diagonal_apply]

theorem Z_mul_X_apply (i j : Fin N) (a b : Bits N) :
    (Z j * X i) a b = if flip i a = b then bitSign (a j) else 0 := by
  rw [Z, Matrix.diagonal_mul, X_apply]
  split <;> simp

theorem X_mul_X_same (i : Fin N) : X i * X i = 1 := by
  ext a b
  rw [X_mul_apply, X_apply, flip_flip, Matrix.one_apply]

theorem Z_mul_Z_same (i : Fin N) : Z i * Z i = 1 := by
  rw [Z, Matrix.diagonal_mul_diagonal]
  simp

theorem X_mul_Z_same (i : Fin N) : X i * Z i = -(Z i * X i) := by
  ext a b
  rw [X_mul_Z_apply, Matrix.neg_apply, Z_mul_X_apply]
  by_cases h : flip i a = b <;> simp [h]

theorem X_commute_X {i j : Fin N} (h : i ≠ j) : Commute (X i) (X j) := by
  show X i * X j = X j * X i
  ext a b
  rw [X_mul_apply, X_mul_apply, X_apply, X_apply, flip_commute h a]

theorem X_commute_Z {i j : Fin N} (h : i ≠ j) : Commute (X i) (Z j) := by
  show X i * Z j = Z j * X i
  ext a b
  rw [X_mul_Z_apply, Z_mul_X_apply, flip_apply_ne h.symm]

theorem Z_commute_Z (i j : Fin N) : Commute (Z i) (Z j) := by
  show Z i * Z j = Z j * Z i
  simp [Z, Matrix.diagonal_mul_diagonal, mul_comm]

theorem X_isHermitian (i : Fin N) : (X i).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro a b
  rw [X_apply, X_apply]
  have h : flip i b = a ↔ flip i a = b := by
    constructor <;> intro h
    · rw [← h, flip_flip]
    · rw [← h, flip_flip]
  by_cases hab : flip i a = b <;> simp [h, hab]

theorem Z_isHermitian (i : Fin N) : (Z i).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro a b
  by_cases hab : a = b
  · subst b
    simp [Z, bitSign, apply_ite star]
  · simp [Z, Matrix.diagonal_apply_ne _ hab, Matrix.diagonal_apply_ne _ (Ne.symm hab)]

/-- Restrict a computational-basis string to a support. -/
def restrictBits (S : Finset (Fin N)) (a : Bits N) : {j : Fin N // j ∈ S} → Fin 2 :=
  fun j => a j.val

theorem actsOn_flipWeight (S : Finset (Fin N)) (i : Fin N) (hi : i ∈ S)
    (weight : ({j : Fin N // j ∈ S} → Fin 2) → ℂ) :
    ActsOn S (Matrix.of fun a b : Bits N => if flip i a = b then weight (restrictBits S a) else 0) := by
  classical
  unfold ActsOn
  refine ⟨Matrix.of fun x y =>
    if ∀ j : {j : Fin N // j ∈ S}, (if j.val = i then bitFlip (x j) else x j) = y j
    then weight x else 0, ?_⟩
  intro a b
  let localMatch := ∀ j : {j : Fin N // j ∈ S},
    (if j.val = i then bitFlip (a j.val) else a j.val) = b j.val
  let outsideMatch := ∀ j : Fin N, j ∉ S → a j = b j
  change (if flip i a = b then weight (restrictBits S a) else 0) =
    if outsideMatch then (if localMatch then weight (restrictBits S a) else 0) else 0
  have hflip (j : Fin N) : flip i a j = if j = i then bitFlip (a j) else a j := by
    by_cases hji : j = i
    · subst j
      simp
    · simp [hji, flip_apply_ne hji]
  by_cases hout : outsideMatch
  · have heq : flip i a = b ↔ localMatch := by
      constructor
      · intro h j
        rw [← hflip, h]
      · intro h
        funext j
        by_cases hj : j ∈ S
        · exact (hflip j).trans (h ⟨j, hj⟩)
        · have hji : j ≠ i := fun hji => hj (hji.symm ▸ hi)
          exact (flip_apply_ne hji a).trans (hout j hj)
    simp [hout, heq]
  · have hne : flip i a ≠ b := by
      intro h
      apply hout
      intro j hj
      have hji : j ≠ i := fun hji => hj (hji.symm ▸ hi)
      rw [← h, flip_apply_ne hji]
    simp [hout, hne]

theorem actsOn_diagonalWeight (S : Finset (Fin N))
    (weight : ({j : Fin N // j ∈ S} → Fin 2) → ℂ) :
    ActsOn S (Matrix.diagonal fun a : Bits N => weight (restrictBits S a)) := by
  classical
  unfold ActsOn
  refine ⟨Matrix.diagonal weight, ?_⟩
  intro a b
  simp only [Matrix.diagonal_apply]
  by_cases hout : ∀ j : Fin N, j ∉ S → a j = b j
  · have heq : a = b ↔ restrictBits S a = restrictBits S b := by
      constructor
      · rintro rfl
        rfl
      · intro h
        funext j
        by_cases hj : j ∈ S
        · exact congrFun h ⟨j, hj⟩
        · exact hout j hj
    rw [ite_eq_left hout]
    change (if a = b then weight (restrictBits S a) else 0) =
      if restrictBits S a = restrictBits S b then weight (restrictBits S a) else 0
    by_cases hab : a = b
    · rw [ite_eq_left hab, ite_eq_left (heq.mp hab)]
    · rw [ite_eq_right hab, ite_eq_right (fun h => hab (heq.mpr h))]
  · have hne : a ≠ b := fun h => hout (fun _ _ => congrFun h _)
    rw [ite_eq_right hout, ite_eq_right hne]

theorem X_actsOn (i : Fin N) : ActsOn {i} (X i) := by
  convert actsOn_flipWeight {i} i (by simp) (fun _ => 1) using 1
  exact Matrix.ext (X_apply i)

theorem Z_actsOn (i : Fin N) : ActsOn {i} (Z i) :=
  actsOn_diagonalWeight {i} (fun a => bitSign (a ⟨i, by simp⟩))

theorem ZX_actsOn (i j : Fin N) : ActsOn {i, j} (Z j * X i) := by
  convert actsOn_flipWeight {i, j} i (by simp) (fun a => bitSign (a ⟨j, by simp⟩)) using 1
  exact Matrix.ext (Z_mul_X_apply i j)

theorem XZ_actsOn {i j : Fin N} (h : i ≠ j) : ActsOn {i, j} (X i * Z j) := by
  rw [(X_commute_Z h).eq]
  exact ZX_actsOn i j

theorem XZ_isHermitian {i j : Fin N} (h : i ≠ j) : (X i * Z j).IsHermitian := by
  change Matrix.conjTranspose (X i * Z j) = X i * Z j
  rw [Matrix.conjTranspose_mul, (X_isHermitian i).eq, (Z_isHermitian j).eq, (X_commute_Z h).eq]

theorem X_mem_unitary (i : Fin N) : X i ∈ unitary (QubitOperator N) := by
  rw [Unitary.mem_iff, (X_isHermitian i).star_eq]
  exact ⟨X_mul_X_same i, X_mul_X_same i⟩

theorem Z_mem_unitary (i : Fin N) : Z i ∈ unitary (QubitOperator N) := by
  rw [Unitary.mem_iff, (Z_isHermitian i).star_eq]
  exact ⟨Z_mul_Z_same i, Z_mul_Z_same i⟩

open scoped Matrix.Norms.L2Operator

theorem norm_X (i : Fin N) : ‖X i‖ = 1 := CStarRing.norm_of_mem_unitary (X_mem_unitary i)

theorem norm_Z (i : Fin N) : ‖Z i‖ = 1 := CStarRing.norm_of_mem_unitary (Z_mem_unitary i)

theorem norm_ZX (i j : Fin N) : ‖Z i * X j‖ = 1 :=
  CStarRing.norm_of_mem_unitary ((unitary (QubitOperator N)).mul_mem (Z_mem_unitary i) (X_mem_unitary j))

/-- The Hermitian bond used to extend a chain from `i` to a distinct site `j`. -/
def bond (i j : Fin N) : QubitOperator N := Z i * X j

theorem bond_actsOn (i j : Fin N) : ActsOn {i, j} (bond i j) := by
  simpa [bond, Finset.pair_comm] using ZX_actsOn j i

theorem bond_isHermitian {i j : Fin N} (h : i ≠ j) : (bond i j).IsHermitian := by
  rw [bond, ← (X_commute_Z h.symm).eq]
  exact XZ_isHermitian h.symm

theorem bond_mul_X_same {i j : Fin N} (h : i ≠ j) :
    bond i j * X i = -(X i * bond i j) := by
  have hz : Z i * X i = -(X i * Z i) := by rw [X_mul_Z_same, neg_neg]
  calc
    bond i j * X i = Z i * (X j * X i) := by simp [bond, mul_assoc]
    _ = (Z i * X i) * X j := by rw [(X_commute_X h.symm).eq, mul_assoc]
    _ = -(X i * bond i j) := by rw [hz, neg_mul, bond, mul_assoc]

theorem bond_mul_bond_adjacent {i j k : Fin N} (hjk : j ≠ k) (hik : i ≠ k) :
    bond j k * bond i j = -(bond i j * bond j k) := by
  have hz : Z j * X j = -(X j * Z j) := by rw [X_mul_Z_same, neg_neg]
  calc
    bond j k * bond i j = Z j * (X k * Z i) * X j := by simp [bond, mul_assoc]
    _ = (Z j * Z i) * (X k * X j) := by rw [(X_commute_Z hik.symm).eq]; simp [mul_assoc]
    _ = (Z i * Z j) * (X j * X k) := by rw [(Z_commute_Z j i).eq, (X_commute_X hjk.symm).eq]
    _ = Z i * (Z j * X j) * X k := by simp [mul_assoc]
    _ = -(bond i j * bond j k) := by rw [hz, mul_neg, neg_mul]; simp [bond, mul_assoc]

theorem bond_mul_runningProduct {i j : Fin N} (h : i ≠ j) (P : QubitOperator N)
    (hx : Commute P (X j)) (hz : Commute P (Z i)) :
    bond i j * (P * X i) = -((P * X i) * bond i j) := by
  have hp : Commute (bond i j) P := (hz.mul_right hx).symm
  calc
    bond i j * (P * X i) = (bond i j * P) * X i := by rw [mul_assoc]
    _ = P * (bond i j * X i) := by rw [hp.eq, mul_assoc]
    _ = -((P * X i) * bond i j) := by rw [bond_mul_X_same h, mul_neg, mul_assoc]

theorem runningProduct_mul_bond (i j : Fin N) (P : QubitOperator N) :
    (P * X i) * bond i j = (P * (X i * Z i)) * X j := by
  simp [bond, mul_assoc]

end PC005156.SingleSitePauli

end

section

namespace PC005156.PauliChain

open SingleSitePauli TangentWord
open scoped Topology Matrix.Norms.L2Operator

variable {N : ℕ}

/-- The ordered list of bond generators starting at `i` and visiting `sites`. -/
def bondPath (i : Fin N) : List (Fin N) → List (QubitOperator N)
  | [] => []
  | j :: sites => bond i j :: bondPath j sites

private theorem bondPath_anticommutes_aux (sites : List (Fin N)) (i : Fin N)
    (P : QubitOperator N) (hn : (i :: sites).Nodup)
    (hP : ∀ j ∈ i :: sites, Commute P (X j) ∧ Commute P (Z j)) :
    AnticommutesWithRunningProduct (P * X i) (bondPath i sites) := by
  induction sites generalizing i P with
  | nil => exact True.intro
  | cons j sites ih =>
      obtain ⟨hi, hsites⟩ := List.nodup_cons.mp hn
      have hij : i ≠ j := fun h => hi (h.symm ▸ List.mem_cons_self)
      have hPi := hP i List.mem_cons_self
      have hPj := hP j (List.mem_cons_of_mem i List.mem_cons_self)
      change bond i j * (P * X i) = -((P * X i) * bond i j) ∧
        AnticommutesWithRunningProduct ((P * X i) * bond i j) (bondPath j sites)
      refine ⟨bond_mul_runningProduct hij P hPj.1 hPi.2, ?_⟩
      rw [runningProduct_mul_bond]
      apply ih j _ hsites
      intro k hk
      have hik : i ≠ k := fun h => hi (h.symm ▸ hk)
      have hPk := hP k (List.mem_cons_of_mem i hk)
      exact ⟨hPk.1.mul_left ((X_commute_X hik).mul_left (X_commute_Z hik.symm).symm),
        hPk.2.mul_left ((X_commute_Z hik).mul_left (Z_commute_Z i k))⟩

theorem bondPath_anticommutes (i : Fin N) (sites : List (Fin N))
    (hn : (i :: sites).Nodup) : AnticommutesWithRunningProduct (X i) (bondPath i sites) := by
  simpa using bondPath_anticommutes_aux sites i 1 hn
    (fun j _ => ⟨Commute.one_left (X j), Commute.one_left (Z j)⟩)

theorem bracket_chain_eq (i : Fin N) (sites : List (Fin N)) (hn : (i :: sites).Nodup) :
    (bondPath i sites).foldl bracket (X i) =
      ((2 : ℂ) ^ (bondPath i sites).length) • (bondPath i sites).foldl (· * ·) (X i) :=
  foldl_bracket_eq_smul_foldl_mul _ _ (bondPath_anticommutes i sites hn)

/-- The basis permutation effected by the ordered flips along a list of sites. -/
def flipSites (sites : List (Fin N)) (a : Bits N) : Bits N :=
  sites.foldl (fun b i => SingleSitePauli.flip i b) a

theorem flipSites_apply (sites : List (Fin N)) (hn : sites.Nodup) (a : Bits N) (j : Fin N) :
    flipSites sites a j = if j ∈ sites then bitFlip (a j) else a j := by
  induction sites generalizing a with
  | nil => simp [flipSites]
  | cons i sites ih =>
      obtain ⟨hi, hn'⟩ := List.nodup_cons.mp hn
      change flipSites sites (SingleSitePauli.flip i a) j = _
      rw [ih hn']
      by_cases h : j = i
      · subst j
        simp [hi]
      · simp [h, flip_apply_ne h]

/-- Each row has one specified nonzero amplitude and vanishes elsewhere. -/
def IsMonomial (M : QubitOperator N) (f : Bits N → Bits N) : Prop :=
  ∃ w : Bits N → ℂ, (∀ a, w a ≠ 0) ∧
    ∀ a b, M a b = if f a = b then w a else 0

theorem X_isMonomial (i : Fin N) : IsMonomial (X i) (SingleSitePauli.flip i) :=
  ⟨fun _ => 1, fun _ => one_ne_zero, X_apply i⟩

theorem IsMonomial.smul {M : QubitOperator N} {f : Bits N → Bits N}
    (h : IsMonomial M f) {c : ℂ} (hc : c ≠ 0) : IsMonomial (c • M) f := by
  obtain ⟨w, hw, hM⟩ := h
  refine ⟨fun a => c * w a, fun a => mul_ne_zero hc (hw a), ?_⟩
  intro a b
  rw [Matrix.smul_apply, hM, smul_eq_mul]
  split <;> simp

theorem IsMonomial.mul_bond {M : QubitOperator N} {f : Bits N → Bits N}
    (h : IsMonomial M f) (i j : Fin N) :
    IsMonomial (M * bond i j) (fun a => SingleSitePauli.flip j (f a)) := by
  obtain ⟨w, hw, hM⟩ := h
  refine ⟨fun a => w a * bitSign (f a i), ?_, ?_⟩
  · intro a
    have hs : bitSign (f a i) ≠ 0 := by
      unfold bitSign
      split <;> simp
    exact mul_ne_zero (hw a) hs
  · intro a b
    rw [bond, ← mul_assoc, mul_X_apply, Z, Matrix.mul_diagonal, hM]
    have heq : f a = SingleSitePauli.flip j b ↔ SingleSitePauli.flip j (f a) = b := by
      constructor
      · intro h
        rw [h, SingleSitePauli.flip_flip]
      · intro h
        rw [← h, SingleSitePauli.flip_flip]
    by_cases hb : f a = SingleSitePauli.flip j b
    · simp [hb]
    · have hb' : SingleSitePauli.flip j (f a) ≠ b := mt heq.mpr hb
      simp [hb, hb']

private theorem bondPath_isMonomial_aux (sites : List (Fin N)) (i : Fin N)
    (M : QubitOperator N) (f : Bits N → Bits N) (h : IsMonomial M f) :
    IsMonomial ((bondPath i sites).foldl (· * ·) M) (fun a => flipSites sites (f a)) := by
  induction sites generalizing i M f with
  | nil => exact h
  | cons j sites ih => exact ih j (M * bond i j) (fun a => SingleSitePauli.flip j (f a)) (h.mul_bond i j)

theorem bondPath_isMonomial (i : Fin N) (sites : List (Fin N)) :
    IsMonomial ((bondPath i sites).foldl (· * ·) (X i)) (flipSites (i :: sites)) :=
  bondPath_isMonomial_aux sites i (X i) (SingleSitePauli.flip i) (X_isMonomial i)

/-- Visiting every site exactly once gives the total bit-complement permutation. -/
theorem bondPath_isComplement (i : Fin N) (sites : List (Fin N))
    (hn : (i :: sites).Nodup) (hcover : ∀ j : Fin N, j ∈ i :: sites) :
    IsMonomial ((bondPath i sites).foldl (· * ·) (X i)) (fun a j => bitFlip (a j)) := by
  have hf : flipSites (i :: sites) = (fun a j => bitFlip (a j)) := by
    funext a j
    simp [flipSites_apply _ hn, hcover]
  rw [← hf]
  exact bondPath_isMonomial i sites

/-- The leading nested-commutator coefficient connects the two polarized states. -/
theorem bracket_chain_polarized_ne_zero (i : Fin N) (sites : List (Fin N))
    (hn : (i :: sites).Nodup) (hcover : ∀ j : Fin N, j ∈ i :: sites) :
    ((bondPath i sites).foldl bracket (X i)) (fun _ => 0) (fun _ => 1) ≠ 0 := by
  obtain ⟨w, hw, hM⟩ := bondPath_isComplement i sites hn hcover
  rw [bracket_chain_eq i sites hn, Matrix.smul_apply, smul_eq_mul, hM]
  have hflip : (fun _ : Fin N => bitFlip 0) = (fun _ => 1) := rfl
  simp [hflip, hw]

/-- A single-site seed and the successive bonds along the sites listed by `finRange`. -/
theorem exists_complete_path (hN : 0 < N) :
    ∃ (i : Fin N) (sites : List (Fin N)), (i :: sites).Nodup ∧ (∀ j : Fin N, j ∈ i :: sites) := by
  obtain ⟨i, sites, hsites⟩ : ∃ (i : Fin N) (sites : List (Fin N)), List.finRange N = i :: sites := by
    cases heq : List.finRange N with
    | nil =>
        have hmem := List.mem_finRange (⟨0, hN⟩ : Fin N)
        simp [heq] at hmem
    | cons i sites => exact ⟨i, sites, rfl⟩
  exact ⟨i, sites, hsites ▸ List.nodup_finRange N, fun j => hsites ▸ List.mem_finRange j⟩

/-- Convert a Hermitian Pauli generator to its Schrödinger generator. -/
def skewPulse (M : QubitOperator N) : QubitOperator N := (-Complex.I) • M

theorem skewPulse_mem_skewAdjoint {M : QubitOperator N} (hM : M.IsHermitian) :
    skewPulse M ∈ skewAdjoint (QubitOperator N) := by
  rw [skewAdjoint.mem_iff, skewPulse, star_smul, hM.star_eq]
  simp

private theorem bracket_smul (c d : ℂ) (a b : QubitOperator N) :
    bracket (c • a) (d • b) = (c * d) • bracket a b := by
  simp only [bracket, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub, mul_comm d c]

private theorem foldl_bracket_map_smul (c d : ℂ) (a : QubitOperator N) (bs : List (QubitOperator N)) :
    (bs.map (fun b => c • b)).foldl bracket (d • a) =
      (d * c ^ bs.length) • bs.foldl bracket a := by
  induction bs generalizing d a with
  | nil => simp
  | cons b bs ih =>
      simp only [List.map_cons, List.foldl_cons, bracket_smul, ih, List.length_cons, pow_succ', mul_assoc]

theorem skewBracket_chain_polarized_ne_zero (i : Fin N) (sites : List (Fin N))
    (hn : (i :: sites).Nodup) (hcover : ∀ j : Fin N, j ∈ i :: sites) :
    (((bondPath i sites).map skewPulse).foldl bracket (skewPulse (X i))) (fun _ => 0) (fun _ => 1) ≠ 0 := by
  unfold skewPulse
  rw [foldl_bracket_map_smul, Matrix.smul_apply, smul_eq_mul]
  have hI : -Complex.I ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  exact mul_ne_zero (mul_ne_zero hI (pow_ne_zero _ hI)) (bracket_chain_polarized_ne_zero i sites hn hcover)

private theorem actsOn_smul {S : Finset (Fin N)} {A : QubitOperator N}
    (hA : ActsOn S A) (c : ℂ) : ActsOn S (c • A) := by
  classical
  obtain ⟨localMatrix, hlocal⟩ := hA
  refine ⟨c • localMatrix, fun a b => ?_⟩
  rw [Matrix.smul_apply, hlocal]
  split <;> simp

/-- A unit-norm skew-Hermitian pulse supported on at most two sites. -/
def IsLocalSkewPulse (M : QubitOperator N) : Prop :=
  M ∈ skewAdjoint (QubitOperator N) ∧ ‖M‖ = 1 ∧ ∃ S : Finset (Fin N), S.card ≤ 2 ∧ ActsOn S M

private theorem IsLocalSkewPulse.neg {M : QubitOperator N} (h : IsLocalSkewPulse M) :
    IsLocalSkewPulse (-M) := by
  obtain ⟨hskew, hnorm, S, hc, hs⟩ := h
  exact ⟨(skewAdjoint _).neg_mem hskew, by simpa using hnorm, S, hc, by simpa using actsOn_smul hs (-1)⟩

private theorem skewPulse_isLocal {M : QubitOperator N} {S : Finset (Fin N)}
    (hM : M.IsHermitian) (hn : ‖M‖ = 1) (hc : S.card ≤ 2) (hs : ActsOn S M) :
    IsLocalSkewPulse (skewPulse M) := by
  refine ⟨skewPulse_mem_skewAdjoint hM, ?_, S, hc, actsOn_smul hs (-Complex.I)⟩
  rw [skewPulse, norm_smul, norm_neg, Complex.norm_I, one_mul, hn]

/-- The expanded signed pulse list for the skew-Hermitian chain generators. -/
noncomputable def chainPulses (i : Fin N) (sites : List (Fin N)) : List (QubitOperator N) :=
  nestedPulses (skewPulse (X i)) ((bondPath i sites).map skewPulse)

/-- The chain's leading skew-Hermitian bracket coefficient. -/
def chainLeading (i : Fin N) (sites : List (Fin N)) : QubitOperator N :=
  ((bondPath i sites).map skewPulse).foldl bracket (skewPulse (X i))

theorem chainLeading_isComplement (i : Fin N) (sites : List (Fin N))
    (hn : (i :: sites).Nodup) (hcover : ∀ j : Fin N, j ∈ i :: sites) :
    IsMonomial (chainLeading i sites) (fun a j => bitFlip (a j)) := by
  unfold chainLeading skewPulse
  rw [foldl_bracket_map_smul, bracket_chain_eq i sites hn]
  have hI : -Complex.I ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  exact ((bondPath_isComplement i sites hn hcover).smul (pow_ne_zero _ two_ne_zero)).smul
    (mul_ne_zero hI (pow_ne_zero _ hI))

theorem chainPulses_expansion (i : Fin N) (sites : List (Fin N)) :
    HasExpansion (𝓝[≠] (0 : ℝ)) (1 + (bondPath i sites).length) (chainLeading i sites)
      (fun t => evaluatePulses t (chainPulses i sites)) := by
  simpa [chainLeading, chainPulses] using
    hasExpansion_nestedPulses (skewPulse (X i)) ((bondPath i sites).map skewPulse)

theorem exists_complement_chainPulses (hN : 0 < N) :
    ∃ (order : ℕ) (pulses : List (QubitOperator N)) (A : QubitOperator N),
      0 < order ∧ (∀ p ∈ pulses, IsLocalSkewPulse p) ∧
      HasExpansion (𝓝[≠] (0 : ℝ)) order A (fun t => evaluatePulses t pulses) ∧
      IsMonomial A (fun a j => bitFlip (a j)) := by
  obtain ⟨i, sites, hn, hc⟩ := exists_complete_path hN
  refine ⟨1 + (bondPath i sites).length, chainPulses i sites, chainLeading i sites, by omega, ?_,
    chainPulses_expansion i sites, chainLeading_isComplement i sites hn hc⟩
  apply mem_nestedPulses IsLocalSkewPulse (fun _ h => h.neg)
  · exact skewPulse_isLocal (X_isHermitian i) (norm_X i) (by simp) (X_actsOn i)
  · intro p hp
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
    clear hc hp
    induction sites generalizing i with
    | nil => simp [bondPath] at hb
    | cons j sites ih =>
        obtain ⟨hni, hnt⟩ := List.nodup_cons.mp hn
        have hij : i ≠ j := fun h => hni (h.symm ▸ List.mem_cons_self)
        rcases List.mem_cons.mp hb with rfl | hb
        · have hs : ({i, j} : Finset (Fin N)).card ≤ 2 := by simp [hij]
          exact skewPulse_isLocal (bond_isHermitian hij) (norm_ZX i j) hs (bond_actsOn i j)
        · exact ih j hnt hb

theorem exists_polarized_chainPulses (hN : 0 < N) :
    ∃ (order : ℕ) (pulses : List (QubitOperator N)) (A : QubitOperator N),
      0 < order ∧ (∀ p ∈ pulses, IsLocalSkewPulse p) ∧
      HasExpansion (𝓝[≠] (0 : ℝ)) order A (fun t => evaluatePulses t pulses) ∧
      A (fun _ => 0) (fun _ => 1) ≠ 0 := by
  obtain ⟨order, pulses, A, horder, hpulses, hExpansion, w, hw, hA⟩ :=
    exists_complement_chainPulses hN
  refine ⟨order, pulses, A, horder, hpulses, hExpansion, ?_⟩
  rw [hA, ite_eq_left (show (fun _ : Fin N => bitFlip 0) = (fun _ => 1) from rfl)]
  exact hw _

#print axioms bondPath_anticommutes
#print axioms bondPath_isComplement
#print axioms skewBracket_chain_polarized_ne_zero
#print axioms exists_complement_chainPulses
#print axioms exists_polarized_chainPulses

end PC005156.PauliChain

end

section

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

end

section

open scoped BigOperators Matrix.Norms.L2Operator Topology

namespace PC005156

private theorem actsOn_scale {N d : ℕ} {X : Finset (Fin N)} {A : Operator N d}
    (hA : ActsOn X A) (c : ℂ) : ActsOn X (c • A) := by
  classical
  obtain ⟨L, hL⟩ := hA
  refine ⟨c • L, ?_⟩
  intro a b
  rw [Matrix.smul_apply, hL]
  split_ifs <;> simp [Matrix.smul_apply]

/-- A tangent endpoint with the indicated path increments rules out every exact
logarithm satisfying the official support budget. -/
theorem noQuasiLocalLogarithm_of_tangent {N d : ℕ} (hN : 0 < N)
    (T κ bound : ℝ) (hT : 0 < T) (hκ : 0 < κ) (hBound : 0 ≤ bound)
    (U B E : Operator N d) (phases : Configuration N d → ℂ) (β γ : ℂ)
    (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (V : ℕ → Operator N d) (p : ℕ → Configuration N d)
    (hU : U = Matrix.diagonal phases + β • (B + E)) (hPhase : phases (p 0) = phases (p N))
    (hBCol : ∀ a, B a (p N) = if a = p 0 then γ else 0)
    (hBRow : ∀ a, B (p 0) a = if a = p N then γ else 0)
    (hVCol : ∀ j < N, ∀ a, V j a (p (j + 1)) = if a = p j then 1 else 0)
    (hVRow : ∀ j < N, ∀ a, V j (p j) a = if a = p (j + 1) then 1 else 0)
    (hVSupport : ∀ j : Fin N, ActsOn {j} (V j.val))
    (hVNorm : ∀ j < N, ‖V j‖ ≤ 1)
    (hE : 2 * ((N : ℝ) * (T * bound)) * ‖E‖ ≤ ‖γ‖)
    (hEdge : ∀ j < N, 3 / (N : ℝ) ≤ ((star U * V j * U - V j) (p j) (p (j + 1))).im)
    (hSmall : (N : ℝ) * (4 * (T * bound) ^ 2 / κ) < 2) :
    ¬ HasQuasiLocalLogarithm U T κ bound := by
  classical
  rintro ⟨K, hK, hExp, terms, hSupport, hSum, hBudget⟩
  let A : Operator N d := (T : ℂ) • K
  let scaled (Y : Finset (Fin N)) : Operator N d := (T : ℂ) • terms Y
  have hA : A.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSelfAdjoint]
    change star ((T : ℂ) • K) = (T : ℂ) • K
    rw [star_smul, hK.star_eq]
    congr 1 <;> exact Complex.conj_ofReal T
  have hExpA : NormedSpace.exp ((-Complex.I) • A) = U := by
    change NormedSpace.exp ((-Complex.I) • ((T : ℂ) • K)) = U
    have hs : (-Complex.I) * (T : ℂ) = -(T : ℂ) * Complex.I := by ring
    rw [smul_smul, hs]
    exact hExp
  have hScaledSum : A = ∑ Y, scaled Y := by
    dsimp [A, scaled]
    rw [← Finset.smul_sum, ← hSum]
  have hScaledSupport (Y : Finset (Fin N)) : ActsOn Y (scaled Y) :=
    actsOn_scale (hSupport Y) (T : ℂ)
  have hScaledBudget (i : Fin N) : (∑ Y : Finset (Fin N),
      if i ∈ Y then Real.exp (κ * (Y.card : ℝ)) * ‖scaled Y‖ else 0) ≤ T * bound := by
    have hnorm (Y : Finset (Fin N)) : ‖scaled Y‖ = T * ‖terms Y‖ := by
      change ‖(T : ℂ) • terms Y‖ = T * ‖terms Y‖
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT.le]
    calc
      _ = T * ∑ Y : Finset (Fin N),
          if i ∈ Y then Real.exp (κ * (Y.card : ℝ)) * ‖terms Y‖ else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro Y _
        by_cases h : i ∈ Y
        · simp only [ite_eq_left h, hnorm]
          ring
        · simp [h]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hBudget i) hT.le
  obtain ⟨c, hc⟩ := (hScaledSupport ∅).empty_eq_smul_one
  have hCentered : ‖A - c • 1‖ ≤ (N : ℝ) * (T * bound) := by
    rw [hScaledSum, ← hc]
    exact centeredSum_norm_le_totalBudget hκ.le scaled hScaledBudget
  have hDouble (j : ℕ) (hj : j < N) :
      ‖A * (A * V j - V j * A) - (A * V j - V j * A) * A‖ ≤ 4 * (T * bound) ^ 2 / κ := by
    let i : Fin N := ⟨j, hj⟩
    apply Witness.weighted_double_commutator_le Finset.univ scaled A (V j) i (T * bound) κ
      hκ (mul_nonneg hT.le hBound) (hVNorm j hj) hScaledSum
    · intro Y hi
      have hdisj : Disjoint Y ({i} : Finset (Fin N)) := by
        rw [Finset.disjoint_singleton_right]
        exact hi
      exact (hScaledSupport Y).commute_of_disjoint (hVSupport i) hdisj
    · intro Y Z hdisj
      exact (hScaledSupport Z).commute_of_disjoint (hScaledSupport Y) hdisj.symm
    · exact hScaledBudget
  have hError : 2 * ‖A - c • 1‖ * ‖E‖ ≤ ‖γ‖ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCentered (by norm_num))
      (norm_nonneg E)).trans hE
  exact Witness.resonant_tangent_contradiction A U B E phases c β γ hβ hγ V p N hN
    (4 * (T * bound) ^ 2 / κ) hA hExpA hU hPhase hBCol hBRow hVCol hVRow
    hError hDouble hEdge hSmall

theorem eventually_noQuasiLocalLogarithm_of_tangent {α : Type*} {l : Filter α}
    {N d : ℕ} (hN : 0 < N) (T κ bound : ℝ) (hT : 0 < T) (hκ : 0 < κ) (hBound : 0 ≤ bound)
    (U E : α → Operator N d) (B : Operator N d) (phases : Configuration N d → ℂ)
    (β : α → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (V : ℕ → Operator N d) (p : ℕ → Configuration N d)
    (hU : Filter.Tendsto U l (𝓝 (Matrix.diagonal phases))) (hE : Filter.Tendsto E l (𝓝 0))
    (hFactor : ∀ᶠ x in l, β x ≠ 0 ∧ U x = Matrix.diagonal phases + β x • (B + E x))
    (hPhase : phases (p 0) = phases (p N))
    (hBCol : ∀ a, B a (p N) = if a = p 0 then γ else 0)
    (hBRow : ∀ a, B (p 0) a = if a = p N then γ else 0)
    (hVCol : ∀ j < N, ∀ a, V j a (p (j + 1)) = if a = p j then 1 else 0)
    (hVRow : ∀ j < N, ∀ a, V j (p j) a = if a = p (j + 1) then 1 else 0)
    (hVSupport : ∀ j : Fin N, ActsOn {j} (V j.val))
    (hVNorm : ∀ j < N, ‖V j‖ ≤ 1)
    (hEdge : ∀ j < N, 4 / (N : ℝ) ≤ ((star (Matrix.diagonal phases) * V j *
      Matrix.diagonal phases - V j) (p j) (p (j + 1))).im)
    (hSmall : (N : ℝ) * (4 * (T * bound) ^ 2 / κ) < 2) :
    ∀ᶠ x in l, ¬ HasQuasiLocalLogarithm (U x) T κ bound := by
  have hsmallE := Witness.eventually_small_centered_error E hE ((N : ℝ) * (T * bound)) γ hγ
  have hsmallEdge := Witness.eventually_conjugation_edge_lower U (Matrix.diagonal phases) hU V p N hN hEdge
  filter_upwards [hFactor, hsmallE, hsmallEdge] with x hx hxE hxEdge
  exact noQuasiLocalLogarithm_of_tangent hN T κ bound hT hκ hBound (U x) B (E x) phases (β x) γ
    hx.1 hγ V p hx.2 hPhase hBCol hBRow hVCol hVRow hVSupport hVNorm hxE hxEdge hSmall

/-- A concrete qubit drive supplies this endpoint family at the indicated period. -/
structure ResonantTangentDrive (N : ℕ) (T : ℝ) where
  smallParameter : Filter ℝ
  nontrivial : smallParameter.NeBot
  endpoint : ℝ → Operator N 2
  error : ℝ → Operator N 2
  tangent : Operator N 2
  phases : Configuration N 2 → ℂ
  parameterPower : ℝ → ℂ
  tangentEntry : ℂ
  tangentEntry_ne_zero : tangentEntry ≠ 0
  spinFlip : ℕ → Operator N 2
  path : ℕ → Configuration N 2
  endpoint_limit : Filter.Tendsto endpoint smallParameter (𝓝 (Matrix.diagonal phases))
  error_limit : Filter.Tendsto error smallParameter (𝓝 0)
  endpoint_factorization : ∀ᶠ ε in smallParameter, parameterPower ε ≠ 0 ∧
    endpoint ε = Matrix.diagonal phases + parameterPower ε • (tangent + error ε)
  polarized_phase_resonance : phases (path 0) = phases (path N)
  tangent_column : ∀ a, tangent a (path N) = if a = path 0 then tangentEntry else 0
  tangent_row : ∀ a, tangent (path 0) a = if a = path N then tangentEntry else 0
  spin_flip_column : ∀ j < N, ∀ a, spinFlip j a (path (j + 1)) = if a = path j then 1 else 0
  spin_flip_row : ∀ j < N, ∀ a, spinFlip j (path j) a = if a = path (j + 1) then 1 else 0
  spin_flip_support : ∀ j : Fin N, ActsOn {j} (spinFlip j.val)
  spin_flip_norm : ∀ j < N, ‖spinFlip j‖ ≤ 1
  diagonal_edge_increment : ∀ j < N, 4 / (N : ℝ) ≤ ((star (Matrix.diagonal phases) * spinFlip j *
    Matrix.diagonal phases - spinFlip j) (path j) (path (j + 1))).im
  realized_by_local_drive : ∀ᶠ ε in smallParameter, ∃ (drive : LocalDrive N 2 2 T 1) (U : ℝ → Operator N 2),
    IsPropagator (totalHamiltonian drive.terms) U T ∧ U T = endpoint ε

def ResonantTangentDriveFamily : Prop :=
  ∀ N : ℕ, 4 ≤ N → Nonempty (ResonantTangentDrive N (2 * Real.pi / (N : ℝ)))

theorem linearCounterexamples_of_resonantTangentDrives (hFamily : ResonantTangentDriveFamily) :
    LinearCounterexamples := by
  intro C κ hC hκ
  let x : ℝ := 2 * Real.pi
  have hx : 0 < x := by dsimp [x]; positivity
  refine ⟨x⁻¹, inv_pos.mpr hx, ?_⟩
  intro n₀
  let q := 4 * (x * C) ^ 2 / κ
  obtain ⟨m, hm⟩ := exists_nat_gt q
  let N := max n₀ (max 4 m)
  have hn₀ : n₀ ≤ N := le_max_left _ _
  have hfour : 4 ≤ N := (le_max_left 4 m).trans (le_max_right n₀ _)
  have hmN : m ≤ N := (le_max_right 4 m).trans (le_max_right n₀ _)
  have hN : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hfour
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hlarge : q < (N : ℝ) := hm.trans_le (by exact_mod_cast hmN)
  let T := x / (N : ℝ)
  have hT : 0 < T := div_pos hx hn
  have hSmall : (N : ℝ) * (4 * (T * C) ^ 2 / κ) < 2 := by
    have heq : (N : ℝ) * (4 * (T * C) ^ 2 / κ) = q / (N : ℝ) := by
      dsimp [T, q]
      field_simp [hn.ne', hκ.ne']
    rw [heq, div_lt_iff₀ hn]
    linarith
  obtain ⟨model⟩ : Nonempty (ResonantTangentDrive N T) := hFamily N hfour
  have hbad := eventually_noQuasiLocalLogarithm_of_tangent hN T κ C hT hκ hC.le
    model.endpoint model.error model.tangent model.phases model.parameterPower
    model.tangentEntry model.tangentEntry_ne_zero model.spinFlip model.path
    model.endpoint_limit model.error_limit model.endpoint_factorization
    model.polarized_phase_resonance model.tangent_column model.tangent_row
    model.spin_flip_column model.spin_flip_row model.spin_flip_support model.spin_flip_norm
    model.diagonal_edge_increment hSmall
  let : model.smallParameter.NeBot := model.nontrivial
  obtain ⟨ε, ⟨drive, U, hprop, hend⟩, hNoLog⟩ := (model.realized_by_local_drive.and hbad).exists
  refine ⟨N, 1, T, hn₀, hN, zero_le_one, hT, ?_, drive, U, hprop, ?_⟩
  · simp [T, div_eq_mul_inv, mul_comm]
  · simpa only [hend, mul_one] using hNoLog

theorem negativeTarget_of_resonantTangentDrives (hFamily : ResonantTangentDriveFamily) :
    NegativeTarget := negativeTarget_of_linearCounterexamples
      (linearCounterexamples_of_resonantTangentDrives hFamily)

#print axioms noQuasiLocalLogarithm_of_tangent
#print axioms eventually_noQuasiLocalLogarithm_of_tangent
#print axioms negativeTarget_of_resonantTangentDrives

end PC005156

end

section

namespace PC005156.OnSitePhase

open SingleSitePauli
open scoped BigOperators Matrix.Norms.L2Operator

/-- The Hamming weight of a computational-basis string. -/
def ones {N : ℕ} (s : Bits N) : ℕ := (Finset.univ.filter fun i => s i = 1).card

private noncomputable def angle (N : ℕ) (s : Bits N) : ℝ :=
  Real.pi - 2 * Real.pi * (ones s : ℝ) / (N : ℝ)

/-- The eigenphases of the uniform on-site Z pulse. -/
noncomputable def phases (N : ℕ) (s : Bits N) : ℂ :=
  Complex.exp ((-Complex.I) * (angle N s : ℂ))

private theorem sum_bitSign {N : ℕ} (s : Bits N) :
    (∑ i : Fin N, bitSign (s i)) = (N : ℂ) - 2 * (ones s : ℂ) := by
  have hsign (b : Fin 2) : bitSign b = 1 - 2 * (if b = 1 then 1 else (0 : ℂ)) := by
    fin_cases b <;> norm_num [bitSign]
  simp_rw [hsign, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, ones]
  simp

/-- Exponentiating the sum of the on-site Z terms gives the indicated diagonal pulse. -/
theorem diagonal_eq_exp (N : ℕ) (hN : 0 < N) :
    Matrix.diagonal (phases N) =
      NormedSpace.exp (((-Complex.I) * ((Real.pi / (N : ℝ) : ℝ) : ℂ)) •
        ∑ i : Fin N, Z i) := by
  let f (i : Fin N) (s : Bits N) := bitSign (s i)
  have hsum : (∑ i : Fin N, Z i) = Matrix.diagonal (∑ i : Fin N, f i) := by
    exact (map_sum (Matrix.diagonalAddMonoidHom (Bits N) ℂ) f Finset.univ).symm
  rw [hsum, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext s
  simp only [phases, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Pi.smul_apply,
    smul_eq_mul, Finset.sum_apply, f, sum_bitSign]
  congr 1
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold angle
  push_cast
  field_simp

/-- Flip sites in increasing order, starting from the all-zero configuration. -/
def path (N j : ℕ) : Bits N := fun k => if k.val < j then 1 else 0

theorem path_zero (N : ℕ) : path N 0 = fun _ => 0 := by
  funext k
  simp [path]

theorem path_end (N : ℕ) : path N N = fun _ => 1 := by
  funext k
  simp [path, k.isLt]

theorem ones_path (N j : ℕ) (hj : j ≤ N) : ones (path N j) = j := by
  unfold ones
  rw [← Finset.card_range j]
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    simpa [path, Finset.mem_filter, Finset.mem_range, ite_eq_left_iff] using hi
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro k hk
    have hkj := Finset.mem_range.mp hk
    refine ⟨⟨k, hkj.trans_le hj⟩, ?_, rfl⟩
    simp [path, hkj]

theorem polarized_phase_resonance (N : ℕ) (hN : 0 < N) :
    phases N (path N 0) = phases N (path N N) := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hzero : angle N (path N 0) = Real.pi := by
    simp [angle, ones_path N 0 (Nat.zero_le N)]
  have hend : angle N (path N N) = -Real.pi := by
    rw [angle, ones_path N N le_rfl]
    field_simp
    ring
  have hπ : (-Complex.I) * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) := by ring
  have hnegπ : (-Complex.I) * ((-Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [phases, phases, hzero, hend, hπ, hnegπ, Complex.exp_neg, Complex.exp_pi_mul_I]
  simp

/-- The Pauli X at an in-range path index, with zero padding outside the path. -/
def spinFlip (N j : ℕ) : QubitOperator N := if hj : j < N then X ⟨j, hj⟩ else 0

theorem spinFlip_eq (N j : ℕ) (hj : j < N) : spinFlip N j = X ⟨j, hj⟩ := by
  simp [spinFlip, hj]

private theorem flip_path (N j : ℕ) (hj : j < N) :
    flip ⟨j, hj⟩ (path N j) = path N (j + 1) := by
  funext k
  by_cases h : k = ⟨j, hj⟩
  · subst k
    simp [path, bitFlip]
  · have hne : k.val ≠ j := fun hval => h (Fin.ext hval)
    have hlt : k.val < j ↔ k.val < j + 1 := by omega
    simp [flip_apply_ne h, path, hlt]

theorem spin_flip_column (N : ℕ) :
    ∀ j < N, ∀ a, spinFlip N j a (path N (j + 1)) = if a = path N j then 1 else 0 := by
  intro j hj a
  have hinj : Function.Injective (flip ⟨j, hj⟩ : Bits N → Bits N) :=
    (flipEquiv ⟨j, hj⟩).injective
  rw [spinFlip_eq N j hj, X_apply, ← flip_path N j hj]
  simp only [hinj.eq_iff]

theorem spin_flip_row (N : ℕ) :
    ∀ j < N, ∀ a, spinFlip N j (path N j) a = if a = path N (j + 1) then 1 else 0 := by
  intro j hj a
  rw [spinFlip_eq N j hj, X_apply, flip_path N j hj]
  simp only [eq_comm (a := path N (j + 1))]

theorem spin_flip_support (N : ℕ) : ∀ j : Fin N, ActsOn {j} (spinFlip N j.val) := by
  intro j
  rw [spinFlip_eq N j.val j.isLt]
  exact X_actsOn j

theorem spin_flip_norm (N : ℕ) : ∀ j < N, ‖spinFlip N j‖ ≤ 1 := by
  intro j hj
  rw [spinFlip_eq N j hj, norm_X]

theorem diagonal_edge_im (N : ℕ) (j : ℕ) (hj : j < N) :
    ((star (Matrix.diagonal (phases N)) * spinFlip N j * Matrix.diagonal (phases N)
      - spinFlip N j) (path N j) (path N (j + 1))).im = Real.sin (2 * Real.pi / (N : ℝ)) := by
  have hflip : spinFlip N j (path N j) (path N (j + 1)) = 1 := by
    rw [spin_flip_row N j hj, ite_eq_left rfl]
  have hangle : (angle N (path N j) : ℂ) * Complex.I +
      (-Complex.I) * (angle N (path N (j + 1)) : ℂ) =
      ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
    simp only [angle, ones_path N j hj.le, ones_path N (j + 1) hj]
    push_cast
    ring
  rw [Matrix.sub_apply]
  change (((Matrix.diagonal (phases N)).conjTranspose * spinFlip N j *
      Matrix.diagonal (phases N)) (path N j) (path N (j + 1))
      - spinFlip N j (path N j) (path N (j + 1))).im = _
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul, hflip, mul_one]
  simp only [Pi.star_apply, phases, Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
    neg_neg, Complex.conj_ofReal, ← Complex.exp_add, mul_comm Complex.I, hangle, Complex.sub_im,
    Complex.one_im, sub_zero, Complex.exp_ofReal_mul_I_im]

theorem diagonal_edge_increment (N : ℕ) (hN : 4 ≤ N) :
    ∀ j < N, 4 / (N : ℝ) ≤ ((star (Matrix.diagonal (phases N)) * spinFlip N j *
      Matrix.diagonal (phases N) - spinFlip N j) (path N j) (path N (j + 1))).im := by
  intro j hj
  rw [diagonal_edge_im N j hj]
  exact Witness.sine_lower_bound N hN

#print axioms diagonal_eq_exp
#print axioms polarized_phase_resonance
#print axioms spin_flip_column
#print axioms spin_flip_row
#print axioms spin_flip_support
#print axioms spin_flip_norm
#print axioms diagonal_edge_im
#print axioms diagonal_edge_increment

end PC005156.OnSitePhase

end

section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix.Norms.L2Operator

namespace PC005156

/-- The static Hamiltonian used for one pulse, with its official support decomposition. -/
structure PulseStage (N d k : ℕ) where
  terms : Finset (Fin N) → Operator N d
  supported : ∀ X, ActsOn X (terms X)
  fewBody : ∀ X, k < X.card → terms X = 0
  localBound : ∀ i : Fin N, (∑ X : Finset (Fin N), if i ∈ X then ‖terms X‖ else 0) ≤ 1
  hermitian : (∑ X, terms X).IsHermitian

/-- A pulse of signed angle `angle` in a slot of length `duration`. -/
structure ScheduledPulse (N d k : ℕ) where
  stage : PulseStage N d k
  angle : ℝ
  duration : ℝ
  duration_pos : 0 < duration
  angle_bound : (3 / 2 : ℝ) * |angle| ≤ duration

variable {N d k : ℕ}

def PulseStage.hamiltonian (stage : PulseStage N d k) : Operator N d :=
  ∑ X, stage.terms X

def ScheduledPulse.rotation (pulse : ScheduledPulse N d k) : Operator N d :=
  NormedSpace.exp (pulse.angle • ((-Complex.I) • pulse.stage.hamiltonian))

/-- Pulses are listed in chronological order. The latest factor multiplies on the left. -/
def pulseEndpoint : List (ScheduledPulse N d k) → Operator N d
  | [] => 1
  | pulse :: rest => pulseEndpoint rest * pulse.rotation

private def pulseSlope (x : ℝ) : ℝ := max 0 (6 * x * (1 - x))

private theorem continuous_pulseSlope : Continuous pulseSlope := by
  unfold pulseSlope
  exact continuous_const.max ((continuous_const.mul continuous_id).mul
    (continuous_const.sub continuous_id))

private theorem pulseSlope_of_nonpos {x : ℝ} (hx : x ≤ 0) : pulseSlope x = 0 := by
  unfold pulseSlope
  exact max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private theorem pulseSlope_of_one_le {x : ℝ} (hx : 1 ≤ x) : pulseSlope x = 0 := by
  unfold pulseSlope
  exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))

private theorem pulseSlope_abs_le (x : ℝ) : |pulseSlope x| ≤ 3 / 2 := by
  rw [abs_of_nonneg (le_max_left _ _)]
  apply max_le (by norm_num)
  nlinarith [sq_nonneg (x - 1 / 2)]

private def pulsePrimitive (x : ℝ) : ℝ := ∫ s in 0..x, pulseSlope s

private theorem hasDerivAt_pulsePrimitive (x : ℝ) :
    HasDerivAt pulsePrimitive (pulseSlope x) x := by
  exact intervalIntegral.integral_hasDerivAt_right (continuous_pulseSlope.intervalIntegrable 0 x)
    continuous_pulseSlope.stronglyMeasurable.stronglyMeasurableAtFilter
    continuous_pulseSlope.continuousAt

private theorem pulsePrimitive_of_nonpos {x : ℝ} (hx : x ≤ 0) : pulsePrimitive x = 0 := by
  unfold pulsePrimitive
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · rw [uIcc_of_ge hx]
    intro s hs
    exact pulseSlope_of_nonpos hs.2

private theorem pulsePrimitive_one : pulsePrimitive 1 = 1 := by
  let p : ℝ → ℝ := fun x => 3 * x ^ 2 - 2 * x ^ 3
  have hDeriv (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt p (pulseSlope x) x := by
    have h := ((((hasDerivAt_id' x).fun_pow 2).const_mul 3).fun_sub
      (((hasDerivAt_id' x).fun_pow 3).const_mul 2))
    have hSlope : pulseSlope x = 6 * x * (1 - x) :=
      max_eq_right (mul_nonneg (by linarith [hx.1]) (by linarith [hx.2]))
    rw [hSlope]
    convert h using 1
    ring
  unfold pulsePrimitive
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (by unfold p; fun_prop) hDeriv (continuous_pulseSlope.intervalIntegrable 0 1)]
  norm_num [p]

private theorem pulsePrimitive_of_one_le {x : ℝ} (hx : 1 ≤ x) : pulsePrimitive x = 1 := by
  have hInt : (∫ s in 1..x, pulseSlope s) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · rw [uIcc_of_le hx]
      intro s hs
      exact pulseSlope_of_one_le hs.1
  have hSplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (continuous_pulseSlope.intervalIntegrable 0 1) (continuous_pulseSlope.intervalIntegrable 1 x)
  change pulsePrimitive 1 + (∫ s in 1..x, pulseSlope s) = pulsePrimitive x at hSplit
  simpa [pulsePrimitive_one, hInt] using hSplit.symm

private def pulseSpeed (pulse : ScheduledPulse N d k) (start t : ℝ) : ℝ :=
  pulse.angle * (pulseSlope ((t - start) / pulse.duration) / pulse.duration)

private def pulseAngle (pulse : ScheduledPulse N d k) (start t : ℝ) : ℝ :=
  pulse.angle * pulsePrimitive ((t - start) / pulse.duration)

private theorem continuous_pulseSpeed (pulse : ScheduledPulse N d k) (start : ℝ) :
    Continuous (pulseSpeed pulse start) := by
  unfold pulseSpeed
  exact continuous_const.mul ((continuous_pulseSlope.comp
    ((continuous_id.sub continuous_const).div_const _)).div_const _)

private theorem hasDerivAt_pulseAngle (pulse : ScheduledPulse N d k) (start t : ℝ) :
    HasDerivAt (pulseAngle pulse start) (pulseSpeed pulse start t) t := by
  have hAffine := ((hasDerivAt_id t).sub_const start).div_const pulse.duration
  have h := ((hasDerivAt_pulsePrimitive ((t - start) / pulse.duration)).comp t hAffine).const_mul
    pulse.angle
  change HasDerivAt (fun v => pulse.angle * pulsePrimitive ((v - start) / pulse.duration))
    (pulseSpeed pulse start t) t
  simpa [pulseSpeed, Function.comp_def, div_eq_mul_inv] using h

private theorem normalized_nonpos (pulse : ScheduledPulse N d k) {start t : ℝ}
    (h : t ≤ start) : (t - start) / pulse.duration ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) pulse.duration_pos.le

private theorem normalized_one_le (pulse : ScheduledPulse N d k) {start t : ℝ}
    (h : start + pulse.duration ≤ t) : 1 ≤ (t - start) / pulse.duration := by
  apply (le_div_iff₀ pulse.duration_pos).2
  linarith

private theorem pulseSpeed_before (pulse : ScheduledPulse N d k) {start t : ℝ}
    (h : t ≤ start) : pulseSpeed pulse start t = 0 := by
  simp [pulseSpeed, pulseSlope_of_nonpos (normalized_nonpos pulse h)]

private theorem pulseSpeed_after (pulse : ScheduledPulse N d k) {start t : ℝ}
    (h : start + pulse.duration ≤ t) : pulseSpeed pulse start t = 0 := by
  simp [pulseSpeed, pulseSlope_of_one_le (normalized_one_le pulse h)]

private theorem pulseAngle_before (pulse : ScheduledPulse N d k) {start t : ℝ}
    (h : t ≤ start) : pulseAngle pulse start t = 0 := by
  simp [pulseAngle, pulsePrimitive_of_nonpos (normalized_nonpos pulse h)]

private theorem pulseAngle_after (pulse : ScheduledPulse N d k) {start t : ℝ}
    (h : start + pulse.duration ≤ t) : pulseAngle pulse start t = pulse.angle := by
  simp [pulseAngle, pulsePrimitive_of_one_le (normalized_one_le pulse h)]

private theorem pulseSpeed_abs_le (pulse : ScheduledPulse N d k) (start t : ℝ) :
    |pulseSpeed pulse start t| ≤ 1 := by
  rw [pulseSpeed, abs_mul, abs_div, abs_of_pos pulse.duration_pos, ← mul_div_assoc]
  refine (div_le_iff₀ pulse.duration_pos).2 ?_
  rw [one_mul]
  calc
    |pulse.angle| * |pulseSlope ((t - start) / pulse.duration)| ≤ |pulse.angle| * (3 / 2) :=
      mul_le_mul_of_nonneg_left (pulseSlope_abs_le _) (abs_nonneg _)
    _ ≤ pulse.duration := by simpa [mul_comm] using pulse.angle_bound

private def scheduleDuration (pulses : List (ScheduledPulse N d k)) : ℝ :=
  (pulses.map ScheduledPulse.duration).sum

private theorem scheduleDuration_nonneg (pulses : List (ScheduledPulse N d k)) :
    0 ≤ scheduleDuration pulses := by
  unfold scheduleDuration
  apply List.sum_nonneg
  intro value hv
  obtain ⟨pulse, _, rfl⟩ := List.mem_map.mp hv
  exact pulse.duration_pos.le

private def scheduleTerms (start : ℝ) : List (ScheduledPulse N d k) →
    Finset (Fin N) → ℝ → Operator N d
  | [], _, _ => 0
  | pulse :: rest, X, t => pulseSpeed pulse start t • pulse.stage.terms X +
      scheduleTerms (start + pulse.duration) rest X t

private def scheduleHamiltonian (start : ℝ) (pulses : List (ScheduledPulse N d k)) :
    ℝ → Operator N d := totalHamiltonian (scheduleTerms start pulses)

private theorem scheduleHamiltonian_nil (start t : ℝ) :
    scheduleHamiltonian start ([] : List (ScheduledPulse N d k)) t = 0 := by
  classical
  simp [scheduleHamiltonian, totalHamiltonian, scheduleTerms]

private theorem scheduleHamiltonian_cons (pulse : ScheduledPulse N d k)
    (rest : List (ScheduledPulse N d k)) (start t : ℝ) :
    scheduleHamiltonian start (pulse :: rest) t =
      pulseSpeed pulse start t • pulse.stage.hamiltonian +
        scheduleHamiltonian (start + pulse.duration) rest t := by
  classical
  simp [scheduleHamiltonian, totalHamiltonian, scheduleTerms, PulseStage.hamiltonian,
    Finset.sum_add_distrib, Finset.smul_sum]

private theorem scheduleTerms_before (pulses : List (ScheduledPulse N d k))
    (X : Finset (Fin N)) {start t : ℝ} (h : t ≤ start) : scheduleTerms start pulses X t = 0 := by
  induction pulses generalizing start with
  | nil => rfl
  | cons pulse rest ih =>
      have hRest : t ≤ start + pulse.duration := by linarith [pulse.duration_pos]
      simp [scheduleTerms, pulseSpeed_before pulse h, ih hRest]

private theorem scheduleTerms_after (pulses : List (ScheduledPulse N d k))
    (X : Finset (Fin N)) {start t : ℝ} (h : start + scheduleDuration pulses ≤ t) :
    scheduleTerms start pulses X t = 0 := by
  induction pulses generalizing start with
  | nil => rfl
  | cons pulse rest ih =>
      have hRest : start + pulse.duration + scheduleDuration rest ≤ t := by
        simp only [scheduleDuration, List.map_cons, List.sum_cons] at h ⊢
        linarith
      have hHead : start + pulse.duration ≤ t := by linarith [scheduleDuration_nonneg rest]
      simp [scheduleTerms, pulseSpeed_after pulse hHead, ih hRest]

private theorem actsOn_zero (X : Finset (Fin N)) : ActsOn (d := d) X 0 := by
  classical
  refine ⟨0, ?_⟩
  intro a b
  split_ifs <;> rfl

private theorem actsOn_real_smul {X : Finset (Fin N)} {A : Operator N d}
    (h : ActsOn X A) (r : ℝ) : ActsOn X (r • A) := by
  classical
  obtain ⟨L, hL⟩ := h
  refine ⟨r • L, ?_⟩
  intro a b
  rw [Matrix.smul_apply, hL]
  split_ifs <;> simp [Matrix.smul_apply]

private theorem scheduleTerms_supported (pulses : List (ScheduledPulse N d k))
    (X : Finset (Fin N)) (start t : ℝ) : ActsOn X (scheduleTerms start pulses X t) := by
  induction pulses generalizing start with
  | nil => exact actsOn_zero X
  | cons pulse rest ih =>
      by_cases h : t ≤ start + pulse.duration
      · simpa [scheduleTerms, scheduleTerms_before rest X h] using
          actsOn_real_smul (pulse.stage.supported X) (pulseSpeed pulse start t)
      · simpa [scheduleTerms, pulseSpeed_after pulse (le_of_not_ge h)] using
          ih (start + pulse.duration)

private theorem scheduleTerms_fewBody (pulses : List (ScheduledPulse N d k))
    (X : Finset (Fin N)) (hX : k < X.card) (start t : ℝ) : scheduleTerms start pulses X t = 0 := by
  induction pulses generalizing start with
  | nil => rfl
  | cons pulse rest ih => simp [scheduleTerms, pulse.stage.fewBody X hX, ih]

private theorem scheduleTerms_localBound (pulses : List (ScheduledPulse N d k))
    (i : Fin N) (start t : ℝ) :
    (∑ X : Finset (Fin N), if i ∈ X then ‖scheduleTerms start pulses X t‖ else 0) ≤ 1 := by
  classical
  induction pulses generalizing start with
  | nil => simp [scheduleTerms]
  | cons pulse rest ih =>
      by_cases h : t ≤ start + pulse.duration
      · simp only [scheduleTerms, scheduleTerms_before rest _ h, add_zero]
        refine (Finset.sum_le_sum fun X _ => ?_).trans (pulse.stage.localBound i)
        split_ifs
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (pulseSpeed_abs_le pulse start t)
        · exact le_rfl
      · simpa [scheduleTerms, pulseSpeed_after pulse (le_of_not_ge h)] using
          ih (start + pulse.duration)

private theorem scheduleHamiltonian_hermitian (pulses : List (ScheduledPulse N d k))
    (start t : ℝ) : (scheduleHamiltonian start pulses t).IsHermitian := by
  induction pulses generalizing start with
  | nil => simp [scheduleHamiltonian_nil]
  | cons pulse rest ih =>
      rw [scheduleHamiltonian_cons]
      exact (pulse.stage.hermitian.smul (IsSelfAdjoint.all _)).add (ih _)

private theorem continuous_scheduleHamiltonian (pulses : List (ScheduledPulse N d k))
    (start : ℝ) : Continuous (scheduleHamiltonian start pulses) := by
  induction pulses generalizing start with
  | nil =>
      have h : scheduleHamiltonian start ([] : List (ScheduledPulse N d k)) = fun _ => 0 :=
        funext (scheduleHamiltonian_nil start)
      rw [h]
      exact continuous_const
  | cons pulse rest ih =>
      have h : scheduleHamiltonian start (pulse :: rest) = fun t =>
          pulseSpeed pulse start t • pulse.stage.hamiltonian +
            scheduleHamiltonian (start + pulse.duration) rest t :=
        funext (scheduleHamiltonian_cons pulse rest start)
      rw [h]
      exact ((continuous_pulseSpeed pulse start).smul continuous_const).add (ih _)

private def pulseEvolution (pulse : ScheduledPulse N d k) (start t : ℝ) : Operator N d :=
  NormedSpace.exp (pulseAngle pulse start t • ((-Complex.I) • pulse.stage.hamiltonian))

private theorem hasDerivAt_pulseEvolution (pulse : ScheduledPulse N d k) (start t : ℝ) :
    HasDerivAt (pulseEvolution pulse start)
      ((-Complex.I) • ((pulseSpeed pulse start t • pulse.stage.hamiltonian) *
        pulseEvolution pulse start t)) t := by
  let generator := (-Complex.I) • pulse.stage.hamiltonian
  have hExp := hasDerivAt_exp_smul_const' (𝕂 := ℝ) generator (pulseAngle pulse start t)
  have hComp := hExp.scomp t (hasDerivAt_pulseAngle pulse start t)
  unfold pulseEvolution
  simpa only [Function.comp_def, generator, smul_mul_assoc, smul_comm (pulseSpeed pulse start t)]
    using hComp

private def scheduleEvolution (start : ℝ) : List (ScheduledPulse N d k) → ℝ → Operator N d
  | [], _ => 1
  | pulse :: rest, t => scheduleEvolution (start + pulse.duration) rest t * pulseEvolution pulse start t

private theorem scheduleEvolution_before (pulses : List (ScheduledPulse N d k))
    {start t : ℝ} (h : t ≤ start) : scheduleEvolution start pulses t = 1 := by
  induction pulses generalizing start with
  | nil => rfl
  | cons pulse rest ih =>
      have hRest : t ≤ start + pulse.duration := by linarith [pulse.duration_pos]
      simp [scheduleEvolution, ih hRest, pulseEvolution, pulseAngle_before pulse h, NormedSpace.exp_zero]

private theorem scheduleEvolution_after (pulses : List (ScheduledPulse N d k))
    {start t : ℝ} (h : start + scheduleDuration pulses ≤ t) :
    scheduleEvolution start pulses t = pulseEndpoint pulses := by
  induction pulses generalizing start with
  | nil => rfl
  | cons pulse rest ih =>
      have hRest : start + pulse.duration + scheduleDuration rest ≤ t := by
        simp only [scheduleDuration, List.map_cons, List.sum_cons] at h ⊢
        linarith
      have hHead : start + pulse.duration ≤ t := by linarith [scheduleDuration_nonneg rest]
      simp [scheduleEvolution, ih hRest, pulseEvolution, pulseAngle_after pulse hHead,
        pulseEndpoint, ScheduledPulse.rotation]

private theorem hasDerivAt_scheduleEvolution (pulses : List (ScheduledPulse N d k)) (start t : ℝ) :
    HasDerivAt (scheduleEvolution start pulses)
      ((-Complex.I) • (scheduleHamiltonian start pulses t * scheduleEvolution start pulses t)) t := by
  induction pulses generalizing start with
  | nil => simpa [scheduleEvolution, scheduleHamiltonian_nil] using
      (hasDerivAt_const t (1 : Operator N d))
  | cons pulse rest ih =>
      have hProduct := (ih (start + pulse.duration)).fun_mul
        (hasDerivAt_pulseEvolution pulse start t)
      by_cases h : t ≤ start + pulse.duration
      · have hTailH : scheduleHamiltonian (start + pulse.duration) rest t = 0 := by
          classical
          simp [scheduleHamiltonian, totalHamiltonian, scheduleTerms_before rest _ h]
        have hTailU := scheduleEvolution_before rest h
        simpa only [scheduleEvolution, scheduleHamiltonian_cons, hTailH, hTailU,
          mul_one, one_mul, zero_mul, smul_zero, zero_add, add_zero] using hProduct
      · simpa only [scheduleEvolution, scheduleHamiltonian_cons,
          pulseSpeed_after pulse (le_of_not_ge h), zero_smul, zero_add, zero_mul, smul_zero,
          mul_zero, add_zero, smul_mul_assoc, mul_assoc] using hProduct

/-- Realize a chronological list of pulses as a drive of period `T`. Unused time is idle. -/
theorem realizePulseSchedule (pulses : List (ScheduledPulse N d k)) {T : ℝ}
    (hT : 0 < T) (hBudget : (pulses.map ScheduledPulse.duration).sum ≤ T) :
    ∃ (drive : LocalDrive N d k T 1) (U : ℝ → Operator N d),
      IsPropagator (totalHamiltonian drive.terms) U T ∧ U T = pulseEndpoint pulses := by
  classical
  have hLength : 0 + scheduleDuration pulses ≤ T := by simpa [scheduleDuration] using hBudget
  let terms := fun X t => scheduleTerms 0 pulses X (toIcoMod hT 0 t)
  have hAgree : EqOn (totalHamiltonian terms) (scheduleHamiltonian 0 pulses) (Icc 0 T) := by
    intro t ht
    change scheduleHamiltonian 0 pulses (toIcoMod hT 0 t) = scheduleHamiltonian 0 pulses t
    rcases ht.2.lt_or_eq with h | h
    · rw [(toIcoMod_eq_self hT).mpr ⟨ht.1, by simpa using h⟩]
    · rw [h]
      have hMod : toIcoMod hT 0 T = 0 := by simpa using toIcoMod_apply_right hT 0
      rw [hMod]
      simp [scheduleHamiltonian, totalHamiltonian, scheduleTerms_before pulses _ le_rfl,
        scheduleTerms_after pulses _ hLength]
  have hContinuous : ContinuousOn (totalHamiltonian terms) (Icc 0 T) :=
    (continuous_scheduleHamiltonian pulses 0).continuousOn.congr hAgree
  let drive : LocalDrive N d k T 1 :=
    { terms := terms
      supported := fun X t => scheduleTerms_supported pulses X 0 (toIcoMod hT 0 t)
      fewBody := fun X t hX => scheduleTerms_fewBody pulses X hX 0 (toIcoMod hT 0 t)
      localBound := fun i t => scheduleTerms_localBound pulses i 0 (toIcoMod hT 0 t)
      hermitian := fun t => scheduleHamiltonian_hermitian pulses 0 (toIcoMod hT 0 t)
      periodic := by
        intro t
        change scheduleHamiltonian 0 pulses (toIcoMod hT 0 (t + T)) =
          scheduleHamiltonian 0 pulses (toIcoMod hT 0 t)
        rw [toIcoMod_add_right]
      integrable := hContinuous.intervalIntegrable_of_Icc hT.le }
  refine ⟨drive, scheduleEvolution 0 pulses, ?_, scheduleEvolution_after pulses hLength⟩
  apply isPropagator_of_continuous_hamiltonian hT.le (scheduleEvolution_before pulses le_rfl)
    hContinuous
  intro t ht
  rw [hAgree ht]
  exact hasDerivAt_scheduleEvolution pulses 0 t

#print axioms realizePulseSchedule

end PC005156

end

section

namespace PC005156

open Filter PauliChain SingleSitePauli TangentWord
open scoped BigOperators Matrix.Norms.L2Operator Topology

private theorem qubit_actsOn_zero {N : ℕ} (S : Finset (Fin N)) : ActsOn S (0 : QubitOperator N) := by
  classical
  exact ⟨0, fun a b => by split <;> simp⟩

private theorem actsOn_smul {N : ℕ} {S : Finset (Fin N)} {A : QubitOperator N}
    (hA : ActsOn S A) (c : ℂ) : ActsOn S (c • A) := by
  classical
  obtain ⟨M, hM⟩ := hA
  refine ⟨c • M, fun a b => ?_⟩
  rw [Matrix.smul_apply, hM]
  split <;> simp

private noncomputable def phaseTerms (N : ℕ) (S : Finset (Fin N)) : QubitOperator N :=
  ∑ i : Fin N, if S = {i} then Z i else 0

private theorem phaseTerms_singleton {N : ℕ} (i : Fin N) : phaseTerms N {i} = Z i := by
  classical
  simp [phaseTerms, Finset.singleton_inj]

private theorem phaseTerms_of_non_singleton {N : ℕ} {S : Finset (Fin N)}
    (hS : ∀ i : Fin N, S ≠ {i}) : phaseTerms N S = 0 := by
  classical
  simp [phaseTerms, hS]

private theorem sum_phaseTerms (N : ℕ) : (∑ S, phaseTerms N S) = ∑ i : Fin N, Z i := by
  classical
  unfold phaseTerms
  rw [Finset.sum_comm]
  simp

private noncomputable def phaseStage (N : ℕ) : PulseStage N 2 2 where
  terms := phaseTerms N
  supported := by
    classical
    intro S
    by_cases hS : ∃ i : Fin N, S = {i}
    · obtain ⟨i, rfl⟩ := hS
      rw [phaseTerms_singleton]
      exact Z_actsOn i
    · rw [phaseTerms_of_non_singleton (not_exists.mp hS)]
      exact qubit_actsOn_zero S
  fewBody := by
    intro S hS
    apply phaseTerms_of_non_singleton
    intro i hi
    subst S
    simp at hS
  localBound := by
    classical
    intro i
    rw [Fintype.sum_eq_single ({i} : Finset (Fin N))]
    · simp [phaseTerms_singleton, norm_Z]
    · intro S hS
      by_cases h : ∃ j : Fin N, S = {j}
      · obtain ⟨j, rfl⟩ := h
        have hij : i ≠ j := by
          intro hij
          subst j
          exact hS rfl
        simp [hij]
      · rw [phaseTerms_of_non_singleton (not_exists.mp h)]
        simp
  hermitian := by
    rw [sum_phaseTerms]
    change star (∑ i : Fin N, Z i) = _
    rw [star_sum]
    exact Finset.sum_congr rfl (fun i _ => (Z_isHermitian i).star_eq)

private theorem phaseStage_hamiltonian (N : ℕ) : (phaseStage N).hamiltonian = ∑ i : Fin N, Z i :=
  sum_phaseTerms N

private theorem hermitian_of_skew {N : ℕ} {A : QubitOperator N}
    (hA : A ∈ skewAdjoint (QubitOperator N)) : (Complex.I • A).IsHermitian := by
  change star (Complex.I • A) = _
  rw [star_smul, skewAdjoint.mem_iff.mp hA]
  simp

private noncomputable def wordStage {N : ℕ} (A : QubitOperator N) (hA : IsLocalSkewPulse A) :
    PulseStage N 2 2 := by
  classical
  let S := Classical.choose hA.2.2
  have hS : S.card ≤ 2 ∧ ActsOn S A := Classical.choose_spec hA.2.2
  let K : QubitOperator N := Complex.I • A
  let terms (X : Finset (Fin N)) : QubitOperator N := if X = S then K else 0
  have hSum : (∑ X, terms X) = K := by simp [terms]
  refine ⟨terms, ?_, ?_, ?_, hSum.symm ▸ hermitian_of_skew hA.1⟩
  · intro X
    by_cases h : X = S
    · subst X
      simpa only [terms, ite_true] using actsOn_smul hS.2 Complex.I
    · simpa only [terms, ite_eq_right h] using qubit_actsOn_zero X
  · intro X hX
    have h : X ≠ S := by
      intro h
      subst X
      exact (not_lt_of_ge hS.1) hX
    exact ite_eq_right h
  · intro i
    rw [Fintype.sum_eq_single S]
    · have hK : ‖K‖ = 1 := by rw [norm_smul, Complex.norm_I, hA.2.1, one_mul]
      change (if i ∈ S then ‖terms S‖ else 0) ≤ 1
      simp only [terms, ite_true, hK]
      split <;> norm_num
    · intro X hX
      simp [terms, hX]

private theorem wordStage_hamiltonian {N : ℕ} (A : QubitOperator N) (hA : IsLocalSkewPulse A) :
    (wordStage A hA).hamiltonian = Complex.I • A := by
  classical
  simp [PulseStage.hamiltonian, wordStage]

private noncomputable def wordPulse {N : ℕ} (ε : ℝ) (hε : 0 < ε)
    (A : QubitOperator N) (hA : IsLocalSkewPulse A) : ScheduledPulse N 2 2 where
  stage := wordStage A hA
  angle := ε
  duration := (3 / 2) * ε
  duration_pos := by positivity
  angle_bound := by rw [abs_of_pos hε]

private theorem wordPulse_rotation {N : ℕ} (ε : ℝ) (hε : 0 < ε)
    (A : QubitOperator N) (hA : IsLocalSkewPulse A) :
    (wordPulse ε hε A hA).rotation = (exponentialUnit A ε : QubitOperator N) := by
  change NormedSpace.exp (ε • ((-Complex.I) • (wordStage A hA).hamiltonian)) = _
  rw [wordStage_hamiltonian, smul_smul]
  simp [exponentialUnit, Complex.I_mul_I]

private noncomputable def wordSchedule {N : ℕ} (ε : ℝ) (hε : 0 < ε) :
    (pulses : List (QubitOperator N)) → (∀ A ∈ pulses, IsLocalSkewPulse A) →
      List (ScheduledPulse N 2 2)
  | [], _ => []
  | A :: rest, h => wordPulse ε hε A (h A List.mem_cons_self) ::
      wordSchedule ε hε rest (fun M hM => h M (List.mem_cons_of_mem A hM))

private theorem wordSchedule_duration {N : ℕ} (ε : ℝ) (hε : 0 < ε)
    (pulses : List (QubitOperator N)) (h : ∀ A ∈ pulses, IsLocalSkewPulse A) :
    ((wordSchedule ε hε pulses h).map ScheduledPulse.duration).sum = (pulses.length : ℝ) * ((3 / 2) * ε) := by
  induction pulses with
  | nil => simp [wordSchedule]
  | cons A rest ih =>
      simp [wordSchedule, wordPulse, ih]
      ring

private theorem wordSchedule_endpoint {N : ℕ} (ε : ℝ) (hε : 0 < ε)
    (pulses : List (QubitOperator N)) (h : ∀ A ∈ pulses, IsLocalSkewPulse A) :
    pulseEndpoint (wordSchedule ε hε pulses h) = (evaluatePulses ε pulses.reverse : QubitOperator N) := by
  induction pulses with
  | nil => simp [wordSchedule, pulseEndpoint, evaluatePulses]
  | cons A rest ih =>
      rw [wordSchedule, pulseEndpoint, ih, wordPulse_rotation, List.reverse_cons, evaluatePulses_append]
      simp [evaluatePulses]

/-- A phase pulse takes three quarters of the period, leaving the remaining time for the word. -/
private noncomputable def phasePulse (N : ℕ) (T : ℝ) (hT : 0 < T) : ScheduledPulse N 2 2 where
  stage := phaseStage N
  angle := T / 2
  duration := 3 * T / 4
  duration_pos := by positivity
  angle_bound := by rw [abs_of_pos (by positivity : 0 < T / 2)]; ring_nf; rfl

private theorem phasePulse_rotation {N : ℕ} (hN : 0 < N)
    (hT : 0 < 2 * Real.pi / (N : ℝ)) :
    (phasePulse N (2 * Real.pi / (N : ℝ)) hT).rotation = Matrix.diagonal (OnSitePhase.phases N) := by
  rw [OnSitePhase.diagonal_eq_exp N hN]
  change NormedSpace.exp ((2 * Real.pi / (N : ℝ) / 2) •
    ((-Complex.I) • (phaseStage N).hamiltonian)) = _
  rw [phaseStage_hamiltonian]
  have hAngle : 2 * Real.pi / (N : ℝ) / 2 = Real.pi / (N : ℝ) := by ring
  rw [hAngle]
  change NormedSpace.exp ((↑(Real.pi / (N : ℝ)) : ℂ) • ((-Complex.I) • ∑ i : Fin N, Z i)) = _
  rw [smul_smul, mul_comm (↑(Real.pi / (N : ℝ)) : ℂ)]

private theorem eventually_wordSchedule_budget {N : ℕ} (T : ℝ) (hT : 0 < T)
    (pulses : List (QubitOperator N)) (h : ∀ A ∈ pulses, IsLocalSkewPulse A) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ hε : 0 < ε,
      ((phasePulse N T hT :: wordSchedule ε hε pulses h).map ScheduledPulse.duration).sum ≤ T := by
  let m := (pulses.length : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hden : 0 < 6 * (m + 1) := by positivity
  have hδ : 0 < T / (6 * (m + 1)) := div_pos hT hden
  have hClose : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < T / (6 * (m + 1)) :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0), hClose] with ε hε hSmall
  refine ⟨hε, ?_⟩
  rw [List.map_cons, List.sum_cons, wordSchedule_duration]
  change 3 * T / 4 + m * (3 / 2 * ε) ≤ T
  have hSmallMul := (lt_div_iff₀ hden).mp hSmall
  change 0 < ε at hε
  nlinarith

private theorem resonantTangentDrive_of_phase {N : ℕ} {T : ℝ} (hN : 0 < N)
    (phases : Bits N → ℂ) (p : ℕ → Bits N) (V : ℕ → QubitOperator N)
    (h0 : p 0 = fun _ => 0) (h1 : p N = fun _ => 1)
    (hPhase : phases (p 0) = phases (p N)) (hPhaseNeZero : phases (p N) ≠ 0)
    (hVCol : ∀ j < N, ∀ a, V j a (p (j + 1)) = if a = p j then 1 else 0)
    (hVRow : ∀ j < N, ∀ a, V j (p j) a = if a = p (j + 1) then 1 else 0)
    (hVSupport : ∀ j : Fin N, ActsOn {j} (V j.val))
    (hVNorm : ∀ j < N, ‖V j‖ ≤ 1)
    (hEdge : ∀ j < N, 4 / (N : ℝ) ≤ ((star (Matrix.diagonal phases) * V j *
      Matrix.diagonal phases - V j) (p j) (p (j + 1))).im)
    (hRealized : ∀ pulses : List (QubitOperator N), (∀ A ∈ pulses, IsLocalSkewPulse A) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (drive : LocalDrive N 2 2 T 1) (U : ℝ → QubitOperator N),
        IsPropagator (totalHamiltonian drive.terms) U T ∧
          U T = (evaluatePulses ε pulses : QubitOperator N) * Matrix.diagonal phases) :
    Nonempty (ResonantTangentDrive N T) := by
  classical
  obtain ⟨order, pulses, A, _, hPulses, hExpansion, w, hw, hA⟩ :=
    exists_complement_chainPulses hN
  let D := Matrix.diagonal phases
  let W (ε : ℝ) : QubitOperator N := evaluatePulses ε pulses
  have hSubset : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := by
    apply nhdsWithin_mono
    intro ε hε
    exact Set.mem_compl_singleton_iff.mpr (ne_of_gt hε)
  obtain ⟨c, hc, hcLim⟩ := hExpansion.coefficient
  let B := A * D
  let E (ε : ℝ) := (c ε - A) * D
  let U (ε : ℝ) := W ε * D
  let γ := w (p 0) * phases (p N)
  have hComplement : ∀ a : Bits N, (fun j => bitFlip (a j)) = p N ↔ a = p 0 := by
    intro a
    rw [h0, h1]
    constructor
    · intro h
      funext j
      have hj := congrFun h j
      simpa only [bitFlip_bitFlip, show bitFlip 1 = 0 from rfl] using congrArg bitFlip hj
    · rintro rfl
      rfl
  have hComplementZero : (fun j => bitFlip (p 0 j)) = p N :=
    (hComplement (p 0)).2 rfl
  refine ⟨{
    smallParameter := 𝓝[>] (0 : ℝ)
    nontrivial := inferInstance
    endpoint := U
    error := E
    tangent := B
    phases := phases
    parameterPower := fun ε => ↑(ε ^ order : ℝ)
    tangentEntry := γ
    tangentEntry_ne_zero := mul_ne_zero (hw (p 0)) hPhaseNeZero
    spinFlip := V
    path := p
    endpoint_limit := ?_
    error_limit := ?_
    endpoint_factorization := ?_
    polarized_phase_resonance := hPhase
    tangent_column := ?_
    tangent_row := ?_
    spin_flip_column := hVCol
    spin_flip_row := hVRow
    spin_flip_support := hVSupport
    spin_flip_norm := hVNorm
    diagonal_edge_increment := hEdge
    realized_by_local_drive := hRealized pulses hPulses
  }⟩
  · simpa only [U, W, D, one_mul] using (hExpansion.forward.mono_left hSubset).mul_const D
  · simpa only [E, sub_self, zero_mul] using ((hcLim.mono_left hSubset).sub_const A).mul_const D
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with ε hε
    refine ⟨Complex.ofReal_ne_zero.mpr (pow_ne_zero order (ne_of_gt hε)), ?_⟩
    have hEq : W ε = 1 + (ε ^ order) • c ε := by
      rw [← hc ε]
      change W ε = 1 + (W ε - 1)
      abel
    have hSum : B + E ε = c ε * D := by
      dsimp [B, E]
      rw [sub_mul]
      abel
    rw [hSum, ← smul_mul_assoc]
    change W ε * D = D + ((ε ^ order : ℝ) • c ε) * D
    rw [hEq, add_mul, one_mul]
  · intro a
    change (A * Matrix.diagonal phases) a (p N) = _
    rw [Matrix.mul_diagonal, hA]
    simp only [hComplement]
    split
    · rename_i ha
      rw [ha]
    · exact zero_mul _
  · intro a
    change (A * Matrix.diagonal phases) (p 0) a = _
    rw [Matrix.mul_diagonal, hA]
    simp only [hComplementZero, eq_comm (a := p N) (b := a)]
    split
    · rename_i ha
      rw [ha]
    · exact zero_mul _

/-- The on-site phase followed by the Pauli word yields the resonant tangent family. -/
theorem resonantTangentDriveFamily : ResonantTangentDriveFamily := by
  intro N hFour
  have hN : 0 < N := by omega
  let T := 2 * Real.pi / (N : ℝ)
  have hT : 0 < T := by dsimp [T]; positivity
  have hRealized (pulses : List (QubitOperator N)) (hPulses : ∀ A ∈ pulses, IsLocalSkewPulse A) :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (drive : LocalDrive N 2 2 T 1) (U : ℝ → QubitOperator N),
        IsPropagator (totalHamiltonian drive.terms) U T ∧
          U T = (evaluatePulses ε pulses : QubitOperator N) * Matrix.diagonal (OnSitePhase.phases N) := by
    have hReverse : ∀ A ∈ pulses.reverse, IsLocalSkewPulse A :=
      fun A hA => hPulses A (List.mem_reverse.mp hA)
    filter_upwards [eventually_wordSchedule_budget T hT pulses.reverse hReverse] with ε hBudget
    obtain ⟨hε, hBudget⟩ := hBudget
    obtain ⟨drive, U, hProp, hEnd⟩ :=
      realizePulseSchedule (phasePulse N T hT :: wordSchedule ε hε pulses.reverse hReverse) hT hBudget
    refine ⟨drive, U, hProp, ?_⟩
    rw [hEnd, pulseEndpoint, wordSchedule_endpoint, List.reverse_reverse, phasePulse_rotation hN]
  exact resonantTangentDrive_of_phase hN (OnSitePhase.phases N) (OnSitePhase.path N)
    (OnSitePhase.spinFlip N) (OnSitePhase.path_zero N) (OnSitePhase.path_end N)
    (OnSitePhase.polarized_phase_resonance N hN) (Complex.exp_ne_zero _)
    (OnSitePhase.spin_flip_column N) (OnSitePhase.spin_flip_row N) (OnSitePhase.spin_flip_support N)
    (OnSitePhase.spin_flip_norm N) (OnSitePhase.diagonal_edge_increment N hFour) hRealized

#print axioms resonantTangentDriveFamily

end PC005156

end

section

/-- Qubits with two-body interactions have no uniform sublinear frequency threshold. -/
theorem no_uniform_sublinear_threshold_qubits_two_body :
    ¬ PC005156.UniformSublinearThreshold 2 2 :=
  PC005156.negativeTarget_of_resonantTangentDrives PC005156.resonantTangentDriveFamily

theorem no_uniform_sublinear_threshold_all_dimensions :
    ¬ ∀ (d k : ℕ), 0 < d → PC005156.UniformSublinearThreshold d k :=
  PC005156.universalNegativeTarget_of_negativeTarget no_uniform_sublinear_threshold_qubits_two_body

#print axioms no_uniform_sublinear_threshold_qubits_two_body
#print axioms no_uniform_sublinear_threshold_all_dimensions

end
