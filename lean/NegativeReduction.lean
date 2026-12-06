module

public import NegativeTarget
import Mathlib.Tactic.FieldSimp

@[expose] public section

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
