module

public import ChallengeDefinitions
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public section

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
