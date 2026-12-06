module

public import NegativeReduction
public import SupportAlgebra
public import Witness
import Mathlib.Tactic.Ring

public section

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
    congr 1
    exact Complex.conj_ofReal T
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
