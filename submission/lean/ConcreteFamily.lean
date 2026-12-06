import ObstructionBridge
import PauliChain
import OnSitePhase
import PeriodicSchedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PC005156

open Filter PauliChain SingleSitePauli TangentWord
open scoped BigOperators Matrix.Norms.L2Operator Topology

private theorem actsOn_zero {N : ℕ} (S : Finset (Fin N)) : ActsOn S (0 : QubitOperator N) := by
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
      exact actsOn_zero S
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
    · simpa only [terms, ite_eq_right h] using actsOn_zero X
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
  change 0 < ε at hε
  refine ⟨hε, ?_⟩
  rw [List.map_cons, List.sum_cons, wordSchedule_duration]
  change 3 * T / 4 + m * (3 / 2 * ε) ≤ T
  have hSmallMul := (lt_div_iff₀ hden).mp hSmall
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
