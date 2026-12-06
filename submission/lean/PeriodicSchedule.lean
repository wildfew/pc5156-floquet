module

public import PropagatorBridge
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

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
