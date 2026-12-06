import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.NoncommRing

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
