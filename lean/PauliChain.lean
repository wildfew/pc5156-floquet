import SingleSitePauli
import TangentWord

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
