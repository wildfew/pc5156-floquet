import SingleSitePauli
import Witness
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic.Ring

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
