import ChallengeDefinitions
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Tactic.FinCases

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
