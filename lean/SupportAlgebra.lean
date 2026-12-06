module

public import SupportWitness

public section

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
  rw [hL a b, hL c e, ite_eq_left hab, ite_eq_left hce, hl, hr]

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
