module

public import ChallengeDefinitions

@[expose] public section

namespace PC005156

/-- A refutation at the fixed dimensions `d = 2` and `k = 2`. -/
def NegativeTarget : Prop := ¬ UniformSublinearThreshold 2 2

/-- The negation of the universally quantified registered assertion. -/
def UniversalNegativeTarget : Prop := ¬ ∀ (d k : ℕ), 0 < d → UniformSublinearThreshold d k

theorem universalNegativeTarget_of_negativeTarget (h : NegativeTarget) :
    UniversalNegativeTarget := by
  intro hPositive
  exact h (hPositive 2 2 (by decide))

#print axioms universalNegativeTarget_of_negativeTarget

end PC005156
