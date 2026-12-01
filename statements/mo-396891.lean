import Mathlib

/-!
# Uncountable homogeneous rectangles in ω₂ × ω₂

Source: https://mathoverflow.net/questions/396891 (Iian Smythe, 2021-07-06; CC BY-SA).
Credit: @Toolbloxindex

Suppose that $C\subseteq\omega_2\times\omega_2$. Must there exist uncountable sets $A,B\subseteq\omega_2$ such that either $A\times B\subseteq C$ or $(A\times B)\cap C=\emptyset$?
The theorem states the affirmative proposition for every such $C$.

Conventions: ω₂ is the initial ordinal of cardinality ℵ₂, represented in Lean's `Type` by
Mathlib's `Ordinal.ToType` applied to `(Cardinal.aleph 2).ord`. All sets use Mathlib's `Set`.
Uncountability is the negation of `Set.Countable` for each of the two independently chosen sides.
The rectangle is the ordered Cartesian product `Set.prod`, and the two alternatives use
set inclusion and equality of the intersection with the empty set.

Not stated here: the source edit's consistency question with Martin's axiom and ¬CH,
the result under GCH, the proposed diagonal construction and its cardinal arithmetic,
higher-dimensional variants, the comments about other partition relations, or the answer's
claim about outer-measure-one rectangles after adding random reals.
-/

namespace OMA.S_mo_396891

/-- A carrier for ω₂, the initial ordinal of cardinality ℵ₂. -/
def OmegaTwo : Type := (Cardinal.aleph 2).ord.ToType

theorem main :
    ∀ C : Set (OmegaTwo × OmegaTwo),
      ∃ A B : Set OmegaTwo,
        (¬ A.Countable) ∧ (¬ B.Countable) ∧
          ((A ×ˢ B ⊆ C) ∨ ((A ×ˢ B) ∩ C = ∅)) := by
  sorry

end OMA.S_mo_396891
