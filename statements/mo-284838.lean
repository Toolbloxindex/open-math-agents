import Mathlib

/-!
# A non-special Aronszajn tree with a stationary set that is non-stationary with respect to the tree

Source: https://mathoverflow.net/questions/284838 (Jing Zhang, 2017-10-31; CC BY-SA).
Credit: @Toolbloxindex

Is there any example of a ($\omega_1$-)Aronszajn tree $T$ that is non-special and there exists a stationary subset $S\subset \omega_1$ such that $S$ is not stationary with respect to $T$?

Conventions: A set-theoretic tree has a small type of nodes with a Mathlib partial order
and well-ordered strict predecessor sets. A node's height is the Mathlib ordinal order
type of its strict predecessors. The tree has height exactly \\(\omega_1\\) when all node
heights are below \\(\omega_1\\) and every ordinal below \\(\omega_1\\) occurs. Aronszajn also
requires countable levels and countable chains, using Mathlib's `Set.Countable` and
`IsChain`. The first uncountable ordinal is `Ordinal.omega 1`. Its elements form the
subtype of ordinals strictly below it, with their inherited order. Stationarity uses
Mathlib's `IsStationary`, meaning that the set meets every closed cofinal subset there.
The restriction to `S` keeps exactly the nodes whose heights belong to `S`. Countable
unions of antichains are indexed by `ℕ` and use Mathlib's `IsAntichain` for the tree's
non-strict order. This covers finite unions by allowing empty antichains. Regression
uses strict predecessors in the whole tree and imposes no condition at minimal nodes.
Fibers are viewed as sets of nodes in the whole tree.

Not stated here: The question's background implications and its equivalent formulation
by strict inclusions of collections of non-stationary sets, and the comments' proposals
using additional set-theoretic assumptions.
-/

namespace OMA.S_mo_284838

/-- A set-theoretic tree is a partial order with well-ordered strict predecessor sets. -/
structure Tree where
  Node : Type
  order : PartialOrder Node
  predecessorsWellOrdered : letI := order
                            ∀ t : Node, IsWellOrder (Set.Iio t) (· < ·)

/-- The order on the nodes is the tree's specified partial order. -/
instance (T : Tree) : PartialOrder T.Node := T.order

/-- The first uncountable ordinal. -/
noncomputable def omegaOne : Ordinal.{0} := Ordinal.omega 1

/-- The linearly ordered type of ordinals below the first uncountable ordinal. -/
abbrev OmegaOne := Set.Iio omegaOne

/-- The height of a node is the order type of its strict predecessors. -/
noncomputable def height (T : Tree) (t : T.Node) : Ordinal.{0} :=
  letI : IsWellOrder (Set.Iio t) (· < ·) := T.predecessorsWellOrdered t
  Ordinal.type (α := Set.Iio t) (· < ·)

/-- The nodes whose height is the given ordinal. -/
def level (T : Tree) (α : Ordinal.{0}) : Set T.Node :=
  {t | height T t = α}

/-- An Aronszajn tree has height \\(\omega_1\\), countable levels and no uncountable chain. -/
def IsAronszajn (T : Tree) : Prop :=
  (∀ t : T.Node, height T t < omegaOne) ∧
  (∀ α : OmegaOne, (level T α.val).Nonempty ∧ (level T α.val).Countable) ∧
  (∀ C : Set T.Node, (IsChain (· ≤ ·) C → C.Countable))

/-- The nodes on levels indexed by the given set of countable ordinals. -/
def restrictLevels (T : Tree) (S : Set OmegaOne) : Set T.Node :=
  {t | height T t ∈ Subtype.val '' S}

/-- A set of nodes is a countable union of antichains in the tree order. -/
def IsCountableUnionOfAntichains (T : Tree) (A : Set T.Node) : Prop :=
  ∃ B : ℕ → Set T.Node, (∀ n, IsAntichain (· ≤ ·) (B n)) ∧ A = ⋃ n, B n

/-- A special tree is a countable union of antichains. -/
def IsSpecial (T : Tree) : Prop :=
  IsCountableUnionOfAntichains T Set.univ

/-- A regressive map takes each non-minimal node in its domain to a strict predecessor. -/
def IsRegressive (T : Tree) {A : Set T.Node} (f : A → T.Node) : Prop :=
  ∀ t : A, ((∃ u : T.Node, u < (t : T.Node)) → f t < (t : T.Node))

/-- Tree non-stationarity means that a regressive map on the selected levels has
fibers which are countable unions of antichains. -/
def IsNonstationaryFor (T : Tree) (S : Set OmegaOne) : Prop :=
  ∃ f : restrictLevels T S → T.Node,
    IsRegressive T f ∧
    ∀ t : T.Node, IsCountableUnionOfAntichains T (Subtype.val '' (f ⁻¹' {t}))

theorem main :
    ∃ T : Tree, IsAronszajn T ∧ ¬ IsSpecial T ∧
      (∃ S : Set OmegaOne, IsStationary S ∧ IsNonstationaryFor T S) := by
  sorry

end OMA.S_mo_284838
