import MettapediaFourColor.BoundaryForcedRelease
import MettapediaFourColor.MinimalTerminalRegion

/-!
# Boundary release constraints cannot bypass a long minimum connector

The exact release constraints use either one shared exterior neighbour
or two adjacent exterior neighbours. They therefore give actual walks of
length two or three between their interior endpoints. In a smallest
connected terminal region, such a walk cannot jump over a longer
replaceable connector.

The retained shores must be connected and together contain all terminals.
No assertion about arbitrary branches or successful colouring selection
is inferred without these hypotheses.
-/
namespace FourColor.BoundaryReleaseGeometry
open SimpleGraph TerminalTreeSupply
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) (terminals region : Finset V)
  (least : ∀ U : Finset V, Eligible G terminals U → region.card ≤ U.card)
  (A B : Finset V) (kept : terminals ⊆ A ∪ B) (contained : A ∪ B ⊆ region)
  (left : (G.induce (A : Set V)).Connected)
  (right : (G.induce (B : Set V)).Connected)

include least kept contained left right

/-- A shared-neighbour release constraint crosses at most one removed
connector vertex. The witness is its literal two-edge ambient walk. -/
theorem shared_neighbour_bound (a b u : V) (ha : a ∈ A) (hb : b ∈ B)
    (different : a ≠ b) (ua : G.Adj u a) (ub : G.Adj u b) :
    (region \ (A ∪ B)).card ≤ 1 := by
  let p : G.Walk a b := .cons ua.symm (.cons ub .nil)
  have bound := MinimalTerminalRegion.connector_length_bound G terminals region least
    A B kept contained left right a b ha hb different p
  have length : p.length = 2 := rfl
  rw [length] at bound
  omega

/-- A release conflict across an exterior edge crosses at most two
removed connector vertices. -/
theorem exterior_edge_bound (a b u z : V) (ha : a ∈ A) (hb : b ∈ B)
    (different : a ≠ b) (ua : G.Adj u a) (uz : G.Adj u z) (zb : G.Adj z b) :
    (region \ (A ∪ B)).card ≤ 2 := by
  let p : G.Walk a b := .cons ua.symm (.cons uz (.cons zb .nil))
  have bound := MinimalTerminalRegion.connector_length_bound G terminals region least
    A B kept contained left right a b ha hb different p
  have length : p.length = 3 := rfl
  rw [length] at bound
  omega

/-- Across a sufficiently long private connector, neither kind of
additional boundary-release constraint can occur. This controls where
joint interactions occur; it does not assert their feasibility. -/
theorem no_cross_constraint
    (long : 3 ≤ (region \ (A ∪ B)).card) (a b : V)
    (ha : a ∈ A) (hb : b ∈ B) (different : a ≠ b) :
    (¬∃ u, G.Adj u a ∧ G.Adj u b) ∧
      (¬∃ u z, G.Adj u a ∧ G.Adj u z ∧ G.Adj z b) := by
  constructor
  · rintro ⟨u,ua,ub⟩
    have bound := shared_neighbour_bound G terminals region least A B kept contained
      left right a b u ha hb different ua ub
    omega
  · rintro ⟨u,z,ua,uz,zb⟩
    have bound := exterior_edge_bound G terminals region least A B kept contained
      left right a b u z ha hb different ua uz zb
    omega

end
end FourColor.BoundaryReleaseGeometry
