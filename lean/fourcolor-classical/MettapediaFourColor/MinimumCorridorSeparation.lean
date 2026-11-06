import MettapediaFourColor.MinimumCorridorGeometry

/-!
# Ambient encounters are localized near the marked core

If an ambient shortcut joins different unmarked corridors, each endpoint
lies within the shortcut length of a terminal or branching vertex, measured
in the actual supplied tree. Thus a fixed-width collar cannot connect two
different long corridors far from that core.
-/
namespace FourColor.MinimumCorridorSeparation
open SimpleGraph TerminalTreeSupply MinimumRegionCore MinimumCorridorGeometry
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) (terminals : Finset V) (R : Supplied G terminals)

/-- The first marked vertex along a path is no farther away than any
ambient bypass of that path. Both the vertex and its path are supplied. -/
theorem first_marked_near (two : 2 ≤ terminals.card)
    {x y : ↥R.vertices} (p : R.graph.Walk x y) (path : p.IsPath)
    (xy : x ≠ y)
    (outside : x ∉ marked R.graph (MinimumRegionGeometry.regionTerminals G terminals R))
    (touches : ∃ z ∈ p.support,
      z ∈ marked R.graph (MinimumRegionGeometry.regionTerminals G terminals R)) :
    ∃ z ∈ marked R.graph (MinimumRegionGeometry.regionTerminals G terminals R),
      R.graph.dist x z ≤ G.dist x.val y.val := by
  let J := marked R.graph (MinimumRegionGeometry.regionTerminals G terminals R)
  have existsIndex : ∃ i : ℕ, i ≤ p.length ∧ p.getVert i ∈ J := by
    obtain ⟨z,member,marked⟩ := touches
    obtain ⟨i,same,bound⟩ := Walk.mem_support_iff_exists_getVert.mp member
    exact ⟨i,bound,same ▸ marked⟩
  let i := Nat.find existsIndex
  have bound : i ≤ p.length := (Nat.find_spec existsIndex).1
  have marked : p.getVert i ∈ J := (Nat.find_spec existsIndex).2
  have different : x ≠ p.getVert i := fun same => outside (same ▸ marked)
  have unmarked : ∀ v ∈ (p.take i).support, v ≠ x → v ≠ p.getVert i → v ∉ J := by
    intro v member _ last isMarked
    obtain ⟨j,same,below⟩ := Walk.mem_support_iff_exists_getVert.mp member
    have ji : j ≤ i := by simpa only [Walk.take_length,Nat.min_eq_left bound] using below
    have original : p.getVert j = v := by
      simpa only [Walk.take_getVert,Nat.min_eq_right ji] using same
    have strict : j < i := by
      by_contra high
      have equal : j = i := by omega
      exact last (equal ▸ original.symm)
    exact Nat.find_min existsIndex strict ⟨ji.trans bound,original ▸ isMarked⟩
  have path' : ((p.take i).append (p.drop i)).IsPath := by simpa using path
  let inclusion : R.graph →g G := ⟨Subtype.val,fun edge => R.included edge⟩
  obtain ⟨q,shortest⟩ := (p.map inclusion).reachable.exists_walk_length_eq_dist
  have length := prefix_length G terminals R (p.take i) (p.drop i) path' different xy
    (fun v member vx va => MinimumRegionGeometry.regular G terminals R two v
      (unmarked v member vx va))
    (fun v member vx va ht => unmarked v member vx va
      (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩))) q
  rw [shortest] at length
  exact ⟨p.getVert i,marked,(R.graph.dist_le (p.take i)).trans length⟩

/-- If no marked vertex is nearby in the tree, an ambiently nearby region
vertex lies in the same unmarked corridor. -/
theorem same_corridor_of_far_core (two : 2 ≤ terminals.card)
    (x y : ↥R.vertices)
    (outsideX : x ∉ marked R.graph (MinimumRegionGeometry.regionTerminals G terminals R))
    (outsideY : y ∉ marked R.graph (MinimumRegionGeometry.regionTerminals G terminals R))
    (far : ∀ z ∈ marked R.graph (MinimumRegionGeometry.regionTerminals G terminals R),
      G.dist x.val y.val < R.graph.dist x z) :
    (R.graph.induce ((marked R.graph
      (MinimumRegionGeometry.regionTerminals G terminals R) : Set ↥R.vertices)ᶜ)).Reachable
      ⟨x,outsideX⟩ ⟨y,outsideY⟩ := by
  by_cases same : x = y
  · subst y
    exact .refl _
  obtain ⟨p,path,_⟩ := R.tree.existsUnique_path x y
  have avoids : ∀ v ∈ p.support,
      v ∉ marked R.graph (MinimumRegionGeometry.regionTerminals G terminals R) := by
    intro v hv marked
    obtain ⟨z,hz,near⟩ := first_marked_near G terminals R two p path same outsideX ⟨v,hv,marked⟩
    exact (Nat.not_lt_of_ge near) (far z hz)
  exact (p.induce _ avoids).reachable

/-- Distinct corridors can meet within radius r only near a marked
terminal or junction, measured along the original tree. -/
theorem shared_collar_near (two : 2 ≤ terminals.card) (connected : G.Connected)
    (x y : ↥R.vertices)
    (outsideX : x ∉ marked R.graph (MinimumRegionGeometry.regionTerminals G terminals R))
    (outsideY : y ∉ marked R.graph (MinimumRegionGeometry.regionTerminals G terminals R))
    (apart : ¬(R.graph.induce ((marked R.graph
      (MinimumRegionGeometry.regionTerminals G terminals R) : Set ↥R.vertices)ᶜ)).Reachable
        ⟨x,outsideX⟩ ⟨y,outsideY⟩)
    (w : V) (r : ℕ) (nearX : G.dist x.val w ≤ r) (nearY : G.dist w y.val ≤ r) :
    (∃ z ∈ marked R.graph (MinimumRegionGeometry.regionTerminals G terminals R),
      R.graph.dist x z ≤ 2*r) ∧
    (∃ z ∈ marked R.graph (MinimumRegionGeometry.regionTerminals G terminals R),
      R.graph.dist y z ≤ 2*r) := by
  have near : G.dist x.val y.val ≤ 2*r := by
    have triangle := connected.dist_triangle (u := x.val) (v := w) (w := y.val)
    omega
  constructor
  · by_contra missing
    apply apart
    apply same_corridor_of_far_core G terminals R two x y outsideX outsideY
    intro z hz
    have distant : ¬R.graph.dist x z ≤ 2*r := fun h => missing ⟨z,hz,h⟩
    omega
  · by_contra missing
    apply apart
    apply Reachable.symm
    apply same_corridor_of_far_core G terminals R two y x outsideY outsideX
    intro z hz
    have distant : ¬R.graph.dist y z ≤ 2*r := fun h => missing ⟨z,hz,h⟩
    have symm : G.dist y.val x.val = G.dist x.val y.val := G.dist_comm
    omega

end
end FourColor.MinimumCorridorSeparation
