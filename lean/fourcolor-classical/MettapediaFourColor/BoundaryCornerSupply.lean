import MettapediaFourColor.BoundaryCornerExchange
import MettapediaFourColor.RotationStarArc
import MettapediaFourColor.EulerianDartGeometry

/-!
# Geometry supplies an exterior corner and a small recolouring

A proper connected region with at least two vertices in a triangular
rotation has an exterior vertex adjacent to two region vertices. With
maximum degree six and a proper exterior three-colouring, that corner
admits a recolouring after at most two independent exterior releases.

The complete interior witness and a decreasing core elimination are not
consequences of this exterior supply theorem.
-/
namespace FourColor.BoundaryCornerSupply
open SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} (G : SimpleGraph V)

private theorem crossing_walk (region : Finset V) {a b : V}
    (p : G.Walk a b) (ha : a ∈ region) (hb : b ∉ region) :
    ∃ u ∈ region, ∃ v ∉ region, G.Adj u v := by
  classical
  induction p with
  | nil => exact (hb ha).elim
  | @cons a z b edge tail ih =>
    by_cases hz : z ∈ region
    · exact ih hz hb
    · exact ⟨a,ha,z,hz,edge⟩

variable [G.LocallyFinite]

/-- A literal directed triangular corner is supplied before selecting any
colours or releases. No simple boundary walk is assumed. -/
theorem supplied_corner [Finite V] (rotation : Data G) (connected : G.Connected)
    (tri : Triangular rotation) (cyclic : rotation.IsVertexwiseCyclic)
    (region : Finset V) (inside : (G.induce (region : Set V)).Connected)
    (two : 2 ≤ region.card) (outside : ∃ v, v ∉ region) :
    ∃ u ∈ region, ∃ w ∈ region, ∃ v ∉ region,
      Corner rotation u w v ∧ G.Adj w v := by
  classical
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (show 1 < region.card by omega)
  obtain ⟨z,hz⟩ := outside
  obtain ⟨p⟩ := connected.preconnected a z
  obtain ⟨u,hu,v,hv,uv⟩ := crossing_walk G region p ha hz
  have : Nontrivial ↥(region : Set V) :=
    ⟨⟨⟨a,ha⟩,⟨b,hb⟩,fun eq => ab (congrArg Subtype.val eq)⟩⟩
  obtain ⟨other,different⟩ := exists_ne (⟨u,hu⟩ : ↥(region : Set V))
  obtain ⟨w,uw⟩ := (inside.preconnected ⟨u,hu⟩ other).nonempty_neighborSet_left
    different.symm
  let base : G.Dart := ⟨(u,w.val),uw⟩
  obtain ⟨n,_,last⟩ := FacialStarCompletion.covers rotation cyclic base
    (⟨(u,v),uv⟩ : G.Dart) rfl
  have first : RotationStarArc.point rotation base 0 ∈ region := w.property
  have finish : RotationStarArc.point rotation base n = v :=
    congrArg (fun d : G.Dart => d.snd) last
  have transition : ∀ k : ℕ, RotationStarArc.point rotation base k ∉ region →
      ∃ j < k, RotationStarArc.point rotation base j ∈ region ∧
        RotationStarArc.point rotation base (j+1) ∉ region := by
    intro k
    induction k with
    | zero => intro absent; exact (absent first).elim
    | succ k ih =>
      intro absent
      by_cases prior : RotationStarArc.point rotation base k ∈ region
      · exact ⟨k,by omega,prior,absent⟩
      · obtain ⟨j,lower,live,dead⟩ := ih prior
        exact ⟨j,by omega,live,dead⟩
  obtain ⟨j,_,live,dead⟩ := transition n (finish ▸ hv)
  exact ⟨u,hu,RotationStarArc.point rotation base j,live,
    RotationStarArc.point rotation base (j+1),dead,
    RotationStarArc.corner rotation base j,RotationStarArc.consecutive rotation tri base j⟩

theorem outside_neighbours_bound (region : Set V) (v a b : V)
    (first : G.Adj v a) (second : G.Adj v b)
    (ha : a ∈ region) (hb : b ∈ region) (different : a ≠ b)
    (small : G.degree v ≤ 6) :
    (BoundaryCornerExchange.outsideNeighbours G region v).card ≤ 4 := by
  classical
  let kept := (G.neighborFinset v).filter fun u => u ∈ region
  have subset : ({a,b} : Finset V) ⊆ kept := by
    intro u member
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨by simpa using first,ha⟩
    · exact Finset.mem_filter.mpr ⟨by simpa using second,hb⟩
  have lower := Finset.card_le_card subset
  have partition := (G.neighborFinset v).card_filter_add_card_filter_not
    (fun u => u ∈ region)
  have pair : ({a,b} : Finset V).card = 2 := by simp [different]
  change kept.card + (BoundaryCornerExchange.outsideNeighbours G region v).card =
    G.degree v at partition
  omega

theorem spherical_corner [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (rotation : Data G)
    (sphere : SphericalSixStarSupply.Sphere G rotation)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (region : Finset V) (inside : (G.induce (region : Set V)).Connected)
    (two : 2 ≤ region.card) (outside : ∃ v, v ∉ region)
    (c : V → Fin 3)
    (proper : ∀ x ∉ region, ∀ y ∉ region, G.Adj x y → c x ≠ c y) :
    ∃ v ∉ region, ∃ a : Fin 3, a ≠ c v ∧
      (BoundaryCornerExchange.cut G (region : Set V) c v a).card ≤ 2 := by
  have triangular : Triangular rotation := by
    intro d
    exact EulerianDartGeometry.triangular rotation.toRotationSystem
      (EulerianSphere.ofSimple rotation sphere) d
  obtain ⟨u,hu,w,hw,v,hv,corner,edge⟩ :=
    supplied_corner G rotation sphere.connected triangular sphere.cyclic region inside two outside
  obtain ⟨uw,uv,_⟩ := corner
  have bound := outside_neighbours_bound G (region : Set V) v u w uv.symm edge.symm
    hu hw uw.ne (by rcases degrees v with five | six <;> omega)
  obtain ⟨a,different,small⟩ := BoundaryCornerExchange.supplied_target G
    (region : Set V) c v proper hv 2 (by omega)
  exact ⟨v,hv,a,different,small⟩

end
end FourColor.BoundaryCornerSupply
