import MettapediaFourColor.SphericalTriangleCuts

/-!+# Clique separators of spherical triangulations are triangles

Connectedness rules out an empty seam. Every shore contains an exclusive
vertex and its two distinct neighbours. The induced planar shores therefore
have at least three vertices. Their Euler inequalities and exact duplicated
clique counts exclude seams of size one or two.
-/

namespace FourColor.SphericalCliqueSeparators

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence
open CliqueSeparatorColouring CliqueShoreGeometry SphericalTriangleCuts
open SphericalTriangulationBounds

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem exclusive_left {left right : Finset V}
    (split : Split G Finset.univ left right) : ∃ v, v ∈ left ∧ v ∉ right := by
  have absent : ∃ v, v ∉ right := by
    by_contra none
    push Not at none
    have eq : right = Finset.univ := Finset.eq_univ_of_forall none
    simpa only [eq,lt_self_iff_false] using split.right_strict
  obtain ⟨v,hv⟩ := absent
  have covered : v ∈ left ∨ v ∈ right := by
    rw [← Finset.mem_union,split.cover]
    exact Finset.mem_univ v
  exact ⟨v,covered.resolve_right hv,hv⟩

theorem neighbour_stays {left right : Finset V}
    (split : Split G Finset.univ left right) {u v : V}
    (ul : u ∈ left) (ur : u ∉ right) (edge : G.Adj u v) : v ∈ left := by
  by_contra vl
  have covered : v ∈ left ∨ v ∈ right := by
    rw [← Finset.mem_union,split.cover]
    exact Finset.mem_univ v
  exact split.edges ul ur (covered.resolve_left vl) vl edge

theorem boundary_nonempty {left right : Finset V}
    (split : Split G Finset.univ left right) (connected : G.Connected) :
    (left ∩ right).Nonempty := by
  by_contra empty
  have apart {v : V} (hl : v ∈ left) : v ∉ right := by
    intro hr
    exact empty ⟨v,Finset.mem_inter.mpr ⟨hl,hr⟩⟩
  have stays {u v : V} (walk : G.Walk u v) (hl : u ∈ left) : v ∈ left := by
    induction walk with
    | nil => exact hl
    | cons edge _ ih => exact ih (neighbour_stays G split hl (apart hl) edge)
  obtain ⟨u,ul,_⟩ := exclusive_left G split
  obtain ⟨v,_,vl⟩ := exclusive_left G (reverse_split G split)
  obtain ⟨walk⟩ := connected u v
  exact vl (stays walk ul)

theorem shore_size {left right : Finset V}
    (split : Split G Finset.univ left right) (neighbours : TwoNeighbours G) :
    3 ≤ left.card := by
  obtain ⟨v,vl,vr⟩ := exclusive_left G split
  obtain ⟨a,b,va,vb,ab⟩ := neighbours v
  have al := neighbour_stays G split vl vr va
  have bl := neighbour_stays G split vl vr vb
  have subset : ({v,a,b} : Finset V) ⊆ left := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have three : ({v,a,b} : Finset V).card = 3 :=
    Finset.card_triple_eq_three_iff.mpr ⟨va.ne,vb.ne,ab⟩
  rw [← three]
  exact Finset.card_le_card subset

theorem shore_dart {left right : Finset V}
    (split : Split G Finset.univ left right) (neighbours : TwoNeighbours G) :
    Nonempty (G.induce (left : Set V)).Dart := by
  obtain ⟨v,vl,vr⟩ := exclusive_left G split
  obtain ⟨a,_,va,_,_⟩ := neighbours v
  exact ⟨⟨(⟨v,vl⟩,⟨a,neighbour_stays G split vl vr va⟩),va⟩⟩

/-- Intrinsic separators have exactly the triangular interface required by
the native cut operation. No separator classification is supplied. -/
theorem triangle (rotation : SimpleGraphDartRotation.Data G)
    (sphere : SphericalSixStarSupply.Sphere G rotation)
    {left right : Finset V} (split : Split G Finset.univ left right) :
    (left ∩ right).card = 3 := by
  have boundary := boundary_nonempty G split sphere.connected
  have connections := connected_shores G split sphere.connected boundary
  have neighbours := two_neighbours G rotation sphere
  let outerL := Classical.choice (shore_dart G split neighbours)
  let outerR := Classical.choice (shore_dart G (reverse_split G split) neighbours)
  let ldata := InducedSphericalRotation.data G rotation left outerL
  let rdata := InducedSphericalRotation.data G rotation right outerR
  have lc := InducedSphericalRotation.cyclic G rotation left sphere outerL
  have rc := InducedSphericalRotation.cyclic G rotation right sphere outerR
  have le := InducedSphericalRotation.euler G rotation left sphere outerL connections.1
  have re := InducedSphericalRotation.euler G rotation right sphere outerR connections.2
  have lcount := doubled_euler (G.induce (left : Set V)) ldata le
  have rcount := doubled_euler (G.induce (right : Set V)) rdata re
  have original := doubled_euler G rotation sphere.euler
  have lsize : 3 ≤ Fintype.card ↥(left : Set V) := by
    simpa using shore_size G split neighbours
  have rsize : 3 ≤ Fintype.card ↥(right : Set V) := by
    simpa using shore_size G (reverse_split G split) neighbours
  have lbound := faces_le_darts_of_connected _ ldata lc connections.1 lsize
  have rbound := faces_le_darts_of_connected _ rdata rc connections.2 rsize
  have dartSum := InducedDartCounting.split_count G split
  rw [InducedDartCounting.clique_darts G split.clique] at dartSum
  have vertexSum := Finset.card_union_add_card_inter left right
  rw [split.cover,Finset.card_univ] at vertexSum
  have faces := EulerianSphere.dart_count rotation.toRotationSystem
    (EulerianSphere.ofSimple rotation sphere)
  have native : Fintype.card rotation.toRotationSystem.D = Fintype.card G.Dart :=
    Fintype.card_congr (Equiv.refl _)
  rw [native] at faces
  have leftCard : Fintype.card (↥(left : Set V)) = Fintype.card ↥left :=
    Fintype.card_congr (Equiv.refl _)
  have rightCard : Fintype.card (↥(right : Set V)) = Fintype.card ↥right :=
    Fintype.card_congr (Equiv.refl _)
  rw [leftCard,Fintype.card_coe] at lcount
  rw [rightCard,Fintype.card_coe] at rcount
  dsimp only [ldata,rdata] at lcount rcount lbound rbound
  have possible : (left ∩ right).card = 1 ∨ (left ∩ right).card = 2 ∨
      (left ∩ right).card = 3 := by
    have positive := Finset.card_pos.mpr boundary
    have upper := split.small
    omega
  rcases possible with one | two | three
  · rw [one] at dartSum vertexSum
    omega
  · rw [two] at dartSum vertexSum
    omega
  · exact three

end
end FourColor.SphericalCliqueSeparators
