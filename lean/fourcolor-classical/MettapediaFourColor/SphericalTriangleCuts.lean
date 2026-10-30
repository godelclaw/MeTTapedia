import MettapediaFourColor.InducedDartCounting
import MettapediaFourColor.SphericalTriangulationBounds

/-!
# Triangle separators produce smaller native spherical triangulations

The shores inherit their rotations from the actual ambient darts. Their
connectedness, Euler identities and triangular faces are derived. The
only duplication is the common triangle: three vertices and six darts.
-/

namespace FourColor.SphericalTriangleCuts

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open CliqueSeparatorColouring CliqueShoreGeometry SphericalTriangulationBounds

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  (rotation : SimpleGraphDartRotation.Data G)

theorem two_neighbours (sphere : SphericalSixStarSupply.Sphere G rotation) :
    TwoNeighbours G := by
  let R := rotation.toRotationSystem
  have geometry := EulerianSphere.ofSimple rotation sphere
  intro v
  obtain ⟨d,source⟩ := EulerianSphere.vertex_surjective R geometry v
  let a := (R.phi d).fst
  let b := (R.phi d).snd
  have first : a = d.snd := R.vert_rho (R.alpha d)
  have second : (R.phi (R.phi d)).fst = b := R.vert_rho (R.alpha (R.phi d))
  have last : (R.phi (R.phi d)).snd = v := by
    have eq := congrArg R.vertOf (EulerianDartGeometry.triangular R geometry d)
    change R.vertOf (R.rho (R.alpha (R.phi (R.phi d)))) = R.vertOf d at eq
    rw [R.vert_rho] at eq
    exact eq.trans source
  refine ⟨a,b,?_,?_,(R.phi d).fst_ne_snd⟩
  · change G.Adj v a
    rw [first,← source]
    exact d.adj
  · have adjacent := (R.phi (R.phi d)).adj.symm
    rwa [second,last] at adjacent

theorem shore_two_neighbours {left right : Finset V}
    (split : Split G Finset.univ left right) (triangle : (left ∩ right).card = 3)
    (neighbours : TwoNeighbours G) : TwoNeighbours (G.induce (left : Set V)) := by
  intro v
  by_cases shared : v.val ∈ right
  · have member : v.val ∈ left ∩ right := Finset.mem_inter.mpr ⟨v.2,shared⟩
    have two : ((left ∩ right).erase v.val).card = 2 := by
      rw [Finset.card_erase_of_mem member,triangle]
    obtain ⟨a,ha,b,hb,different⟩ :=
      Finset.one_lt_card_iff_nontrivial.mp (show 1 < ((left ∩ right).erase v.val).card by omega)
    have aa := Finset.mem_erase.mp ha
    have bb := Finset.mem_erase.mp hb
    refine ⟨⟨a,(Finset.mem_inter.mp aa.2).1⟩,⟨b,(Finset.mem_inter.mp bb.2).1⟩,
      ?_,?_,fun eq => different (congrArg Subtype.val eq)⟩
    · exact split.clique member aa.2 aa.1.symm
    · exact split.clique member bb.2 bb.1.symm
  · obtain ⟨a,b,ha,hb,different⟩ := neighbours v.val
    have stays (w : V) (adjacent : G.Adj v.val w) : w ∈ left := by
      by_contra outside
      have wr : w ∈ right := by
        have cover : w ∈ left ∨ w ∈ right := by
          rw [← Finset.mem_union,split.cover]
          exact Finset.mem_univ w
        exact cover.resolve_left outside
      exact split.edges v.2 shared wr outside adjacent
    exact ⟨⟨a,stays a ha⟩,⟨b,stays b hb⟩,ha,hb,
      fun eq => different (congrArg Subtype.val eq)⟩

theorem doubled_euler
    (balance : (Fintype.card V : ℤ) - Fintype.card G.edgeSet +
      Fintype.card (OrbitFace rotation.toRotationSystem) = 2) :
    2 * Fintype.card V + 2 * Fintype.card (OrbitFace rotation.toRotationSystem) =
      Fintype.card G.Dart + 4 := by
  have native := rotation.toRotationSystem.card_darts_eq_twice_card_edges
  have darts : Fintype.card rotation.toRotationSystem.D = Fintype.card G.Dart :=
    Fintype.card_congr (Equiv.refl _)
  rw [darts] at native
  omega

/-- Both induced shores have triangular faces. This follows from Euler,
the exact duplicated triangle and the lower bound of three darts per face. -/
theorem shore_spheres (sphere : SphericalSixStarSupply.Sphere G rotation)
    {left right : Finset V} (split : Split G Finset.univ left right)
    (triangle : (left ∩ right).card = 3)
    (outerL : (G.induce (left : Set V)).Dart)
    (outerR : (G.induce (right : Set V)).Dart) :
    SphericalSixStarSupply.Sphere (G.induce (left : Set V))
        (InducedSphericalRotation.data G rotation left outerL) ∧
      SphericalSixStarSupply.Sphere (G.induce (right : Set V))
        (InducedSphericalRotation.data G rotation right outerR) := by
  have boundary : (left ∩ right).Nonempty := Finset.card_pos.mp (by omega)
  have connections := connected_shores G split sphere.connected boundary
  have neighbours := two_neighbours G rotation sphere
  have nl := shore_two_neighbours G split triangle neighbours
  have nr := shore_two_neighbours G (reverse_split G split)
    (by simpa [Finset.inter_comm] using triangle) neighbours
  let ldata := InducedSphericalRotation.data G rotation left outerL
  let rdata := InducedSphericalRotation.data G rotation right outerR
  have lc := InducedSphericalRotation.cyclic G rotation left sphere outerL
  have rc := InducedSphericalRotation.cyclic G rotation right sphere outerR
  have leuler := InducedSphericalRotation.euler G rotation left sphere outerL connections.1
  have reuler := InducedSphericalRotation.euler G rotation right sphere outerR connections.2
  have lcount := doubled_euler (G.induce (left : Set V)) ldata leuler
  have rcount := doubled_euler (G.induce (right : Set V)) rdata reuler
  have original := doubled_euler G rotation sphere.euler
  have lbound := faces_le_darts (G.induce (left : Set V)) ldata lc nl
  have rbound := faces_le_darts (G.induce (right : Set V)) rdata rc nr
  have dartSum := InducedDartCounting.triangle_count G split triangle
  have vertexSum := InducedDartCounting.vertex_count G split triangle
  have faces := EulerianSphere.dart_count rotation.toRotationSystem
    (EulerianSphere.ofSimple rotation sphere)
  have native : Fintype.card rotation.toRotationSystem.D = Fintype.card G.Dart :=
    Fintype.card_congr (Equiv.refl _)
  rw [native] at faces
  simp only [ldata,rdata] at lcount rcount lbound rbound ⊢
  have leftCard : Fintype.card (↥(left : Set V)) = Fintype.card ↥left :=
    Fintype.card_congr (Equiv.refl _)
  have rightCard : Fintype.card (↥(right : Set V)) = Fintype.card ↥right :=
    Fintype.card_congr (Equiv.refl _)
  rw [leftCard] at lcount
  rw [rightCard] at rcount
  have ltight : Fintype.card (G.induce (left : Set V)).Dart =
      3 * Fintype.card (OrbitFace ldata.toRotationSystem) := by
    dsimp only [ldata]
    omega
  have rtight : Fintype.card (G.induce (right : Set V)).Dart =
      3 * Fintype.card (OrbitFace rdata.toRotationSystem) := by
    dsimp only [rdata]
    omega
  exact ⟨⟨connections.1,InducedSphericalRotation.vertexwise_of_cyclic _ ldata lc,leuler,
      triangular_of_tight _ ldata lc nl ltight⟩,
    ⟨connections.2,InducedSphericalRotation.vertexwise_of_cyclic _ rdata rc,reuler,
      triangular_of_tight _ rdata rc nr rtight⟩⟩

end
end FourColor.SphericalTriangleCuts
