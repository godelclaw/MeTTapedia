import MettapediaFourColor.NativeSphericalCycleCut
import MettapediaFourColor.CyclicSmallShore

/-!
# Every three-cycle of an original five/six sphere is a face

The source cycle supplies an exact three-edge dual cut. Cyclic-five
connectivity forces one shore to be a single original face, whose actual
edge boundary is exactly the displayed source cycle.
-/
namespace FourColor.NativeTriangleFace

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24CubicSmallBoundaryCycle NativeTriangularDual

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)

local notation "R" => rotation.toRotationSystem

theorem boundary_iff (f : OrbitFace R) (d : G.Dart) :
    (R).edgeOf d ∈ orbitFaceBoundary R f ↔
      dartOrbitFace R d = f ∨ dartOrbitFace R d.symm = f := by
  constructor
  · intro member
    obtain ⟨a,inside,edge⟩ := (mem_orbitFaceBoundary_iff R f _).mp member
    have face := (mem_orbitFaceDarts_iff R f a).mp inside
    rcases (R).edge_fiber_two_cases rfl edge with same | reverse
    · exact Or.inl (same ▸ face)
    · apply Or.inr
      have result : dartOrbitFace R ((R).alpha d) = f := by
        rw [← reverse]
        exact face
      exact result
  · rintro (first | second)
    · exact first ▸ edgeOf_mem_orbitFaceBoundary_dartOrbitFace R d
    · have member := edgeOf_mem_orbitFaceBoundary_dartOrbitFace R d.symm
      have same : (R).edgeOf d.symm = (R).edgeOf d := (R).edge_alpha d
      rw [same,second] at member
      exact member

include sphere in
theorem singleton_face {v : V} (p : G.Walk v v) (side : OrbitFace R → Prop)
    (separates : ∀ d : G.Dart, ((R).edgeOf d).val ∈ p.edges ↔
      (side (dartOrbitFace R d) ∧ ¬ side (dartOrbitFace R d.symm)) ∨
      (side (dartOrbitFace R d.symm) ∧ ¬ side (dartOrbitFace R d)))
    (card : Nat.card {f // side f} = 1) :
    ∃ f : OrbitFace R, ∀ d : G.Dart,
      ((R).edgeOf d).val ∈ p.edges ↔ (R).edgeOf d ∈ orbitFaceBoundary R f := by
  have sub : Subsingleton {f // side f} := (Nat.card_eq_one_iff_unique.mp card).1
  obtain ⟨f⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card {f // side f} by
    rw [← Nat.card_eq_fintype_card,card]
    decide)
  have only (g : OrbitFace R) : side g ↔ g = f.val := by
    constructor
    · intro member
      exact congrArg Subtype.val (sub.elim (⟨g,member⟩ : {f // side f}) f)
    · rintro rfl
      exact f.property
  refine ⟨f.val,?_⟩
  intro d
  rw [separates,only,only,boundary_iff]
  have different := two rotation sphere d
  change dartOrbitFace R d ≠ dartOrbitFace R d.symm at different
  constructor
  · rintro (⟨a,_⟩ | ⟨a,_⟩)
    · exact Or.inl a
    · exact Or.inr a
  · rintro (a | a)
    · exact Or.inl ⟨a,fun b => different (a.trans b.symm)⟩
    · exact Or.inr ⟨a,fun b => different (b.trans a.symm)⟩

include sphere in
theorem three_cycle_face_of_cyclic_five (low : ∀ v, 3 ≤ G.degree v)
    (cyclic : CyclicallyFiveEdgeConnected (graph rotation sphere))
    {v : V} (p : G.Walk v v) (cycle : p.IsCycle) (length : p.length = 3) :
    ∃ f : OrbitFace R, ∀ d : G.Dart,
      ((R).edgeOf d).val ∈ p.edges ↔ (R).edgeOf d ∈ orbitFaceBoundary R f := by
  obtain ⟨side,width,separates,inside,outside⟩ :=
    NativeSphericalCycleCut.exists_cut rotation sphere low p cycle
  let H := graph rotation sphere
  let : DecidableRel H.Adj := Classical.decRel _
  have regular : H.IsRegularOfDegree 3 :=
    (data rotation sphere low).toRotationSystem_isCubic_iff.mp
      (graph_geometry rotation sphere low).spherical.cubic
  rcases CyclicSmallShore.triangle regular cyclic
      side inside outside (width.trans length) with left | right
  · exact singleton_face rotation sphere p side separates
      (by simpa only [← Nat.card_eq_fintype_card] using left)
  · apply singleton_face rotation sphere p (fun f => ¬ side f) ?_
      (by simpa only [← Nat.card_eq_fintype_card] using right)
    intro d
    rw [separates]
    tauto

include sphere in
theorem three_cycle_face (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    {v : V} (p : G.Walk v v) (cycle : p.IsCycle) (length : p.length = 3) :
    ∃ f : OrbitFace R, ∀ d : G.Dart,
      ((R).edgeOf d).val ∈ p.edges ↔ (R).edgeOf d ∈ orbitFaceBoundary R f :=
  three_cycle_face_of_cyclic_five rotation sphere (NativeFiveSixDual.low degrees)
    (NativeFiveSixDual.cyclic_five rotation sphere degrees) p cycle length

end
end FourColor.NativeTriangleFace
