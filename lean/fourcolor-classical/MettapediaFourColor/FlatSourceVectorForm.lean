import MettapediaFourColor.FlatSourcePhase
import MettapediaFourColor.TriangularDirections

/-!
# An actual integer vector form on a flat source region

A common phase turns the six local dart indices into integer lattice
directions. Internal edges reverse exactly and every pure triangular
face has zero vector curl. Darts meeting the exterior have value zero.
-/
namespace FourColor.FlatSourceVectorForm

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation EulerianSphere
open GoertzelV24FaceOrbitIncidence GoertzelV24PlanarBondBoundaryOrder

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (inside : V → Prop)
  (flat : ∀ v, inside v → G.degree v = 6) (a : {v // inside v} → ZMod 6)

local notation "R" => rotation.toRotationSystem

def index (d : G.Dart) (member : inside d.fst) : ZMod 6 :=
  FlatStarConnection.phase R (ofSimple rotation sphere) inside
    (FlatSourceLoop.native_flat rotation inside flat) d + a ⟨d.fst,member⟩

def form (d : G.Dart) : ℤ × ℤ :=
  if both : inside d.fst ∧ inside d.snd then
    TriangularDirections.vector (index rotation sphere inside flat a d both.1) else 0

theorem internal (d : G.Dart) (first : inside d.fst) (last : inside d.snd) :
    form rotation sphere inside flat a d =
      TriangularDirections.vector (index rotation sphere inside flat a d first) := by
  have both : inside d.fst ∧ inside d.snd := ⟨first,last⟩
  simp only [form,dite_eq_left both]

variable (aligned : ∀ (d : G.Dart) (first : inside d.fst) (last : inside d.snd),
  index rotation sphere inside flat a d.symm last =
    index rotation sphere inside flat a d first + 3)

include aligned in
theorem reverse (d : G.Dart) : form rotation sphere inside flat a d.symm =
    -form rotation sphere inside flat a d := by
  by_cases both : inside d.fst ∧ inside d.snd
  · rw [internal rotation sphere inside flat a d.symm both.2 both.1,
      internal rotation sphere inside flat a d both.1 both.2,aligned,
      TriangularDirections.opposite]
  · have not_reverse : ¬(inside d.symm.fst ∧ inside d.symm.snd) := by
      intro pair
      exact both ⟨pair.2,pair.1⟩
    simp only [form,dite_eq_right both,dite_eq_right not_reverse,neg_zero]

include aligned in
theorem face_turn (d : G.Dart) (first : inside d.fst) (last : inside d.snd)
    (next : inside ((R).phi d).fst) :
    index rotation sphere inside flat a ((R).phi d) next =
      index rotation sphere inside flat a d first + 4 := by
  have phase_step := FlatStarConnection.phase_rotation R (ofSimple rotation sphere) inside
    (FlatSourceLoop.native_flat rotation inside flat) d.symm last
  change FlatStarConnection.phase R (ofSimple rotation sphere) inside
      (FlatSourceLoop.native_flat rotation inside flat) ((R).phi d) =
    FlatStarConnection.phase R (ofSimple rotation sphere) inside
      (FlatSourceLoop.native_flat rotation inside flat) d.symm + 1 at phase_step
  have same_vertex : (⟨((R).phi d).fst,next⟩ : {v // inside v}) = ⟨d.snd,last⟩ :=
    Subtype.ext ((R).vert_phi_eq_vert_alpha d)
  have reverse_vertex : (⟨d.symm.fst,last⟩ : {v // inside v}) = ⟨d.snd,last⟩ := by
    apply Subtype.ext
    rfl
  calc
    index rotation sphere inside flat a ((R).phi d) next =
        index rotation sphere inside flat a d.symm last + 1 := by
      unfold index
      rw [phase_step,congrArg a same_vertex,congrArg a reverse_vertex]
      ring
    _ = (index rotation sphere inside flat a d first + 3) + 1 := by rw [aligned]
    _ = index rotation sphere inside flat a d first + 4 := by ring

include aligned in
theorem closed (f : OrbitFace R) (pure : f ∈ orbitFacesAllOnSide R inside) :
    DartFaceStokes.curl R (form rotation sphere inside flat a) f = 0 := by
  obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq R f
  have vertex (e : G.Dart) (same : dartOrbitFace R e = dartOrbitFace R d) :
      inside e.fst := (mem_orbitFacesAllOnSide_iff R inside _).mp pure e
        ((mem_orbitFaceDarts_iff R _ e).mpr same)
  have pair (e : G.Dart) (same : dartOrbitFace R e = dartOrbitFace R d) :
      inside e.fst ∧ inside e.snd := by
    refine ⟨vertex e same,?_⟩
    have next := vertex ((R).phi e) ((dartOrbitFace_phi_eq R e).trans same)
    have base : ((R).phi e).fst = e.snd := (R).vert_phi_eq_vert_alpha e
    rwa [base] at next
  have at_d := pair d rfl
  have at_next := pair ((R).phi d) (dartOrbitFace_phi_eq R d)
  have at_last := pair ((R).phi ((R).phi d))
    ((dartOrbitFace_phi_eq R ((R).phi d)).trans (dartOrbitFace_phi_eq R d))
  have one := face_turn rotation sphere inside flat a aligned d
    at_d.1 at_d.2 at_next.1
  have two := face_turn rotation sphere inside flat a aligned ((R).phi d)
    at_next.1 at_next.2 at_last.1
  have twice : index rotation sphere inside flat a ((R).phi ((R).phi d)) at_last.1 =
      index rotation sphere inside flat a d at_d.1 + 2 := by
    rw [two,one,add_assoc]
    have wrap : (4 : ZMod 6) + 4 = 2 := by decide
    rw [wrap]
  rw [TriangularFaceCurl.curl R (ofSimple rotation sphere)]
  rw [internal rotation sphere inside flat a d at_d.1 at_d.2,
    internal rotation sphere inside flat a ((R).phi d) at_next.1 at_next.2,
    internal rotation sphere inside flat a ((R).phi ((R).phi d)) at_last.1 at_last.2,
    one,twice]
  exact TriangularDirections.triangle _

end
end FourColor.FlatSourceVectorForm
