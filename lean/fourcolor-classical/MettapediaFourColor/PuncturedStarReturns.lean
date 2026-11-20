import MettapediaFourColor.EvenWheelBoundaryReading
import MettapediaFourColor.InducedRotationReturn
import MettapediaFourColor.DiskBoundaryChordExclusion
import Mathlib.GroupTheory.Perm.Fin

/-!
# The actual boundary after deleting one spherical star

Deleting the hub retains precisely the induced graph on the other original
vertices. Its boundary advances by skipping the one removed hub dart at
each rim vertex. Every other face retains its actual triangular return.
Neither a chordless rim nor favourable colours are assumptions.
-/
namespace FourColor.PuncturedStarReturns

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EvenWheelBoundaryReading (Index)
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} (rotation : Data G) (d : G.Dart) {n : ℕ}
  (cyclic : rotation.IsVertexwiseCyclic) (arity : G.degree d.fst = n + 5)
  (tri : Triangular rotation)

def keep : Finset V := Finset.univ.erase d.fst
abbrev rim (i : Index n) : V := EvenWheelBoundaryReading.petal rotation d i

theorem retained (i : Index n) : rim rotation d i ∈ keep d := by
  simp only [keep,Finset.mem_erase,Finset.mem_univ,and_true]
  exact (EvenWheelBoundaryReading.petal_adjacent rotation d i).ne.symm

def border (i : Index n) : (G.induce (keep d : Set V)).Dart :=
  ⟨(⟨rim rotation d i,retained rotation d i⟩,
    ⟨rim rotation d (i - 1),retained rotation d (i - 1)⟩),by
    change G.Adj (rim rotation d i) (rim rotation d (i - 1))
    have corner := Corner.rotate rotation tri (Corner.rotate rotation tri
      (EvenWheelBoundaryReading.hub_corner rotation d cyclic arity (i - 1)))
    simpa only [sub_add_cancel] using corner.2.1⟩

abbrev data := InducedSphericalRotation.data G rotation (keep d)
  (border rotation d cyclic arity tri 0)

theorem border_injective : Function.Injective (border rotation d cyclic arity tri) := by
  intro i j same
  apply EvenWheelBoundaryReading.petal_injective rotation d cyclic arity
  exact congrArg (fun a => a.fst.val) same

theorem advance (i : Index n) :
    (data rotation d cyclic arity tri).toRotationSystem.phi (border rotation d cyclic arity tri i) =
      border rotation d cyclic arity tri (i - 1) := by
  let first : G.Dart := ⟨(rim rotation d (i - 1),d.fst),
    (EvenWheelBoundaryReading.petal_adjacent rotation d (i - 1)).symm⟩
  have one : rotation.vertexRotation
      (InducedSphericalRotation.dartEmbedding G (keep d)
        (border rotation d cyclic arity tri i).symm) = first := by
    have base : InducedSphericalRotation.dartEmbedding G (keep d)
        (border rotation d cyclic arity tri i).symm =
        EvenWheelBoundaryReading.base rotation d cyclic arity tri (i - 1) := by
      apply Dart.ext
      change (rim rotation d (i - 1),rim rotation d i) =
        (rim rotation d (i - 1),rim rotation d (i - 1 + 1))
      rw [sub_add_cancel]
    rw [base]
    exact EvenWheelBoundaryReading.first_turn rotation d cyclic arity tri (i - 1)
  have two : rotation.vertexRotation first = InducedSphericalRotation.dartEmbedding G (keep d)
      (border rotation d cyclic arity tri (i - 1)) := by
    have turn := EvenWheelBoundaryReading.second_turn rotation d cyclic arity tri (i - 1)
    exact turn
  change (data rotation d cyclic arity tri).vertexRotation
    (border rotation d cyclic arity tri i).symm = _
  apply InducedRotationReturn.next_of_arc G rotation (keep d)
    (border rotation d cyclic arity tri 0) _ _ (n := 2)
  refine ⟨by decide,?_,?_⟩
  · simpa only [pow_two,Perm.mul_apply,one] using two
  · intro j positive before hit
    have same : j = 1 := by omega
    obtain ⟨q,equal⟩ := hit
    have kept : (InducedSphericalRotation.dartEmbedding G (keep d) q).snd ∈ keep d := q.snd.property
    rw [equal,same,pow_one,one] at kept
    simp only [first,keep,Finset.mem_erase,ne_eq,not_true_eq_false,false_and] at kept

theorem original_boundary (a : (G.induce (keep d : Set V)).Dart)
    (deleted : (rotation.toRotationSystem.phi
      (InducedSphericalRotation.dartEmbedding G (keep d) a)).snd ∉ keep d) :
    ∃ i, a = border rotation d cyclic arity tri i := by
  let q := rotation.vertexRotation (InducedSphericalRotation.dartEmbedding G (keep d) a).symm
  have atHub : q.snd = d.fst := by
    change q.snd ∉ keep d at deleted
    simpa only [keep,Finset.mem_erase,Finset.mem_univ,and_true,not_not] using deleted
  have source : q.fst = a.snd.val := rotation.vertexRotation_fst _
  have edge : G.Adj d.fst a.snd.val := by
    have original := q.adj.symm
    rwa [source,atHub] at original
  obtain ⟨i,atRim⟩ := WheelNeighborhood.covers rotation d cyclic arity edge
  have equal : q = ⟨(rim rotation d i,d.fst),
      (EvenWheelBoundaryReading.petal_adjacent rotation d i).symm⟩ := by
    apply Dart.ext
    exact Prod.ext (source.trans atRim.symm) atHub
  have back : (InducedSphericalRotation.dartEmbedding G (keep d) a).symm =
      EvenWheelBoundaryReading.base rotation d cyclic arity tri i := by
    apply rotation.vertexRotation.injective
    exact equal.trans (EvenWheelBoundaryReading.first_turn rotation d cyclic arity tri i).symm
  refine ⟨i + 1,?_⟩
  apply (InducedSphericalRotation.dartEmbedding G (keep d)).injective
  have same := congrArg Dart.symm back
  exact same.trans (by
    apply Dart.ext
    change (rim rotation d (i + 1),rim rotation d i) =
      (rim rotation d (i + 1),rim rotation d (i + 1 - 1))
    rw [add_sub_cancel_right])

theorem successor_retained (a : (G.induce (keep d : Set V)).Dart)
    (absent : ∀ i, a ≠ border rotation d cyclic arity tri i) :
    (rotation.toRotationSystem.phi
      (InducedSphericalRotation.dartEmbedding G (keep d) a)).snd ∈ keep d := by
  by_contra deleted
  obtain ⟨i,same⟩ := original_boundary rotation d cyclic arity tri a deleted
  exact absent i same

theorem surviving_step (a : (G.induce (keep d : Set V)).Dart)
    (absent : ∀ i, a ≠ border rotation d cyclic arity tri i) :
    InducedSphericalRotation.dartEmbedding G (keep d)
      ((data rotation d cyclic arity tri).toRotationSystem.phi a) =
      rotation.toRotationSystem.phi (InducedSphericalRotation.dartEmbedding G (keep d) a) := by
  let original := rotation.toRotationSystem.phi
    (InducedSphericalRotation.dartEmbedding G (keep d) a)
  have source : original.fst ∈ keep d := by
    change (rotation.vertexRotation _).fst ∈ keep d
    rw [rotation.vertexRotation_fst]
    exact a.snd.property
  let next : (G.induce (keep d : Set V)).Dart :=
    ⟨(⟨original.fst,source⟩,
      ⟨original.snd,successor_retained rotation d cyclic arity tri a absent⟩),original.adj⟩
  exact congrArg (InducedSphericalRotation.dartEmbedding G (keep d))
    (InducedRotationReturn.next_one G rotation (keep d)
      (border rotation d cyclic arity tri 0) a.symm next rfl)

theorem successor_absent (a : (G.induce (keep d : Set V)).Dart)
    (absent : ∀ i, a ≠ border rotation d cyclic arity tri i) :
    ∀ i, (data rotation d cyclic arity tri).toRotationSystem.phi a ≠
      border rotation d cyclic arity tri i := by
  intro i same
  have back := advance rotation d cyclic arity tri (i + 1)
  rw [add_sub_cancel_right] at back
  exact absent (i + 1) ((data rotation d cyclic arity tri).toRotationSystem.phi.injective
    (same.trans back.symm))

theorem returns (a : (G.induce (keep d : Set V)).Dart)
    (absent : ∀ i, a ≠ border rotation d cyclic arity tri i) :
    (data rotation d cyclic arity tri).toRotationSystem.phi
      ((data rotation d cyclic arity tri).toRotationSystem.phi
        ((data rotation d cyclic arity tri).toRotationSystem.phi a)) = a := by
  let S := (data rotation d cyclic arity tri).toRotationSystem
  have first := surviving_step rotation d cyclic arity tri a absent
  have absent' := successor_absent rotation d cyclic arity tri a absent
  have second := surviving_step rotation d cyclic arity tri (S.phi a) absent'
  have absent'' := successor_absent rotation d cyclic arity tri (S.phi a) absent'
  have third := surviving_step rotation d cyclic arity tri (S.phi (S.phi a)) absent''
  apply (InducedSphericalRotation.dartEmbedding G (keep d)).injective
  rw [third,second,first]
  exact tri _

end
end FourColor.PuncturedStarReturns
