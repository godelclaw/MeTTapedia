import MettapediaFourColor.ReversedBoundaryOrbit

/-!
# Exact reversed boundary support and order

Two simple boundary circuits cannot contain a proper closed circuit
between them. Actual face steps identify the order, and orbit closure
excludes additional darts on the new circuit.
-/
namespace FourColor.ReversedBoundaryExact

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24RotationCutDartDecomposition L0NativeMinimumPerimeter InducedShoreRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness GoertzelV24OrbitFaceWalk
open InducedRotationStep BoundaryRotationCorners ReversedBoundaryLocal

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (data : Data G) (side outside : Set V)
  (old : BoundaryCycle data side) (new : BoundaryCycle data outside)

variable (complete : ∀ d ∈ old.walk.darts,
  OnBoundary data outside new (ambient side d).symm)

include complete in
theorem step (d : (G.induce side).Dart) (member : d ∈ old.walk.darts)
    (e : (G.induce outside).Dart) (onNew : e ∈ new.walk.darts)
    (entered : ambient outside e = (ambient side d).symm) :
    ambient outside ((inducedData data outside new.outer).toRotationSystem.phi e) =
      (ambient side (predecessor data side old d)).symm := by
  obtain ⟨f,onF,value⟩ := complete (predecessor data side old d)
    (predecessor_mem data side old d member)
  have endE : e.snd.val = d.fst.val := congrArg (fun d : G.Dart => d.snd) entered
  have startF : f.fst.val = d.fst.val :=
    (congrArg (fun d : G.Dart => d.fst) value).trans
      (congrArg Subtype.val (predecessor_end data side old d))
  have stepStart :
      ((inducedData data outside new.outer).toRotationSystem.phi e).fst = e.snd :=
    (inducedData data outside new.outer).toRotationSystem.vert_phi_eq_vert_alpha e
  have nodup : (new.walk.darts.map (fun d => d.fst)).Nodup := by
    rw [SimpleGraph.Walk.map_fst_darts]
    exact new.cycle.nodup_dropLast_support
  have onNext := successor_mem data outside new e onNew
  have outsideType :
      GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
        (fun v : V => v ∈ outside) = (inferInstance : Fintype outside) := Subsingleton.elim _ _
  rw [outsideType] at onNext
  have same := List.inj_on_of_nodup_map nodup
    onNext onF
    (Subtype.ext ((congrArg Subtype.val stepStart).trans (endE.trans startF.symm)))
  exact (congrArg (ambient outside) same).trans value

include complete in
theorem exhaustive (e : (G.induce outside).Dart) (member : e ∈ new.walk.darts) :
    ∃ d ∈ old.walk.darts, ambient outside e = (ambient side d).symm := by
  have oldRoot : old.root ∈ old.walk.darts := by
    have sourceDarts := old.darts
    have shoreType :
        GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
          (fun v : V => v ∈ side) = (inferInstance : Fintype side) := Subsingleton.elim _ _
    rw [shoreType] at sourceDarts
    rw [sourceDarts]
    exact (mem_faceOrbitDarts_iff (inducedData data side old.outer) old.root old.root).mpr rfl
  obtain ⟨first,onFirst,value⟩ := complete old.root oldRoot
  let phi := (inducedData data outside new.outer).toRotationSystem.phi
  have boundaryDarts := new.darts
  have shoreType :
      GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
        (fun v : V => v ∈ outside) = (inferInstance : Fintype outside) := Subsingleton.elim _ _
  rw [shoreType] at boundaryDarts
  have firstFace := (mem_faceOrbitDarts_iff (inducedData data outside new.outer)
    new.root first).mp (boundaryDarts ▸ onFirst)
  have lastFace := (mem_faceOrbitDarts_iff (inducedData data outside new.outer)
    new.root e).mp (boundaryDarts ▸ member)
  have same : phi.SameCycle first e := Quotient.exact (firstFace.trans lastFace.symm)
  obtain ⟨n,reaches⟩ := same.exists_nat_pow_eq
  have follow : ∀ n : ℕ, (phi ^ n) first ∈ new.walk.darts ∧
      ∃ d ∈ old.walk.darts, ambient outside ((phi ^ n) first) = (ambient side d).symm := by
    intro n
    induction n with
    | zero =>
      simpa only [pow_zero,Equiv.Perm.one_apply] using
        And.intro onFirst (Exists.intro old.root (And.intro oldRoot value))
    | succ n ih =>
      obtain ⟨d,onOld,actual⟩ := ih.2
      have nextOn := successor_mem data outside new ((phi ^ n) first) ih.1
      rw [shoreType] at nextOn
      have nextValue := step data side outside old new complete d onOld
        ((phi ^ n) first) ih.1 actual
      have nextWitness : ∃ d ∈ old.walk.darts,
          ambient outside (phi ((phi ^ n) first)) = (ambient side d).symm :=
        ⟨predecessor data side old d,predecessor_mem data side old d onOld,nextValue⟩
      have joint := And.intro nextOn nextWitness
      simpa only [pow_succ',Equiv.Perm.mul_apply] using joint
  exact reaches ▸ (follow n).2

include complete in
theorem length_eq : new.walk.length = old.walk.length := by
  let oldSet := old.walk.darts.toFinset.image (fun d => (ambient side d).symm)
  let newSet := new.walk.darts.toFinset.image (ambient outside)
  have equal : newSet = oldSet := by
    ext x
    constructor
    · intro member
      obtain ⟨e,onNew,rfl⟩ := Finset.mem_image.mp member
      obtain ⟨d,onOld,actual⟩ := exhaustive data side outside old new complete e
        (List.mem_toFinset.mp onNew)
      exact Finset.mem_image.mpr ⟨d,List.mem_toFinset.mpr onOld,actual.symm⟩
    · intro member
      obtain ⟨d,onOld,rfl⟩ := Finset.mem_image.mp member
      obtain ⟨e,onNew,actual⟩ := complete d (List.mem_toFinset.mp onOld)
      exact Finset.mem_image.mpr ⟨e,List.mem_toFinset.mpr onNew,actual⟩
  have oldNodup : old.walk.darts.Nodup := by
    have edges := old.cycle.isTrail.edges_nodup
    change (old.walk.darts.map SimpleGraph.Dart.edge).Nodup at edges
    exact List.Nodup.of_map _ edges
  have newNodup : new.walk.darts.Nodup := by
    have edges := new.cycle.isTrail.edges_nodup
    change (new.walk.darts.map SimpleGraph.Dart.edge).Nodup at edges
    exact List.Nodup.of_map _ edges
  have reverseInjective : Function.Injective
      (fun d : (G.induce side).Dart => (ambient side d).symm) := by
    intro d e same
    apply ambient_injective side
    have reversed := congrArg SimpleGraph.Dart.symm same
    simpa only [SimpleGraph.Dart.symm_symm] using reversed
  have oldCount : oldSet.card = old.walk.length := by
    rw [Finset.card_image_of_injective _ reverseInjective,
      List.toFinset_card_of_nodup oldNodup,SimpleGraph.Walk.length_darts]
  have newCount : newSet.card = new.walk.length := by
    rw [Finset.card_image_of_injective _ (ambient_injective outside),
      List.toFinset_card_of_nodup newNodup,SimpleGraph.Walk.length_darts]
  exact newCount.symm.trans ((congrArg Finset.card equal).trans oldCount)

end
end FourColor.ReversedBoundaryExact
