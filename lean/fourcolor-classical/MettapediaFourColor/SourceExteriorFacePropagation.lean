import MettapediaFourColor.SourceRegionEuler

/-!
# Exterior vertex paths propagate observations of source faces

If a face observation is unchanged across every edge incident to an
exterior vertex, cyclic vertex stars and connected exterior paths make
it constant on all faces meeting the exterior. The paths use only edges
incident to exterior vertices; no internal region edge is crossed.
-/
namespace FourColor.SourceExteriorFacePropagation

open SimpleGraph Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24PlanarBondBoundaryOrder

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V A : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (cyclic : rotation.IsVertexwiseCyclic) (inside : V → Prop)
  (observe : OrbitFace rotation.toRotationSystem → A)
  (across : ∀ d : G.Dart, ¬ inside d.fst →
    observe (dartOrbitFace rotation.toRotationSystem d) =
      observe (dartOrbitFace rotation.toRotationSystem d.symm))

local notation "R" => rotation.toRotationSystem

include across in
theorem rotation_step (d : G.Dart) (outside : ¬ inside d.fst) :
    observe (dartOrbitFace R ((R).rho d)) = observe (dartOrbitFace R d) := by
  have faces : dartOrbitFace R d.symm = dartOrbitFace R ((R).rho d) :=
    dartOrbitFace_alpha_eq_dartOrbitFace_rho R d
  exact (congrArg observe faces).symm.trans (across d outside).symm

include cyclic across in
theorem same_vertex (a b : G.Dart) (outside : ¬ inside a.fst)
    (base : a.fst = b.fst) : observe (dartOrbitFace R a) = observe (dartOrbitFace R b) := by
  have orbit : ((R).rho).SameCycle a b := (cyclic a.fst).2 rfl base.symm
  obtain ⟨n,_,value⟩ := orbit.exists_pow_eq'
  have source (k : ℕ) : (((R).rho^k) a).fst = a.fst := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',Perm.mul_apply]
      exact ((R).vert_rho _).trans ih
  have stable (k : ℕ) : observe (dartOrbitFace R (((R).rho^k) a)) =
      observe (dartOrbitFace R a) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',Perm.mul_apply]
      exact (rotation_step rotation inside observe across _ (source k ▸ outside)).trans ih
  simpa only [value] using (stable n).symm

include cyclic across in
theorem along_walk {u v : {v | ¬ inside v}}
    (walk : (G.induce {v | ¬ inside v}).Walk u v) :
    ∀ a b : G.Dart, a.fst = u.val → b.fst = v.val →
      observe (dartOrbitFace R a) = observe (dartOrbitFace R b) := by
  induction walk with
  | @nil u =>
    intro a b first last
    exact same_vertex rotation cyclic inside observe across a b (first ▸ u.property)
      (first.trans last.symm)
  | @cons u v w edge walk ih =>
    intro a b first last
    let d : G.Dart := ⟨(u.val,v.val),edge⟩
    exact (same_vertex rotation cyclic inside observe across a d
      (first ▸ u.property) first).trans
        ((across d u.property).trans (ih d.symm b rfl last))

theorem exterior_witness (f : OrbitFace R)
    (not_pure : f ∉ orbitFacesAllOnSide R inside) :
    ∃ d : G.Dart, ¬ inside d.fst ∧ dartOrbitFace R d = f := by
  have absent : ¬ ∀ d : G.Dart, d ∈ orbitFaceDarts R f → inside d.fst := by
    intro all
    exact not_pure ((mem_orbitFacesAllOnSide_iff R inside f).mpr all)
  push Not at absent
  obtain ⟨d,member,outside⟩ := absent
  exact ⟨d,outside,(mem_orbitFaceDarts_iff R f d).mp member⟩

include cyclic across in
theorem constant (connected : (G.induce {v | ¬ inside v}).Connected)
    (f g : OrbitFace R)
    (first : f ∉ orbitFacesAllOnSide R inside)
    (last : g ∉ orbitFacesAllOnSide R inside) : observe f = observe g := by
  obtain ⟨a,outsideA,faceA⟩ := exterior_witness rotation inside f first
  obtain ⟨b,outsideB,faceB⟩ := exterior_witness rotation inside g last
  obtain ⟨walk⟩ := connected.preconnected ⟨a.fst,outsideA⟩ ⟨b.fst,outsideB⟩
  have value := along_walk rotation cyclic inside observe across walk a b rfl rfl
  rwa [faceA,faceB] at value

end
end FourColor.SourceExteriorFacePropagation
