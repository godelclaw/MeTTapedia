import MettapediaFourColor.FiveCycleDescent
import MettapediaFourColor.FourCycleCore
import MettapediaFourColor.NativeFaceCorners

/-!
# In an atom every triangle is one of its actual faces
-/
namespace FourColor.ShortBoundary

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open IntrinsicCliqueAtoms FourCycleDescent NativeTriangularDual
open GoertzelV24FaceBoundaryLinearAlgebra GoertzelV24OrbitFaceCycleSpaceEquality
open GoertzelV24PrimalCycleSpace

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)

local notation "R" => rotation.toRotationSystem

def tip (d : G.Dart) : G.Dart := (R).phi ((R).phi d)

theorem tip_face (d : G.Dart) :
    dartOrbitFace R (tip rotation d) = dartOrbitFace R d :=
  (dartOrbitFace_phi_eq R _).trans (dartOrbitFace_phi_eq R _)

include sphere in
theorem tip_away (d : G.Dart) :
    (tip rotation d).fst ≠ d.fst ∧ (tip rotation d).fst ≠ d.snd := by
  have third : (tip rotation d).snd = d.fst := by
    have step : ((R).phi (tip rotation d)).fst = (tip rotation d).snd := (R).vert_rho _
    unfold tip at *
    rw [EulerianDartGeometry.triangular R (EulerianSphere.ofSimple rotation sphere)] at step
    exact step.symm
  have a : (tip rotation d).fst = ((R).phi d).snd := (R).vert_rho _
  have b : ((R).phi d).fst = d.snd := (R).vert_rho _
  exact ⟨third ▸ (tip rotation d).adj.ne, by rw [a,← b]; exact ((R).phi d).adj.ne.symm⟩

include sphere in
theorem third (core : Core G) {a b c : V} (ab : G.Adj a b)
    (bc : G.Adj b c) (ca : G.Adj c a) :
    (tip rotation ⟨(a,b),ab⟩).fst = c ∨ (tip rotation ⟨(b,a),ab.symm⟩).fst = c := by
  let p : G.Walk a a := .cons ab (.cons bc (.cons ca .nil))
  have cycle : p.IsCycle := by
    simp [p,SimpleGraph.Walk.isCycle_def,SimpleGraph.Walk.isTrail_def,
      ab.ne,bc.ne,ca.ne,Ne.symm ab.ne,Ne.symm ca.ne]
  have rim : CycleFaceShores.rim p = {a,b,c} := by
    ext v
    simp [CycleFaceShores.rim,p]
    tauto
  have clique : G.IsClique (CycleFaceShores.rim p : Set V) := by
    rw [rim]
    intro u hu v hv different
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact (different rfl).elim | exact ab | exact ab.symm | exact bc | exact bc.symm |
        exact ca | exact ca.symm
  obtain ⟨side,_,cuts,_,_⟩ := NativeSphericalCycleCut.exists_cut rotation sphere
    (fun v => ((by decide : 3 ≤ 5).trans (core.2.2.1 v)).trans_eq
      (G.degree_instance_independent v _ _)) p cycle
  let d : G.Dart := ⟨(a,b),ab⟩
  have switch := (cuts d).mp (by change s(a, b) ∈ p.edges; simp [p])
  by_contra! h
  have left : (tip rotation d).fst ∉ CycleFaceShores.rim p := by
    rw [rim]
    obtain ⟨x,y⟩ := tip_away rotation sphere d
    change (tip rotation d).fst ≠ a at x
    change (tip rotation d).fst ≠ b at y
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨x,y,h.1⟩
  have right : (tip rotation d.symm).fst ∉ CycleFaceShores.rim p := by
    rw [rim]
    obtain ⟨x,y⟩ := tip_away rotation sphere d.symm
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨y,x,h.2⟩
  have split := CycleFaceShores.proper_split rotation sphere p side cuts clique
    (by rw [rim]; exact Finset.card_le_three)
  rw [← tip_face rotation d, ← tip_face rotation d.symm] at switch
  apply core.1
  rcases switch with ⟨s,t⟩|⟨s,t⟩
  · exact ⟨_,_,split _ _ left right s t⟩
  exact ⟨_,_,split _ _ right left s t⟩

end
end FourColor.ShortBoundary
