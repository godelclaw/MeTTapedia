import MettapediaFourColor.HypermapTransport
import MettapediaFourColor.GraphTriangulationEuler
import MettapediaFourColor.TriangularRotationSphere
import MettapediaFourColor.ExceptionalCoreOrientation

/-!
# Exact transport of a graph's embedded dart rotation

The graph isomorphism transports actual darts, reversal and the complete
vertex permutation. Face steps and hypermaps are conjugated by that same
equivalence. Cyclicity, triangular faces, planarity and spherical counts
therefore refer to the original embedding, not a newly chosen rotation.
-/

namespace FourColor.GraphRotationTransport

open SimpleGraph Equiv
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (E : G ≃g H)

def darts : G.Dart ≃ H.Dart where
  toFun d := ⟨(E d.fst,E d.snd),E.map_adj_iff.mpr d.adj⟩
  invFun d := ⟨(E.symm d.fst,E.symm d.snd),E.symm.map_adj_iff.mpr d.adj⟩
  left_inv d := by
    apply Dart.ext
    exact Prod.ext (E.symm_apply_apply d.fst) (E.symm_apply_apply d.snd)
  right_inv d := by
    apply Dart.ext
    exact Prod.ext (E.apply_symm_apply d.fst) (E.apply_symm_apply d.snd)

theorem darts_symm (d : G.Dart) : darts E d.symm = (darts E d).symm := rfl

def pull (R : Data H) : Data G where
  vertexRotation := (darts E).symm.permCongr R.vertexRotation
  vertexRotation_fst d := by
    change E.symm (R.vertexRotation (darts E d)).fst = d.fst
    rw [R.vertexRotation_fst]
    exact E.symm_apply_apply d.fst
  outer := (darts E).symm R.outer

theorem step (R : Data H) (d : G.Dart) :
    darts E ((pull E R).vertexRotation d) = R.vertexRotation (darts E d) :=
  (darts E).apply_symm_apply _

theorem phi (R : Data H) (d : G.Dart) :
    darts E ((pull E R).vertexRotation d.symm) = R.vertexRotation (darts E d).symm :=
  step E R d.symm

theorem cyclic (R : Data H) (cyclic : R.IsVertexwiseCyclic) :
    (pull E R).IsVertexwiseCyclic := by
  intro v
  refine ⟨⟨?_,(pull E R).vertexRotation.injective.injOn,?_⟩,?_⟩
  · intro d hd
    exact ((pull E R).vertexRotation_fst d).trans hd
  · intro d hd
    refine ⟨(pull E R).vertexRotation.symm d,?_,Equiv.apply_symm_apply _ _⟩
    have same := (pull E R).vertexRotation_fst ((pull E R).vertexRotation.symm d)
    rw [Equiv.apply_symm_apply] at same
    exact same.symm.trans hd
  · intro a ha b hb
    have native : R.vertexRotation.SameCycle (darts E a) (darts E b) :=
      (cyclic (E v)).2 (congrArg E ha) (congrArg E hb)
    change ((darts E).symm.permCongr R.vertexRotation).SameCycle a b
    simpa only [Equiv.symm_apply_apply] using
      (Hypermap.sameCycle_relabel (darts E).symm R.vertexRotation
        (darts E a) (darts E b)).mpr native

theorem triangular (R : Data H) (tri : Triangular R) : Triangular (pull E R) := by
  intro d
  apply (darts E).injective
  change darts E ((pull E R).vertexRotation
    (((pull E R).vertexRotation (((pull E R).vertexRotation d.symm).symm)).symm)) = darts E d
  rw [phi,phi,phi]
  exact tri (darts E d)

theorem corner (R : Data H) {a b c : V}
    (h : ExceptionalCoreOrientation.Corner R (E a) (E b) (E c)) :
    ExceptionalCoreOrientation.Corner (pull E R) a b c := by
  refine ⟨E.map_adj_iff.mp h.1,E.map_adj_iff.mp h.2.1,?_⟩
  apply (darts E).injective
  rw [step]
  exact h.2.2

noncomputable section

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  [Fintype W] [DecidableEq W] [DecidableRel H.Adj]

theorem hypermap (R : Data H) : SimpleGraphBridge.rotationHypermap (pull E R) =
    (SimpleGraphBridge.rotationHypermap R).relabel (darts E).symm := by
  let A := SimpleGraphBridge.rotationHypermap (pull E R)
  let B := (SimpleGraphBridge.rotationHypermap R).relabel (darts E).symm
  have he : A.edge = B.edge := by
    apply Equiv.ext
    intro d
    have rel := Hypermap.relabel_edge (SimpleGraphBridge.rotationHypermap R)
      (darts E).symm (darts E d)
    rw [Equiv.symm_apply_apply] at rel
    change d.symm = B.edge d
    rw [rel]
    apply (darts E).injective
    rw [Equiv.apply_symm_apply]
    rfl
  have hf : A.face = B.face := by
    apply Equiv.ext
    intro d
    have rel := Hypermap.relabel_face (SimpleGraphBridge.rotationHypermap R)
      (darts E).symm (darts E d)
    rw [Equiv.symm_apply_apply] at rel
    change (pull E R).toRotationSystem.phi d = B.face d
    rw [rel]
    apply (darts E).injective
    rw [Equiv.apply_symm_apply]
    exact phi E R d
  have hn : A.node = B.node := by
    have same : A.node * A.face = B.node * A.face := by
      rw [A.node_mul_face_eq_edge_inv,hf,B.node_mul_face_eq_edge_inv,he]
    exact mul_right_cancel same
  exact Hypermap.ext he hn hf

theorem planar (R : Data H) (native : (SimpleGraphBridge.rotationHypermap R).Planar) :
    (SimpleGraphBridge.rotationHypermap (pull E R)).Planar := by
  rw [hypermap,Hypermap.planar_relabel]
  exact native

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem planar_of_sphere (R : Data H) (tri : Triangular R)
    (native : SphericalSixStarSupply.Sphere H R) :
    (SimpleGraphBridge.rotationHypermap R).Planar := by
  let : Nontrivial W := ⟨⟨R.outer.fst,R.outer.snd,R.outer.adj.ne⟩⟩
  have edges := H.dart_card_eq_twice_card_edges
  rw [SimpleGraph.edgeFinset_card] at edges
  have faces := TriangularRotationSphere.dart_count R tri
  have euler := native.euler
  have balance : Fintype.card H.Dart + 12 = 6 * Fintype.card W := by omega
  apply (GraphTriangulationEuler.planar_iff_balance R native.cyclic native.connected
    (GraphTriangulationEuler.covered native.connected) tri).mpr
  simpa only [Nat.card_eq_fintype_card] using balance.symm

theorem sphere (R : Data H) (tri : Triangular R)
    (native : SphericalSixStarSupply.Sphere H R) :
    SphericalSixStarSupply.Sphere G (pull E R) := by
  have edges := H.dart_card_eq_twice_card_edges
  rw [SimpleGraph.edgeFinset_card] at edges
  have faces := TriangularRotationSphere.dart_count R tri
  have euler := native.euler
  have balance : Fintype.card H.Dart + 12 = 6 * Fintype.card W := by omega
  have vertices : Fintype.card V = Fintype.card W := Fintype.card_congr E.toEquiv
  have count : Fintype.card G.Dart = Fintype.card H.Dart := Fintype.card_congr (darts E)
  apply TriangularRotationSphere.of_dart_count (pull E R) (triangular E R tri)
    (native.connected.map E.symm.toHom E.symm.surjective) (cyclic E R native.cyclic)
  rw [vertices,count]
  exact balance

end
end FourColor.GraphRotationTransport
