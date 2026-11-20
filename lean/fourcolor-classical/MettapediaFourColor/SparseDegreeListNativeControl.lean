import MettapediaFourColor.SparseDegreeListObstruction
import MettapediaFourColor.NativeThreeStarColouring

/-!
# The selection control is the actual native ear-deletion child

The forty-two-vertex graph used by the independent finite verifiers is
isomorphic to the primal graph after the actual native three-star deletion.
The spherical geometry, strict dart descent and complete colouring
reconstruction are consumed. The independent-set obstruction itself is
program-checked separately and is not asserted as a Lean theorem.
-/
namespace FourColor.SparseDegreeListNativeControl
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere
open SparseDegreeListObstruction

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev R := Parent.rotation.toRotationSystem

def ear : R.D := ⟨(42,18), by decide +kernel⟩

theorem three : degree R (R.vertOf ear) = 3 := by
  rw [Parent.native_degree,Parent.degree_length]
  decide +kernel

def reduced := NativeThreeStar.reduced R ear Parent.frame.1 three

def retainedEquiv : Post.V ≃ {v : Parent.V // v ≠ 42} where
  toFun v := ⟨Parent.retained v, by
    intro same
    have value := congrArg Fin.val same
    have := v.isLt
    change v.val = 42 at value
    omega⟩
  invFun v := ⟨v.val.val, by
    have := v.val.isLt
    have ne : v.val.val ≠ 42 := fun same => v.property (Fin.ext same)
    omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

def iso : Post.graph ≃g rotationPrimalGraph reduced where
  toEquiv := retainedEquiv.trans (NativeThreeStar.vertexEquiv R ear Parent.frame.1 three).symm
  map_rel_iff' := by
    intro a b
    rw [reduced,NativeThreeStar.induced_adjacency R ear Parent.frame.1 three]
    change (rotationPrimalGraph R).Adj (Parent.retained a) (Parent.retained b) ↔
      Post.graph.Adj a b
    simpa only [Parent.native_primal] using (Parent.retained_edges a b).symm

theorem geometry : EulerianSphere.Geometry reduced :=
  NativeThreeStar.sphere_reduced R ear Parent.frame.1 three

theorem dart_count : Nat.card reduced.D = 240 := by
  have count := NativeThreeStar.dart_count R ear Parent.frame.1 three
  simp only [← Nat.card_eq_fintype_card] at count
  have parent : Nat.card R.D = 246 := by
    change Nat.card Parent.graph.Dart = 246
    rw [Nat.card_eq_fintype_card,Parent.darts]
  change Nat.card reduced.D + 6 = Nat.card R.D at count
  omega

theorem strict_darts : Nat.card reduced.D < Nat.card R.D := by
  rw [dart_count]
  change 240 < Nat.card Parent.graph.Dart
  rw [Nat.card_eq_fintype_card,Parent.darts]
  decide

theorem reconstruct (colour : Post.graph.Coloring (Fin 4)) : Parent.graph.Colorable 4 := by
  let field : (rotationPrimalGraph reduced).Coloring (Fin 4) :=
    .mk (colour ∘ iso.symm) (fun edge => colour.valid (iso.symm.map_rel_iff.mpr edge))
  obtain ⟨whole,_⟩ := NativeThreeStar.reconstruct R ear Parent.frame.1 three field
  have native : (rotationPrimalGraph R).Colorable 4 := ⟨whole⟩
  simpa only [Parent.native_primal] using native

end
end FourColor.SparseDegreeListNativeControl
