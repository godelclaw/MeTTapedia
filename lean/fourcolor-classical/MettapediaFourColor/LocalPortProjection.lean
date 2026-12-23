import MettapediaFourColor.LocalPortOccurrence
import MettapediaFourColor.LocalPortHats
import MettapediaFourColor.EvenWheelCarrierRepair

/-!
# Reopening the contracted hats

Pull a colouring of the contracted graph back to the whole exterior.
Every edge left in the exterior has distinct images, including all
edges along the cut. Only then perform the exterior exchanges.
-/
namespace FourColor.Augment.Local.Port.Dual.Crown.Native
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24MinimalFaceIntersections
open MinimalExceptionalEmbedding (graph rotation cyclic triangular triangle_facial)
open EvenWheelBoundaryReading (Index)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sm : GraphBackedVertexMinimalTaitCounterexample D)
  (d : (graph D sm).Dart) (five : (graph D sm).degree d.fst = 0 + 5)
  (six : ∀ i : Index 0, (graph D sm).degree (EvenWheelIndependentHats.petal D sm d i) = 6)

include six in
theorem profile (i : Index 0) : (graph D sm).degree (EvenWheelIndependentHats.petal D sm d i) =
    if i ∈ (∅ : Finset (Index 0)) ∨ i - 1 ∈ (∅ : Finset (Index 0)) then 5 else 6 := by
  simpa using six i

abbrev projection := EvenWheelNativeRepair.quotient D sm d five ∅ (profile D sm d six)
abbrev Ext := EvenWheelNativeRepair.Exterior D sm d (n := 0)
abbrev retained := EvenWheelNativeRepair.hats D sm d five ∅ (profile D sm d six)

def ext (v : Face D) (p : Far d.fst (rimFace D sm d) v) : Ext D sm d :=
  ⟨v,p.1,fun i eq => p.2 (-i) (by rw [rimFace,neg_neg]; exact eq)⟩

theorem collapse (v : Ext D sm d) :
    projection D sm d five six v.val = none ↔ v ∈ retained D sm d five six := by
  let E := EvenWheelNativeRepair.modelIso D sm d five
  let T := retained D sm d five six
  change EvenWheelJointRepair.quotient T (E.symm (E (.inl v))) = none ↔ v ∈ T
  rw [E.symm_apply_apply]
  by_cases h : v ∈ T
  · exact iff_of_true (EvenWheelJointRepair.quotient_hat T v h) h
  rw [EvenWheelJointRepair.quotient_outside T v h]
  exact iff_of_false (by simp) h

theorem exterior_edge {v w : Face D} (s : Far d.fst (rimFace D sm d) v)
    (t : Far d.fst (rimFace D sm d) w) (a : (graph D sm).Adj v w) :
    ((graph D sm).map (projection D sm d five six)).Adj
      (projection D sm d five six v) (projection D sm d five six w) := by
  refine ⟨?_,v,w,a,rfl,rfl⟩
  intro eq
  by_cases none : projection D sm d five six v = Option.none
  · exact EvenWheelNativeRepair.independent D sm d five ∅ (profile D sm d six)
      (ext D sm d v s) ((collapse D sm d five six _).mp none)
      (ext D sm d w t) ((collapse D sm d five six _).mp (eq.symm.trans none)) a
  exact a.ne (EvenWheelCarrierConnected.outside_fibre D sm d five ∅ (profile D sm d six)
    none eq)

theorem odd (i : Fin 5) :
    projection D sm d five six (boundary D sm d five six (middle i + 1)) = none := by
  let v := ext D sm d _ (boundary_far D sm d five six (middle i+1))
  apply (collapse D sm d five six v).mpr
  refine ⟨-i-1,by simp,?_⟩
  change EvenWheelAttachmentReading.hat (rotation D sm) d (cyclic D sm) five (triangular D sm)
    ∅ (profile D sm d six) (-i-1) = boundary D sm d five six (middle i+1)
  rw [EvenWheelAttachmentReading.before]
  exact read D sm d five six i 3

theorem restore (C : ((graph D sm).map (projection D sm d five six)).Coloring Color) :
    TaitColorable G := by
  let p := PhysicalKempeBoundary.palette ∘ C ∘ projection D sm d five six
  have sphere := sm.toBridgelessSphericalCubicMapData
  obtain ⟨c,b,r⟩ := opening D sm d five six
  have ok : Vertex.Proper (Outside D (zone D (petals d.fst (rimFace D sm d)))) p := by
    rintro _ _ ⟨_,e,h,rfl,rfl⟩
    exact PhysicalKempeBoundary.palette.injective.ne
      (C.valid (exterior_edge D sm d five six (b.external e h)
        (b.external e.symm (fun s => h s.symm)) ⟨e,rfl,rfl⟩))
  have good : RimWord.Proper (p ∘ left D ∘ c) := by
    intro j
    simp only [Function.comp_apply,← b.order j]
    exact ok (outside_link sphere (e := c j) (fun h => b.tip j h.2))
  refine b.colour sphere (geometry_of_minimal D sm) ok
    (hats (c := PhysicalKempeBoundary.palette (C none)) good ?_)
  rw [r]
  intro i
  simp only [p,Function.comp_apply,odd]

end
end FourColor.Augment.Local.Port.Dual.Crown.Native
