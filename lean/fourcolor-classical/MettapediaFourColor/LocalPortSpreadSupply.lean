import MettapediaFourColor.LocalPortSpreadSeeds

/-!
# Recover the unique aligned marking and exclude a trapped state
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Sheets
open Fence FourColor.Augment.Local.Port.Dual
open Dual.Moment.Chamber.LowFaces Dual.Moment.Chamber.SideBit
open SimpleGraphDartRotation GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry G)
  {p : V → F2} {d e : G.Dart} {i : F2} {x y z : Face D}
  {A : Face D → Prop}

include sphere g

theorem recover (h : Aligned D A) : found D = A := by
  obtain ⟨x,b⟩ := h.start
  let seen := fun u => ∃ y, near D u y ∧ found D y
  have root : seen x := ⟨x,.inl rfl,x,b,.refl⟩
  have grow (d : G.Dart) (s : seen (left D d)) : seen (outer D d) := by
    obtain ⟨y,a,f⟩ := s
    obtain ⟨z,k,l,r⟩ := common sphere g h.toPattern d
    exact ⟨z,r,sideways h a l f k⟩
  funext u
  obtain ⟨y,a,f⟩ := everywhere sphere root grow u
  exact propext ⟨included h,sideways h a (.inl rfl) f⟩

theorem exact_test : (∃ A, Aligned D A) ↔ Aligned D (found D) := by
  constructor
  · rintro ⟨A,h⟩
    rwa [recover sphere g h]
  exact fun h => ⟨_,h⟩

theorem canonical (five : CyclicallyFiveEdgeConnected G)
    (test : Pattern D (found D)) :
    ∃ c, Vertex.Proper (dualGraph D) c ∧ ∀ x, c x = 0 ↔ found D x :=
  finish sphere g five test

theorem residual_gain (internal : CubicDualInternallySixConnected G)
    {r : V → F2} {W : Finset V} (s : Residual G (around D) r W)
    (test : Pattern D (found D)) : ∃ q, Better G r q :=
  gain sphere g internal.1 test s.narrow

theorem obstruction (internal : CubicDualInternallySixConnected G)
    {r : V → F2} {W : Finset V} (s : Residual G (around D) r W)
    (no : ¬∃ q, Better G r q) :
    ¬Pattern D (found D) ∧ ∀ A, ¬Aligned D A := by
  have t := mt (residual_gain sphere g internal s) no
  exact ⟨t,fun _ h => t (((exact_test sphere g).mp ⟨_,h⟩).toPattern)⟩

end Sheets

end
end FourColor.Augment.Local.Port.Height
