import MettapediaFourColor.LocalPortSpreadCells
import MettapediaFourColor.LocalPortLabelGain

/-!
# Strict gain from the local runs and facial parities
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

open Junction.Islands.Sides

include sphere g

theorem finish (five : CyclicallyFiveEdgeConnected G) (h : Pattern D A) :
    ∃ c, Vertex.Proper (dualGraph D) c ∧ ∀ x, c x = 0 ↔ A x := by
  obtain ⟨p,u⟩ := phase sphere h
  obtain ⟨t,n,k⟩ := (grid sphere g five h.runs u).fill
  refine ⟨fun x => if A x then 0 else t x,?_,fun x => ?_⟩
  · intro x y e
    have ne := e.ne
    obtain ⟨_,d,_,rfl,rfl⟩ := e
    dsimp only
    by_cases v : A (left D d)
    · rw [ite_eq_left v,ite_eq_right (h.separate d v)]
      exact (n _).symm
    rw [ite_eq_right v]
    split
    · exact n _
    next w =>
      exact k (p d.fst) _ _ (member.mpr (.inr ⟨d,⟨v,w⟩,rfl,rfl,rfl⟩)) ne
  by_cases a : A x <;> simp [a,n x]

theorem gain (five : CyclicallyFiveEdgeConnected G) (h : Pattern D A)
    {r : V → F2} {W : Finset V} (state : Narrow G r W) :
    ∃ q, Better G r q := by
  obtain ⟨c,ok,_⟩ := finish sphere g five h
  obtain ⟨_,w,_⟩ := sound sphere g ⟨c,ok⟩
  exact Junction.sound_gain g state w

theorem mesh_gain {U : Type} [Fintype U] [DecidableEq U]
    {H : SimpleGraph U} [DecidableRel H.Adj] {B : Type} (reg : Regular H)
    {s : U → F2} {endPt : H.Dart → B}
    (readout : dualGraph D →g mesh s endPt)
    {r : V → F2} {W : Finset V} (state : Narrow G r W) :
    ∃ q, Better G r q := by
  obtain ⟨c,ok,_⟩ := refine_all reg s endPt
  obtain ⟨_,w,_⟩ := sound sphere g ⟨c ∘ readout,fun _ _ h => ok (readout.map_rel' h)⟩
  exact Junction.sound_gain g state w

end Sheets

end
end FourColor.Augment.Local.Port.Height
