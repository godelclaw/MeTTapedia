import MettapediaFourColor.LocalPortSpreadLink

/-!
# The two levels give genuine partitions with at most three faces in each cell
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

def cell (D : Data G) (A : Face D → Prop) (p : V → F2) (i : F2) (x : Face D) :=
  Finset.univ.filter fun y => x = y ∨ link D A p i x y

theorem member : y ∈ cell D A p i x ↔ x = y ∨ link D A p i x y := by
  simp [cell]

theorem small (h : ShortRuns D A) (u : PhaseTag D A p) (i : F2) (x : Face D) :
    (cell D A p i x).card ≤ 3 := by
  by_cases m : A x
  · have sub : cell D A p i x ⊆ {x} := by
      intro y a
      rw [Finset.mem_singleton]
      rcases member.mp a with e|⟨d,v,_,rfl,rfl⟩
      · exact e.symm
      exact (v.1 m).elim
    exact (Finset.card_le_card sub).trans (by simp)
  obtain ⟨d,k⟩ := local_pair h u m i
  have sub : cell D A p i x ⊆ {x,outer D d,outer D (advance D d)} := by
    intro y a
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases member.mp a with e|⟨w,v,b,l,rfl⟩
    · exact .inl e.symm
    rcases k w l v b with rfl|rfl <;> simp
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _ |>.trans
    (Nat.succ_le_succ Finset.card_le_two))

include sphere g

theorem together (h : ShortRuns D A) (u : PhaseTag D A p)
    (a : y ∈ cell D A p i x) : cell D A p i y ⊆ cell D A p i x := by
  rcases member.mp a with e|v
  · rw [e]
  intro z b
  rcases member.mp b with rfl|w
  · exact a
  exact member.mpr (close sphere g h u (flip u v) w)

theorem grid (five : CyclicallyFiveEdgeConnected G)
    (h : ShortRuns D A) (u : PhaseTag D A p) : Grid (cell D A p) where
  center _ _ := member.mpr (.inl rfl)
  flat _ _ _ a := Finset.Subset.antisymm (together sphere g h u a)
    (together sphere g h u (member.mpr ((member.mp a).imp Eq.symm (flip u))))
  small := small h u
  unique _ _ a b := by
    by_contra ne
    exact one_level sphere g five ((member.mp a).resolve_left ne) ((member.mp b).resolve_left ne)

end Sheets

end
end FourColor.Augment.Local.Port.Height
