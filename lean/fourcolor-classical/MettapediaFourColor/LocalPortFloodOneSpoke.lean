import MettapediaFourColor.LocalPortFloodWindowOpening

/-!
# Two adjacent openings away from one marked neighbour
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
variable [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) {p x y s t v w a b m : W}


def OneSpoke (H : SimpleGraph W) [H.LocallyFinite] (p : W) :=
  ∀ x y, H.Adj p x → H.Adj p y → SecondLight H x → SecondLight H y → x = y

include geo in
theorem OneSpoke.openings (five : H.degree p = 5) (one : OneSpoke H p) :
    ∃ x y, H.Adj p x ∧ H.Adj p y ∧ H.Adj x y ∧ ClearAt H p x ∧ ClearAt H p y := by
  obtain ⟨v,e,only⟩ : ∃ v, H.Adj p v ∧ ∀ x, H.Adj p x → SecondLight H x → x = v := by
    by_cases h : ∃ v, H.Adj p v ∧ SecondLight H v
    · obtain ⟨v,e,l⟩ := h
      exact ⟨v,e,fun x i j => one x v i e j l⟩
    obtain ⟨v,e⟩ := (degree_pos_iff_exists_adj (G := H) (v := p)).mp (by rw [five]; decide)
    exact ⟨v,e,fun x i j => (h ⟨x,i,j⟩).elim⟩
  obtain ⟨z,first,inj,edge,list,adj⟩ := pentagon_link geo five e.symm
  have clear (i : Index 0) (n : i ≠ 0) (m : ¬Near i 0) : ClearAt H p (z i) := by
    refine ⟨fun h => n (inj ((only _ (edge i) h).trans first.symm)),?_⟩
    intro a t l k
    exact m ((adj _ _).mp (by rwa [first,←only _ l k]))
  exact ⟨_,_,edge 2,edge 3,(adj _ _).mpr (by unfold Near; decide),
    clear 2 (by decide) (by unfold Near; decide),clear 3 (by decide) (by unfold Near; decide)⟩

include geo in
theorem OneSpoke.free (wide : Belts H) (low : SmallBall H 2 p)
    (iso : Isolated H p) (one : OneSpoke H p) :
    ∃ x, H.Adj p x ∧ SmallBall H 2 x ∧ ¬SpreadSites H x := by
  obtain ⟨x,y,i,j,k,f,g⟩ := OneSpoke.openings geo iso.1 one
  have l := ClearAt.window geo wide low i f
  have r := ClearAt.window geo wide low j g
  rcases window_opening geo iso l r i j k with h|h
  · exact ⟨x,i,l.low,h⟩
  exact ⟨y,j,r.low,h⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
