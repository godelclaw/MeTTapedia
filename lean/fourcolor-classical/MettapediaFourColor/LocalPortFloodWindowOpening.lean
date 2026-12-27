import MettapediaFourColor.LocalPortFloodAroundShort

/-!
# Two clear windows cannot both have separated contacts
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


include geo in
theorem window_opening (iso : Isolated H p) (f : Window H p x) (g : Window H p y)
    (px : H.Adj p x) (py : H.Adj p y) (xy : H.Adj x y) :
    ¬SpreadSites H x ∨ ¬SpreadSites H y := by
  by_contra! h
  obtain ⟨a,xa,ya,d⟩ : ∃ a, H.Adj x a ∧ H.Adj y a ∧ a ≠ p := by
    obtain ⟨i,j,n,l,r,u,w⟩ := twice geo xy
    by_cases q : i = p
    · exact ⟨j,u,w,fun m => n (q.trans m.symm)⟩
    exact ⟨i,l,r,q⟩
  obtain ⟨hit,left⟩ := Window.seam geo f iso px py xy xa ya d h.1
  have right := (Window.seam geo g iso py px xy.symm ya xa d h.2).2
  have mn : 5 ≤ H.degree a := geo.minimum_degree _
  have mx := (f.low.step xa).here
  obtain ⟨s,e,l⟩ := hit
  have xs : ¬ H.Adj x s := fun t => f.low.dark (.inr t) l
  have ys : ¬ H.Adj y s := fun t => g.low.dark (.inr t) l
  obtain ⟨m,adj,ms,side⟩ : ∃ m, H.Adj a m ∧ H.Adj s m ∧
      (H.Adj x m ∧ m ≠ y ∨ H.Adj y m ∧ m ≠ x) := by
    rcases (show H.degree a = 5 ∨ H.degree a = 6 by omega) with sz|sz
    · exact around_short_seam geo sz xa ya xy e xs ys
    exact around_seam geo sz xa ya xy e xs ys
  have link : SecondLight H m := ⟨s,ms.symm,l⟩
  rcases side with ⟨u,n⟩|⟨w,n⟩
  · exact left m u adj n link
  exact right m w adj n link

end Flood

end
end FourColor.Augment.Local.Port.Height
