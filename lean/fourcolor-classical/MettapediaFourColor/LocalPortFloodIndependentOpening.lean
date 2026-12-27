import MettapediaFourColor.LocalPortFloodSplitSeam

/-!
# Two consecutive wheels cannot both have separated contacts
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
theorem independent_opening (f : Detached H p) (low : SmallBall H 3 p) (iso : Isolated H p)
    (apart : ¬ Paired H p)
    (px : H.Adj p x) (py : H.Adj p y) (xy : H.Adj x y) :
    ¬SpreadSites H x ∨ ¬SpreadSites H y := by
  by_contra! h
  obtain ⟨a,xa,ya,d⟩ : ∃ a, H.Adj x a ∧ H.Adj y a ∧ a ≠ p := by
    obtain ⟨i,j,n,l,r,u,w⟩ := twice geo xy
    by_cases q : i = p
    · exact ⟨j,u,w,fun m => n (q.trans m.symm)⟩
    exact ⟨i,l,r,q⟩
  obtain ⟨hit,left⟩ := split_seam geo f low iso px py xy xa ya d h.1
  have right := (split_seam geo f low iso py px xy.symm ya xa d h.2).2
  have size : H.degree a = 6 := by
    have far : ¬H.Adj p a := fun e => low.not_second (.inr e) hit
    have mn := geo.minimum_degree a
    have mx := ((low.step px).step xa).here
    have bad : H.degree a ≠ 5 :=
      fun five => apart ⟨a,⟨five,far,d,x,px,xa⟩,x,y,px,xa,py,ya,xy.ne⟩
    omega
  obtain ⟨s,e,l⟩ := hit
  obtain ⟨m,adj,ms,side⟩ := around_seam geo size xa ya xy e
    (fun t => low.unlit (.inr ⟨x,px,t⟩) l) (fun t => low.unlit (.inr ⟨y,py,t⟩) l)
  have link : SecondLight H m := ⟨s,ms.symm,l⟩
  rcases side with ⟨u,n⟩|⟨w,n⟩
  · exact left m u adj n link
  exact right m w adj n link

end Flood

end
end FourColor.Augment.Local.Port.Height
