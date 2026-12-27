import MettapediaFourColor.LocalPortFloodOneSpokeColour

/-!
# Counting straight approaches separately from seams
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


def UsesDirection (R : Data H) (p : W) (u : Σ _ : W, W) :=
  Seat R u.1 p u.2 ∨ StraightThree H u.1 u.2 p

def Directions (H : SimpleGraph W) [Fintype W] [H.LocallyFinite] :=
  ((Finset.univ.filter fun v => 7 ≤ H.degree v).sigma (fun x => H.neighborFinset x) :
    Finset (Σ _ : W, W))

omit [Finite W] in
theorem mem_directions [Fintype W] {u : Σ _ : W, W} :
    u ∈ Directions H ↔ 7 ≤ H.degree u.1 ∧ H.Adj u.1 u.2 := by
  simp only [Directions,Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and,
    mem_neighborFinset]

include geo in
theorem straight_of_light (wide : Belts H) (low : SmallBall H 2 p)
    (five : H.degree p = 5) (pet : H.Adj p x) (sun : SecondLight H x) :
    ∃ (v s : W), 7 ≤ H.degree v ∧ Ray H v s x ∧ Ray H s x p := by
  obtain ⟨s,e,v,h,m⟩ := sun
  have far : ¬CloseTwo H v p := by
    rintro ((rfl|i)|⟨t,i,j⟩)
    · exact Nat.not_lt_of_ge low.here m
    · exact Nat.not_lt_of_ge (low.step i).here m
    exact Nat.not_lt_of_ge ((low.step i).step j).here m
  have b := (wide v m).2
  have l := b.ray far five pet e h
  exact ⟨v,s,m,l,l.next geo b far five pet⟩

omit [Finite W] in
include geo in
theorem two_directions [Fintype W] (wide : Belts H) (low : SmallBall H 2 p)
    (five : H.degree p = 5) (more : ¬ OneSpoke H p) :
    2 ≤ ((Directions H).filter (UsesDirection R p)).card := by
  classical
  unfold OneSpoke at more
  push Not at more
  obtain ⟨x,y,i,j,l,r,n⟩ := more
  obtain ⟨v,s,h,a,b⟩ := straight_of_light geo wide low five i l
  obtain ⟨w,t,k,c,d⟩ := straight_of_light geo wide low five j r
  have ne : (⟨v,s⟩ : Σ _ : W, W) ≠ ⟨w,t⟩ := by
    intro eq
    cases eq
    exact n (Ray.unique geo a c ((wide v h).2.first _ a.edge.symm))
  apply Finset.one_lt_card.mpr
  exact ⟨⟨v,s⟩, Finset.mem_filter.mpr ⟨mem_directions.mpr ⟨h,a.edge.symm⟩,.inr ⟨x,a,b⟩⟩,
    ⟨w,t⟩,Finset.mem_filter.mpr ⟨mem_directions.mpr ⟨k,c.edge.symm⟩,.inr ⟨y,c,d⟩⟩,ne⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
