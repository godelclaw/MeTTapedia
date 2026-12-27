import MettapediaFourColor.LocalPortFloodSoleHighDoubled

/-!
# Locating the second pentagon at the end of a shared position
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
theorem Ray.seat (h : Ray H v s x) (len : H.degree s = 6)
    (seat : Seat R v a s ∨ BackSeat R v a s) (ne : a ≠ v) : H.Adj x a ∧ H.Adj s a := by
  obtain ⟨y,sy,vy,sa,ya⟩ : ∃ y, H.Adj s y ∧ H.Adj v y ∧ H.Adj s a ∧ H.Adj y a := by
    rcases seat with ⟨y,c,e⟩|⟨y,c,e⟩
    · exact ⟨y,e.2.1,c.2.1,e.1,(Corner.rotate R geo.triangular e).1.symm⟩
    exact ⟨y,e.2.1.symm,c.1,(Corner.rotate R geo.triangular e).1.symm,e.1⟩
  refine ⟨?_,sa⟩
  obtain ⟨z,order⟩ := hex_link geo len h.edge.symm
  have eq := h.opposite order
  obtain ⟨first,_,_,list,adj⟩ := order
  obtain ⟨i,rfl⟩ := list _ sy
  obtain ⟨j,rfl⟩ := list _ sa
  have pos : ∀ i j : Index 1, Near 0 i → Near i j → j ≠ 0 → Near 3 j := by
    unfold Near
    decide +kernel
  rw [eq]
  exact (adj _ _).mpr (pos _ _ ((adj _ _).mp (by rwa [first])) ((adj _ _).mp ya)
    (fun u => ne ((congrArg z u).trans first)))

def PairedDirection (H : SimpleGraph W) [H.LocallyFinite] (v s : W) :=
  ∃ x p a, Ray H v s x ∧ Ray H s x p ∧ H.degree p = 5 ∧
    H.degree a = 5 ∧ H.Adj x a ∧ H.Adj s a

omit [Finite W] in
include geo in
theorem paired_seat [Fintype W] (belt : Belt H v) (high : 7 ≤ H.degree v)
    (h : s ∈ DoubledPositions H v (Seat R v)) : PairedDirection H v s := by
  obtain ⟨_,⟨a,ma,sa⟩,p,mp,x,l,r⟩ := Finset.mem_filter.mp h
  have d : a ≠ v := by rintro rfl; omega
  exact ⟨x,p,a,l,r,mp,ma,Ray.seat geo l (belt.first s l.edge.symm) (.inl sa) d⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
