import MettapediaFourColor.LocalPortFloodFourthGain

/-!
# A straight path of length three is determined by its first step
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

omit [Finite W] [H.LocallyFinite] in
theorem Ray.opposite (a : Ray H v s x)
    {z} (order : HexLink H s v z) : x = z 3 := by
  obtain ⟨first,_,edge,list,adj⟩ := order
  obtain ⟨i,rfl⟩ := list _ a.stem.symm
  subst v
  have off : i ≠ 0 := fun h => a.far (.inl (congrArg z h.symm))
  have miss : ¬Near i 0 := fun h => a.far (.inr ((adj _ _).mpr h))
  have skip (j) (l : Near i j) (r : Near 0 j) : False :=
    (edge j).ne (a.one _ ((adj _ _).mpr l) ((adj _ _).mpr r)).symm
  have test : ∀ i : Index 1, i ≠ 0 → ¬Near i 0 →
      (∀ j, Near i j → Near 0 j → False) → i = 3 := by unfold Near; decide +kernel
  exact congrArg z (test _ off miss skip)

include geo in
theorem Ray.unique (a : Ray H v s x) (b : Ray H v s y)
    (len : H.degree s = 6) : x = y := by
  obtain ⟨z,order⟩ := hex_link geo len a.edge.symm
  exact (a.opposite order).trans (b.opposite order).symm

def StraightThree (H : SimpleGraph W) (v s p : W) :=
  ∃ x, Ray H v s x ∧ Ray H s x p

include geo in
theorem StraightThree.unique (belt : Belt H v) (a : StraightThree H v s p)
    (b : StraightThree H v s w) : p = w := by
  obtain ⟨x,l,r⟩ := a
  obtain ⟨y,c,d⟩ := b
  obtain rfl := Ray.unique geo l c (belt.first _ l.edge.symm)
  exact Ray.unique geo r d (belt.single _ _ l.stem l.edge l.far l.one)

end Flood

end
end FourColor.Augment.Local.Port.Height
