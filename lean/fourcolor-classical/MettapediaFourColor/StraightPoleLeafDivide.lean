import MettapediaFourColor.StraightPoleLeafClaim

/-!
# The two ends of a heptagon edge divide fifteen
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open Port.Dual.Moment Fin.NatCast

open EndCount

namespace LeafPay

include geo in
theorem outside (ab : G.Adj a b) (pb : G.Adj p b) (da : G.degree a = 7) :
    ∃ t, Across G p a b t := by
  let _ := Fintype.ofFinite W
  let d : G.Dart := ⟨(a,b),ab⟩
  have num : G.degree d.fst = 2+5 := da
  have first : G.Adj b (places R d (1 : Index 2)) := places_adj geo d num 0
  have last : G.Adj b (places R d (6 : Index 2)) := (places_adj geo d num 6).symm
  have diff : places R d (6 : Index 2) ≠ places R d (1 : Index 2) := places_ne geo d num 6
  by_cases h : p = places R d (1 : Index 2)
  · exact ⟨_,ab,pb,petal_adjacent R d _,last,fun he => diff (he.symm.trans h)⟩
  exact ⟨_,ab,pb,petal_adjacent R d _,first,h⟩

omit [Finite W] in
theorem premium (dp : G.degree p = 5) (da : G.degree a = 7) (db : G.degree b = 7)
    (across : Across G p a b t) (pa : Bump G p a) (pb : Bump G p b) :
    10 ≤ pay G p a :=
  enough dp da (by decide)
    (.inr (.inr ⟨b,t,across,db,.inl ⟨pa,.inr ⟨pb,rfl⟩⟩⟩))

include geo in
theorem divide (dp : G.degree p = 5) (pa : G.Adj p a) (pb : G.Adj p b)
    (ab : G.Adj a b) (da : G.degree a = 7) (db : G.degree b = 7) (front : Bump G p a) :
    (if Bump G p b then 20 else 15) ≤ pay G p a + pay G p b := by
  obtain ⟨t,cross⟩ := outside geo ab pb da
  have back : Across G p b a t := ⟨ab.symm,pa,cross.far,cross.outer,cross.ne⟩
  split
  next rear =>
    exact Nat.add_le_add (premium dp da db cross front rear) (premium dp db da back rear front)
  next rear =>
    have bounds := share_bounds (tag G t)
    have l : share (tag G t) ≤ pay G p a := enough dp da (by omega)
      (.inr (.inr ⟨b,t,cross,db,.inl ⟨front,.inl rfl⟩⟩))
    have r : 15 - share (tag G t) ≤ pay G p b := enough dp db (by omega)
      (.inr (.inr ⟨a,t,back,da,.inr ⟨rear,front,rfl⟩⟩))
    omega

end LeafPay

end
end FourColor.Augment.Local.Straight.Surround
