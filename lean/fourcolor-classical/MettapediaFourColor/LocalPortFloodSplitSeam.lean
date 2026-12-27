import MettapediaFourColor.LocalPortFloodSplitDirections

/-!
# One lit seam and two unlit positions beside it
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
theorem Window.seam (f : Window H p x) (iso : Isolated H p)
    (px : H.Adj p x) (py : H.Adj p y) (xy : H.Adj x y)
    (xa : H.Adj x a) (ya : H.Adj y a) (other : a ≠ p) (spread : SpreadSites H x) :
    SecondLight H a ∧ ∀ m, H.Adj x m → H.Adj a m → m ≠ y → ¬SecondLight H m := by
  obtain ⟨z,order⟩ := hex_link geo (iso.2 _ px) px
  obtain ⟨l,c,r⟩ := Window.split geo f spread order
  obtain ⟨first,inj,_,list,adj⟩ := order
  obtain ⟨i,rfl⟩ := list _ xy
  obtain ⟨j,rfl⟩ := list _ xa
  have e := (adj 0 i).mp (by rwa [first])
  have g := (adj i j).mp ya
  have n : j ≠ 0 := fun h => other ((congrArg z h).trans first)
  have test : ∀ i j : Index 1, Near 0 i → Near i j → j ≠ 0 →
      (j = 2 ∨ j = 4) ∧ ∀ k, Near j k → k ≠ i → k = 3 := by
    unfold Near
    decide +kernel
  obtain ⟨side,only⟩ := test _ _ e g n
  constructor
  · rcases side with rfl|rfl <;> assumption
  intro m u h o
  obtain ⟨k,rfl⟩ := list _ u
  rw [only k ((adj _ _).mp h) (fun d => o (congrArg z d))]
  exact c

include geo in
theorem split_seam (f : Detached H p) (low : SmallBall H 3 p) (iso : Isolated H p)
    (px : H.Adj p x) (py : H.Adj p y) (xy : H.Adj x y)
    (xa : H.Adj x a) (ya : H.Adj y a) (other : a ≠ p) (spread : SpreadSites H x) :
    SecondLight H a ∧ ∀ m, H.Adj x m → H.Adj a m → m ≠ y → ¬SecondLight H m :=
  Window.seam geo (Detached.window f low px) iso px py xy xa ya other spread

include geo in
theorem around_seam (size : H.degree a = 6) (xa : H.Adj x a) (ya : H.Adj y a)
    (xy : H.Adj x y) (e : H.Adj a s) (xs : ¬ H.Adj x s) (ys : ¬ H.Adj y s) :
    ∃ m, H.Adj a m ∧ H.Adj s m ∧ (H.Adj x m ∧ m ≠ y ∨ H.Adj y m ∧ m ≠ x) := by
  obtain ⟨z,first,_,edge,list,adj⟩ := hex_link geo size xa
  obtain ⟨i,rfl⟩ := list _ ya.symm
  obtain ⟨j,rfl⟩ := list _ e
  have test : ∀ i j : Index 1, Near 0 i → ¬Near 0 j → ¬Near i j →
      ∃ k, Near j k ∧ (Near 0 k ∨ Near i k) := by unfold Near; decide +kernel
  subst x
  obtain ⟨k,link,hit⟩ := test i j ((adj _ _).mp xy) (mt (adj _ _).mpr xs) (mt (adj _ _).mpr ys)
  refine ⟨_,edge k,(adj _ _).mpr link,?_⟩
  rcases hit with h|h
  · exact .inl ⟨(adj _ _).mpr h,fun d => ys (d ▸ (adj _ _).mpr link.flip)⟩
  exact .inr ⟨(adj _ _).mpr h,fun d => xs (d ▸ (adj _ _).mpr link.flip)⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
