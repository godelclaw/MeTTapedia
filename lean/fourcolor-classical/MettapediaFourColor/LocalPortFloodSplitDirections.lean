import MettapediaFourColor.LocalPortFloodBlankMiddle

/-!
# The three available positions in a hexagonal link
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

def SecondLight (H : SimpleGraph W) [H.LocallyFinite] (a : W) :=
  ∃ s, H.Adj a s ∧ Lit H s

omit [Finite W] in
theorem SmallBall.not_second (h : SmallBall H 3 p) (e : a ∈ Wheel.core H p) :
    ¬SecondLight H a := by
  rintro ⟨s,t,l⟩
  apply h.unlit _ l
  rcases e with rfl|u
  · exact .inl (.inr t)
  exact .inr ⟨a,u,t⟩

abbrev HexLink (H : SimpleGraph W) (x p : W) (z : Index 1 → W) :=
  z 0 = p ∧ Function.Injective z ∧ (∀ i, H.Adj x (z i)) ∧
  (∀ a, H.Adj x a → ∃ i, z i = a) ∧ (∀ i j, H.Adj (z i) (z j) ↔ Near i j)

include geo in
theorem hex_link (size : H.degree x = 6) (px : H.Adj p x) :
    ∃ z, HexLink H x p z := by
  let d : H.Dart := ⟨(x,p),px.symm⟩
  exact ⟨petal R d,rfl,petal_injective R d geo.cyclic (n := 1) size,petal_adjacent R d,
    fun _ e => WheelNeighborhood.covers R d geo.cyclic (n := 6) size e,
    fun i j => (petal_edge_iff R d geo.cyclic (n := 1) size geo.triangular
      geo.triangle_facial i j).trans (or_congr eq_comm eq_comm)⟩

structure Window (H : SimpleGraph W) [H.LocallyFinite] (p x : W) : Prop where
  low : SmallBall H 2 x
  off : ∀ a, H.Adj x a → a ∈ Wheel.core H p → ¬SecondLight H a
  apart : SeparateSteps H (H.Adj x)

omit [Finite W] in
theorem Detached.window (f : Detached H p) (low : SmallBall H 3 p) (px : H.Adj p x) :
    Window H p x :=
  ⟨low.step px,fun _ _ => low.not_second,fun {_ _ _ _} e h =>
    f (.inr ⟨x,px,e⟩) (.inr ⟨x,px,h⟩)⟩

omit [Finite W] in
include geo in
theorem Window.split (f : Window H p x)
    (spread : SpreadSites H x) {z} (order : HexLink H x p z) :
    SecondLight H (z 2) ∧ ¬SecondLight H (z 3) ∧ SecondLight H (z 4) := by
  obtain ⟨s,t,ne,miss,⟨_,⟨a,u,c⟩,l⟩,⟨_,⟨b,w,d⟩,r⟩⟩ := spread
  obtain ⟨first,_,edge,list,adj⟩ := order
  obtain ⟨i,rfl⟩ := list a u
  obtain ⟨j,rfl⟩ := list b w
  have two (i) : H.Adj x (z i) := edge i
  have ha : SecondLight H (z i) := ⟨s,c,l⟩
  have hb : SecondLight H (z j) := ⟨t,d,r⟩
  have only (i) (m : SecondLight H (z i)) : i = 2 ∨ i = 3 ∨ i = 4 := by
    have clean : z i ∉ Wheel.core H p := fun e => f.off _ (edge i) e m
    have off : i ≠ 0 := fun h => clean (.inl ((congrArg z h).trans first))
    have skip : ¬Near 0 i := fun h => clean (.inr (first ▸ (adj 0 i).mpr h))
    exact (by unfold Near; decide : ∀ a : Index 1, a ≠ 0 → ¬Near 0 a →
      a = 2 ∨ a = 3 ∨ a = 4) i off skip
  obtain ⟨ab,away⟩ := f.apart (two i) (two j) c d l r ne miss
  have sep : i ≠ j := fun h => ab (congrArg z h)
  have no : ¬Near i j := mt (adj _ _).mpr away
  have cases : i = 2 ∧ j = 4 ∨ i = 4 ∧ j = 2 := by
    rcases only _ ha with rfl|rfl|rfl <;> rcases only _ hb with rfl|rfl|rfl <;>
      first | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩ | exact (sep rfl).elim |
        exact (no (by unfold Near; decide)).elim
  have blank := SeparateSteps.middle geo (x := x) f.apart (two i) (two j) (two 3) c d l r ne miss
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨ha,?_,hb⟩
    rintro ⟨k,e,q⟩
    exact blank ((adj _ _).mpr (by unfold Near; decide)) ((adj _ _).mpr (by unfold Near; decide))
      u w (fun _ v => f.low.dark (.inr v)) f.low k e q
  refine ⟨hb,?_,ha⟩
  rintro ⟨k,e,q⟩
  exact blank ((adj _ _).mpr (by unfold Near; decide)) ((adj _ _).mpr (by unfold Near; decide))
    u w (fun _ v => f.low.dark (.inr v)) f.low k e q

omit [Finite W] in
include geo in
theorem split_directions (f : Detached H p) (low : SmallBall H 3 p)
    (px : H.Adj p x) (spread : SpreadSites H x) {z} (order : HexLink H x p z) :
    SecondLight H (z 2) ∧ ¬SecondLight H (z 3) ∧ SecondLight H (z 4) :=
  Window.split geo (Detached.window f low px) spread order

end Flood

end
end FourColor.Augment.Local.Port.Height
