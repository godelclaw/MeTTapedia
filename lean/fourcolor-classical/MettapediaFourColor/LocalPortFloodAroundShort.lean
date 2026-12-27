import MettapediaFourColor.LocalPortFloodClearAt

/-!
# Two clear openings can meet at a pentagon too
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


abbrev PentagonLink (H : SimpleGraph W) (x p : W) (z : Index 0 → W) :=
  z 0 = p ∧ Function.Injective z ∧ (∀ i, H.Adj x (z i)) ∧
  (∀ a, H.Adj x a → ∃ i, z i = a) ∧ (∀ i j, H.Adj (z i) (z j) ↔ Near i j)

include geo in
theorem pentagon_link (size : H.degree x = 5) (px : H.Adj p x) :
    ∃ z, PentagonLink H x p z := by
  let d : H.Dart := ⟨(x,p),px.symm⟩
  exact ⟨petal R d,rfl,petal_injective R d geo.cyclic (n := 0) size,petal_adjacent R d,
    fun _ e => WheelNeighborhood.covers R d geo.cyclic (n := 5) size e,
    fun i j => (petal_edge_iff R d geo.cyclic (n := 0) size geo.triangular
      geo.triangle_facial i j).trans (or_congr eq_comm eq_comm)⟩

include geo in
theorem around_short_seam (size : H.degree a = 5) (xa : H.Adj x a) (ya : H.Adj y a)
    (xy : H.Adj x y) (e : H.Adj a s) (xs : ¬ H.Adj x s) (ys : ¬ H.Adj y s) :
    ∃ m, H.Adj a m ∧ H.Adj s m ∧ (H.Adj x m ∧ m ≠ y ∨ H.Adj y m ∧ m ≠ x) := by
  obtain ⟨z,first,_,edge,list,adj⟩ := pentagon_link geo size xa
  obtain ⟨i,rfl⟩ := list _ ya.symm
  obtain ⟨j,rfl⟩ := list _ e
  have test : ∀ i j : Index 0, Near 0 i → ¬Near 0 j → ¬Near i j →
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
