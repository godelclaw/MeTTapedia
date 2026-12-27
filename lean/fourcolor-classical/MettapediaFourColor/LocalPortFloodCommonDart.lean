import MettapediaFourColor.LocalPortFloodSeamProfile

/-!
# Orient an actual common edge in the wheel
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


variable [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R)

include geo in
theorem outside_edge {p y v : W} (five : H.degree p = 5)
    (link : H.Adj p v) (side : H.Adj p y) (along : H.Adj v y) :
    ∃ x, H.Adj p x ∧ H.Adj y x ∧ v ∉ Wheel.core H x := by
  let d : H.Dart := ⟨(p,v),link⟩
  let z (i : Index 0) := petal R d i
  have edge (i j) : H.Adj (z i) (z j) ↔ Near i j :=
    (petal_edge_iff R d geo.cyclic (n := 0) five geo.triangular
      geo.triangle_facial i j).trans (or_congr eq_comm eq_comm)
  obtain ⟨j,h⟩ : ∃ j, z j = y := WheelNeighborhood.covers R d geo.cyclic (n := 5) five side
  have adj : Near 0 j := (edge 0 j).mp (by rwa [h])
  have test : ∀ j : Index 0, Near 0 j → ∃ k : Index 0, Near j k ∧ 0 ≠ k ∧ ¬Near k 0 := by
    unfold Near
    decide
  obtain ⟨k,t,n,f⟩ := test j adj
  refine ⟨z k,petal_adjacent R d _,h ▸ ((edge j k).mpr t),?_⟩
  rintro (eq|e)
  · exact n (petal_injective R d geo.cyclic (n := 0) five eq)
  exact f ((edge k 0).mp e)

include geo in
theorem common_dart {p y x : W} (size : H.degree x = 6)
    (adj : H.Adj p y) (e : H.Adj p x) (f : H.Adj y x) :
    ∃ d : H.Dart, d.fst = x ∧
      ((d.snd = p ∧ petal R d (-(5 : Index 1)) = y) ∨
       (d.snd = y ∧ petal R d (-(5 : Index 1)) = p)) := by
  let d : H.Dart := ⟨(x,p),e.symm⟩
  obtain ⟨i,eq⟩ : ∃ i : Index 1, petal R d i = y :=
    WheelNeighborhood.covers R d geo.cyclic (n := 6) size f.symm
  have pos := (petal_edge_iff R d geo.cyclic (n := 1) size geo.triangular
    geo.triangle_facial 0 i).mp (by rwa [eq])
  rcases pos with rfl|b
  · exact ⟨d,rfl,.inl ⟨rfl,eq⟩⟩
  have i5 : i = 5 := (show ∀ i : Index 1, 0 = i+1 → i = 5 by decide) i b
  subst i
  let a := WheelNeighborhood.around R d (5 : Index 1).val
  refine ⟨a,WheelNeighborhood.around_fst R d _,.inr ⟨eq,?_⟩⟩
  have move := Wheel.shift R geo.cyclic d (n := 1) size 1 5
  exact move

end Flood

end
end FourColor.Augment.Local.Port.Height
