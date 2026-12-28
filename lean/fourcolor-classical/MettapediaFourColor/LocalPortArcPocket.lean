import MettapediaFourColor.LocalPortArcInterior

/-!
# The moving seam remains legal when the last petal stays outside
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {n k s : ℕ} [NeZero k]
namespace Arc
open RimStep

variable {O : Layout n (s + 2)} {L : Layout n k} (a : Align O L)
  {V : Type} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : Index n, G.degree (petal R d (-i)) = L.width i + 4)

local notation "z" => L.z geo d degree profile a.order
local notation "H" => petal R d (-(last n))
local notation "b" => shrink (s := s) H z

local notation "E" => graph G d.fst H

theorem pocket (i : Index n) {j : ℕ} (count : Row.count O.width i.val = j)
    (lo : 0 < j) (hi : j < s) (five : G.degree (z (L.start i)) = 5) :
    ∃ t, Pocket E b (atSlot j) t ∧ (E).Adj (b (atSlot j - 1)) t ∧
      (E).Adj t (b (atSlot j + 1)) := by
  obtain ⟨mid,prev,next,clear⟩ := interior a geo d degree profile i count lo hi
  obtain ⟨t,P,left,right⟩ := L.pocket geo d degree profile a.order i five
  have keep {u v} (h : (puncture G d.fst).Adj u v) : (E).Adj u v :=
    ⟨fun f => h.1 f.1,fun f => h.2.1 f.1,h.2.2⟩
  refine ⟨t,⟨⟨fun _ h => distinct a geo d degree profile h,?_⟩,
    tracks a geo d degree profile,?_⟩,?_,?_⟩
  · rw [mid]
    exact keep P.edge
  · intro x hx
    rw [mid] at hx
    have ne : x ≠ H := by
      rintro rfl
      exact clear hx.2.2.symm
    rw [prev,next]
    exact P.neighbours x ⟨P.edge.1,outside_hub d hx.2.1 ne,hx.2.2⟩
  · rw [prev]
    exact keep left
  · rw [next]
    exact keep right

end Arc
end
end FourColor.Augment.Local.Port.Wheel
