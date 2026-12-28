import MettapediaFourColor.LocalPortArcSupply
import MettapediaFourColor.LocalPortSeamRestore

/-!
# Internal seam positions after exposing one petal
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

theorem tracks : Tracks E b := by
  intro j
  obtain ⟨i,_,c⟩ := forward a geo d degree profile j
  exact ⟨off a geo d degree profile _,off a geo d degree profile _,
    (Corner.rotate R geo.triangular c).1.symm⟩

theorem interior (i : Index n) {j : ℕ} (count : Row.count O.width i.val = j)
    (lo : 0 < j) (hi : j < s) :
    b (atSlot j) = z (L.start i) ∧
    b (atSlot j - 1) = z (L.start i - 1) ∧
    b (atSlot j + 1) = z (L.start i + 1) ∧
    ¬ G.Adj H (z (L.start i)) := by
  have eq : L.start i = (j : Fin k) := by
    rw [a.fits.start, a.count i.val (by omega),count]
  have sub : atSlot (s := s) j - 1 = atSlot (j-1) := by
    rw [sub_eq_iff_eq_add,at_next,Nat.sub_add_cancel lo]
  have prev : (j : Fin k) - 1 = ((j-1 : ℕ) : Fin k) := by
    rw [sub_eq_iff_eq_add,← Nat.cast_succ, show (j-1).succ = j by omega]
  rw [eq,sub,prev,at_next,at_slot _ _ (by omega),at_slot _ _ (by omega),
    at_slot _ _ (by omega),Nat.cast_succ]
  have val : (j : Fin k).val = j := by
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (hi.trans a.lt)]
  exact ⟨rfl,rfl,rfl,avoids a geo d degree profile (by omega) (by omega)⟩

end Arc
end
end FourColor.Augment.Local.Port.Wheel
