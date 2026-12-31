import MettapediaFourColor.StraightRidgeEntry
import MettapediaFourColor.StraightRidgePrice

/-!
# The geometry supplies an admissible walk starting at a gap
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction hiding none
open Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Port.Wheel Parallel Ternary

namespace Ridge
open View

attribute [local instance] Classical.propDecidable
variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

variable (d : G.Dart) (num : G.degree d.fst = n + 5) (high : 7 ≤ G.degree d.fst)
local notation "z" => (places R d : Index n → W)
local notation "x" => (rim R d : Index n → View)
local notation "k" => (spoke R d : Index n → G.Dart)


variable (u : Index n → View)
    (mem : ∀ i, u i ∈ sites)
    (read : ∀ i, (u i).plain = rim R d i)
    (ok : ∀ i, Named G (places R d i) (places R d (i - 1)) (places R d (i + 1))
      (project (rim R d i)) (project (u i)))

def erase (d : G.Dart) (R : Data G) (u : Index n → View) (i : Index n) : Slot :=
  if G.degree (places R d i) ≤ 6 then some (u i) else none

variable (quiet : Quiet G) (head : 7 ≤ G.degree d.snd)
include geo high quiet head
omit [Fintype W] in
theorem cool_code (i : Index n) :
    code (k i) = if G.degree (z i) ≤ 6 then 6 else 7 := by
  have adj := (k i).adj
  rw [spoke_centre] at adj
  have neq := quiet _ high _ d.adj head _ adj
  have lo := geo.minimum_degree (k i).snd
  change _ = if G.degree (k i).snd ≤ 6 then 6 else 7
  split
  · exact (tier_of lo).2.1.mpr (by omega)
  exact (tier_of lo).2.2.mpr (by omega)

include num read mem
omit [Fintype W] in
theorem in_slots [Finite W] (i : Index n) : erase d R u i ∈ slots := by
  unfold erase
  split
  · refine cold (mem i) ?_
    rw [read]
    obtain ⟨a,_,_⟩ := nearby geo d num i
    have c := (nearby geo d num (i-1)).2.1
    rw [sub_add_cancel] at c
    unfold cool
    rw [a,c,rim_clip geo,cool_code geo d high quiet head,
      cool_code geo d high quiet head,cool_code geo d high quiet head]
    split_ifs <;> decide
  exact List.mem_cons_self

include ok in
theorem walk (h : StripRules R) (i : Index n) :
    legal (erase d R u i) (erase d R u (i+1)) := by
  obtain ⟨a,c,_⟩ := nearby geo d num i
  rw [cool_code geo d high quiet head] at a c
  rw [← read, show (u i).plain.a = (u i).a from rfl] at a
  rw [← read, show (u (i+1)).plain.c = (u (i+1)).c from rfl] at c
  unfold erase
  split_ifs with l r r
  · exact shared (mem i) (mem _) (a.trans (ite_eq_left r)) (c.trans (ite_eq_left l))
      (chain geo d num high u mem read ok h i)
  · exact beq_iff_eq.mpr (a.trans (ite_eq_right r))
  · exact beq_iff_eq.mpr (c.trans (ite_eq_right l))
  rfl

end Ridge

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
