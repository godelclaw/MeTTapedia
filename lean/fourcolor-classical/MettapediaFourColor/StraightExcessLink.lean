import MettapediaFourColor.StraightExcessName
import MettapediaFourColor.StraightExcessEntry

/-!
# Joint readings of both ends of a rim edge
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

namespace Excess
open View

attribute [local instance] Classical.propDecidable
variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

variable (d : G.Dart) (num : G.degree d.fst = n + 5) (high : 7 ≤ G.degree d.fst)
local notation "z" => (places R d : Index n → W)
local notation "x" => (rim R d : Index n → View)
local notation "k" => (spoke R d : Index n → G.Dart)

variable (u : Index n → View)
    (ok : ∀ i, Reading R d u i)

/-- A position occupied by another high vertex uses no low-site price. -/
def erase (d : G.Dart) (R : Data G) (u : Index n → View) (i : Index n) : Slot :=
  if G.degree (places R d i) ≤ 6 then some (u i) else none

include ok

omit [Fintype W] in
theorem marking (i : Index n) :
    (project (u i)).l = 4 ↔ (project (u (i + 1))).r = 4 := by
  have b := (ok (i + 1)).name
  rw [add_sub_cancel_right] at b
  rw [(ok i).name.last,b.front]
  constructor <;> rintro ⟨p,hp,e,f⟩ <;> exact ⟨p,hp,f,e⟩

omit [Fintype W] in
theorem in_slots (i : Index n) : erase d R u i ∈ slots := by
  unfold erase
  split
  · exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,(ok i).mem,rfl⟩))
  exact List.mem_cons.mpr (.inl rfl)

include geo
omit [Fintype W] in
theorem width (i : Index n) (sm : G.degree (z i) ≤ 6) :
    (u i).size = code (k i) ∧ (u i).size = G.degree (z i) := by
  rw [← View.size_plain,(ok i).low sm,Ridge.rim_clip geo]
  have lo := geo.minimum_degree (k i).snd
  change G.degree (k i).snd ≤ 6 at sm
  change _ ∧ _ = G.degree (k i).snd
  obtain ⟨a,b,_⟩ := tier_of lo
  unfold code
  omega

include num
omit [Fintype W] in
theorem previous_and_next [Finite W] (i : Index n) (sm : G.degree (z i) ≤ 6) :
    (u i).c = code (k (i-1)) ∧ (u i).a = code (k (i + 1)) := by
  change (u i).plain.c = _ ∧ (u i).plain.a = _
  rw [(ok i).low sm]
  have t := (Ridge.nearby geo d num (i-1)).2.1
  rw [sub_add_cancel] at t
  exact ⟨t,(Ridge.nearby geo d num i).1⟩

include high
theorem chain (h : StripRules R) (i : Index n)
    (l : G.degree (z i) ≤ 6) (r : G.degree (z (i + 1)) ≤ 6) :
    View.Link (u i) (u (i + 1)) := by
  have a := (ok i).name
  have b := (ok (i + 1)).name
  rw [add_sub_cancel_right] at b
  obtain ⟨_,right,shared⟩ := Ridge.nearby geo d num i
  refine ⟨(previous_and_next geo d num u ok i l).2.trans
      (width geo d u ok _ r).1.symm,?_,?_,?_⟩
  · change _ = (u (i + 1)).plain.c
    rw [(ok (i + 1)).low r,right,(width geo d u ok _ l).1]
  · have eq : (u i).l = 4 ↔ (u (i + 1)).r = 4 := marking d u ok i
    by_cases c : (u i).l = 4
    · exact c.trans (eq.mp c).symm
    rw [← (ok i).low l,← (ok _).low r] at shared
    simpa [plain,c,mt eq.mpr c] using shared
  have sa := image_ok (ok i).mem
  have sb := image_ok (ok (i + 1)).mem
  rw [← sa.2.2.1,← sb.2.2.1,← sa.2.2.2.1,← sb.2.2.2.1,a.away,b.away,a.back,b.back]
  exact spaced geo h d num high i

theorem legal_steps (h : StripRules R) (i : Index n) :
    legal (erase d R u i) (erase d R u (i + 1)) := by
  unfold erase
  split_ifs with a b b
  · exact decide_eq_true (chain geo d num high u ok h i a b)
  · apply beq_iff_eq.mpr
    rw [(previous_and_next geo d num u ok _ a).2]
    exact (tier_of (geo.minimum_degree _)).2.2.mpr (Nat.lt_of_not_ge b)
  · apply beq_iff_eq.mpr
    rw [(previous_and_next geo d num u ok _ b).1,add_sub_cancel_right]
    exact (tier_of (geo.minimum_degree _)).2.2.mpr (Nat.lt_of_not_ge a)
  rfl

end Excess

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
