import MettapediaFourColor.StraightExcessLift
import MettapediaFourColor.StraightExcessDebit
import MettapediaFourColor.StraightIsolatedLocal

/-!
# Move a discount across one site of the same wheel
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

open Incidence

attribute [local instance] Classical.propDecidable
variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

variable (d : G.Dart) (num : G.degree d.fst = n + 5) (high : 7 ≤ G.degree d.fst)
local notation "z" => (places R d : Index n → W)
local notation "x" => (rim R d : Index n → View)
local notation "k" => (spoke R d : Index n → G.Dart)

variable (u : Index n → View)
    (ok : ∀ i, Reading R d u i)
variable (h : StripRules R) (alone : ¬Touch G d.fst)

include geo num high ok h alone in
theorem calm :
    net R d.fst + 12 * arrivals G d.fst + 216 ≤ 36 * G.degree d.fst := by
  have sm (i : Index n) : G.degree (z i) ≤ 6 := by
    have e := (k i).adj
    rw [spoke_centre] at e
    exact le_of_not_gt fun t => alone ⟨_,e,t⟩
  have walk (i) := chain geo d num high u ok h i (sm _) (sm _)
  have leftSize (i : Index n) : (u i).c = (u (i-1)).size := by
    have r := (walk (i-1)).2.1
    rw [sub_add_cancel] at r
    exact r.symm
  have mem (i : Index n) : u i ∈ isolated := by
    refine List.mem_filter.mpr ⟨(ok i).mem,?_⟩
    rw [leftSize,(walk i).1,(width geo d u ok _ (sm _)).2,(width geo d u ok _ (sm _)).2]
    simp only [bne_iff_ne,Bool.and_eq_true]
    exact ⟨ne_of_lt (lt_of_le_of_lt (sm _) (by decide)),
      ne_of_lt (lt_of_le_of_lt (sm _) (by decide))⟩
  have mask5 (i) (t : masked (u i)) : (u i).size = 5 := by
    simp only [masked,Bool.and_eq_true,beq_iff_eq] at t
    simp [View.size,t.1.1]
  have pre (i) : left (u i) (masked (u (i-1))) := by
    intro t
    have a := (walk (i-1)).2.2.1
    rw [sub_add_cancel] at a
    exact ⟨(leftSize i).trans (mask5 _ t),
      a.symm.trans ((image_ok (ok _).mem).2.2.2.2.2 t).1⟩
  have post (i) : right (u i) (masked (u (i + 1))) := by
    intro t
    exact ⟨(walk i).1.trans (mask5 _ t),
      (walk i).2.2.1.trans ((image_ok (ok _).mem).2.2.2.2.2 t).2⟩
  let v (i) := extend (u i) (masked (u (i-1))) (masked (u (i + 1)))
  let r (i) := reserve (u i) (masked (u (i-1))) (masked (u (i + 1)))
  have travel (i) : View.Link (v i) (v (i + 1)) ∧
      weight (erase d R u i) (erase d R u (i + 1)) ≤
        View.bill (v i) (v (i + 1)) + r i - r (i + 1) := by
    simp only [v,r,add_sub_cancel_right,erase,sm,↓reduceIte]
    exact pair (mem i) (mem (i + 1)) (walk i) (pre i) (post (i + 1))
  have sizes (i) (f : (v i).size = 5) : G.degree (z i) = 5 := by
    rw [← (width geo d u ok _ (sm _)).2,← View.size_plain]
    exact (image_ok (ok i).mem).2.1 f
  have old := conservative_bill geo h d num high v alone sizes
    (fun i => member (mem i) (pre i) (post i)) (fun i => (travel i).1)
  have t := Finset.sum_le_sum (s := Finset.univ) fun i _ => (travel i).2
  have shift : (∑ i, r (i + 1)) = ∑ i, r i := Equiv.sum_comp (Equiv.addRight 1) r
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,shift,add_sub_cancel_right] at t
  have := estimate geo d num high u ok h
  omega

end Excess

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
