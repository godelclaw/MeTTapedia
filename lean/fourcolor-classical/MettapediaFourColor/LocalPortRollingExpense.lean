import MettapediaFourColor.LocalPortRollingPassage

/-!
# Cost of a tree in one fixed class of exterior colourings
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

namespace Passage
open Triple (Blocked dart rate Lead)
variable {W : Type} {G : SimpleGraph W} {R : Data G} [G.LocallyFinite]
  {P : (W → Ink) → Prop} {S : W → Prop} {e a b : G.Dart} {n : ℕ}


variable {A : Finset G.Dart} {useStrips : Bool} {i : ℚ}
  [Fintype W] [DecidableEq W]

theorem Strip.limit (path : Strip G S e a n) (pass : Current.Passed) (plane : Plane R)
    (blocked : Blocked R S P) :
    (rate P e : ℚ) ≤ (52 / 59 : ℚ)^n * rate P a := by
  have cmp : (59 : ℚ)^n * rate P e ≤ (52 : ℚ)^n * rate P a := by
    exact_mod_cast path.count pass plane blocked
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact cmp

theorem Tree.cost (back : Tree R S A useStrips e i)
    (disk : Disks R) (cuts : Moment.Opposite.Cuts R)
    (strip : useStrips = true → Current.Passed ∧ Plane R)
    (blocked : Blocked R S P) {M : ℤ} (cap : ∀ t ∈ A, rate P t ≤ M) :
    (rate P e : ℚ) ≤ i * M := by
  induction back with
  | leaf mem => rw [one_mul]; exact_mod_cast cap _ mem
  | via link _ ih => exact le_trans (by exact_mod_cast link.compare blocked) ih
  | @six h r i j rim sh _ _ l m =>
    have eq := blocked.balance sh rim
    have low : 0 ≤ Moment.count P G h (r 1) := Moment.nonneg
    have g : rate P (dart (rim.spoke 0)) ≤ rate P (dart (rim.spoke 3)) +
        rate P (dart (rim.spoke 4)) := (le_add_of_nonneg_right low).trans eq.le
    rw [add_mul]
    exact le_trans (by exact_mod_cast g) (add_le_add l m)
  | @pair h x y z i j sh deg hx hy hz ne _ _ l m =>
    have pos : 0 ≤ toll G y z := by unfold toll; split <;> norm_num
    rw [mul_assoc, add_mul]
    exact (two_spokes blocked sh deg hx hy hz ne).trans
      (mul_le_mul_of_nonneg_left (add_le_add l m) pos)
  | @seven h r i j k l rim sh _ _ _ _ a b c d =>
    have h : rate P (dart (rim.spoke 0)) ≤ rate P (dart (rim.spoke 2)) +
        rate P (dart (rim.spoke 3)) + rate P (dart (rim.spoke 4)) + rate P (dart (rim.spoke 5)) :=
      Through.spokes rim blocked.atlas.geo.triangular (disk rim) (blocked.at_one sh) blocked.no
    simp only [add_mul]
    exact le_trans (by exact_mod_cast h) (add_le_add (add_le_add (add_le_add a b) c) d)
  | @fork e a b i j f _ _ l r =>
    have eq : 3 * (rate P e : ℚ) ≤ rate P a + (rate P b : ℚ) := by
      exact_mod_cast f.grow blocked
    linarith
  | @send e a i f _ r =>
    have eq : 9 * (rate P e : ℚ) ≤ 4 * (rate P a : ℚ) := by
      exact_mod_cast f.grow cuts blocked
    linarith
  | @bend e a i f _ r =>
    have eq : 5 * (rate P e : ℚ) ≤ 4 * (rate P a : ℚ) := by
      exact_mod_cast f.grow cuts blocked
    linarith
  | stretch on link _ ih =>
    rw [mul_assoc]
    exact (link.limit (strip on).1 (strip on).2 blocked).trans
      (mul_le_mul_of_nonneg_left ih (by positivity))

end Passage

end
end FourColor.Augment.Local.Port.Dual.Rolling
