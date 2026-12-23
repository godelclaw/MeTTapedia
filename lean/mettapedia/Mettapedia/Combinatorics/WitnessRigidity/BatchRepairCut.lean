import Mettapedia.Combinatorics.WitnessRigidity.PathRepairRevision

/-!
# A pair of consecutive bottleneck values in every even prefix
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BatchRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}


def outside (a t : ℤ) := (max 0 (max (a-t) (t-(a+1)))).toNat

theorem cut_pair (a x y z : ℤ) :
    outside a x + 1 ≤ (y-2*x).natAbs + (z-2*y).natAbs + outside (4*a+1) z := by
  unfold outside
  omega

theorem interval (r : ℕ) (x : Clock) :
    r ≤ bill (2*r) x + outside (target (2*r)) (x (2*r)) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [Nat.mul_succ,target,bill_next,bill_next]
    change r+1 ≤ bill (2*r) x + (x (2*r+1)-2*x (2*r)).natAbs +
      (x (2*r+1+1)-2*x (2*r+1)).natAbs +
      outside (4*target (2*r)+1) (x (2*r+1+1))
    have hh := cut_pair (target (2*r)) (x (2*r)) (x (2*r+1)) (x (2*r+1+1))
    omega

def lower (r : ℕ) (x : Clock) := x (2*r) ≤ target (2*r)

theorem left_slack (hx : lower r x) :
    (r:ℤ) + x (2*r) ≤ bill (2*r) x + target (2*r) := by
  have hh := interval r x
  unfold lower at hx
  unfold outside at hh
  omega

theorem right_slack (hx : ¬ lower r x) :
    (r:ℤ) + target (2*r) + 1 ≤ bill (2*r) x + (x (2*r):ℤ) := by
  have hh := interval r x
  unfold lower at hx
  unfold outside at hh
  omega

end Mettapedia.Combinatorics.WitnessRigidity.BatchRepair
