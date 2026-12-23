import Mettapedia.Combinatorics.WitnessRigidity.PathRepairUnit
import Mettapedia.Combinatorics.WitnessRigidity.PathRepairDeadline

/-!
# An explicit retention for every in-range clock vector
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
open JointTest LayerTransport DiagonalRepair ObservationLaw
variable {n m k b h : ℕ} {u v : DiagonalRepair.State n} {x y : Clock}


def stock (k : ℕ) (x : Clock) (a : Bool) (w : World n) : ℤ :=
  if w.1 = 0 then (if w.2.1 = a then k else (k:ℤ) - x 0)
  else if w.2.1 = a then x w.1.val else 0

def inventory (k : ℕ) (x : Clock) (a : Bool) (w : World n) : ℝ :=
  (stock k x a w:ℝ) / ↑(entries n*k)

def realize (n k : ℕ) (x : Clock) : DiagonalRepair.State n :=
  (inventory k x false,inventory k x true)

def Inside (n k : ℕ) (x : Clock) := ∀ j ≤ n, 0 ≤ x j ∧ x j ≤ full k j

theorem size (n : ℕ) (hk : 0 < k) : (0:ℝ) < ↑(entries n*k) :=
  Nat.cast_pos.mpr (Nat.mul_pos (entries_pos n) hk)

theorem exact_inventory (hk : 0 < k) (x : Clock) (a : Bool) (w : World n) :
    (↑(entries n*k):ℝ)*inventory k x a w = (stock k x a w:ℝ) := by
  rw [inventory,mul_div_cancel₀ _ (size n hk).ne']

theorem raw (k : ℕ) (x : Clock) (l : Level n) (a : Bool) (t : Fin 3) :
    stock k x false (l,a,t) - stock k x true (l,a,t) =
      if a then -x l.val else x l.val := by
  by_cases hl : l = 0
  · subst l
    cases a <;> simp [stock]
  cases a <;> simp [stock,hl]

theorem reads (n : ℕ) (hk : 0 < k) (x : Clock) :
    Encodes (entries n*k) (realize n k x) x := by
  intro l a t
  simp only [realize,change,mul_sub,exact_inventory hk,← Int.cast_sub,raw]
  split <;> simp

theorem shifts (n k : ℕ) (x : Clock) :
    Flat (realize n k x).1 (realize n k x).2 := by
  intro l a t
  simp only [realize,change,inventory,← sub_div,← Int.cast_sub,raw]
  cases a <;> simp [neg_div]

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
