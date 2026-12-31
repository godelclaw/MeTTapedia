import MettapediaFourColor.StraightIsolatedWalk

/-!
# Reading the sequence of degrees as a circular binary word
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Port.Wheel Parallel Ternary


namespace Transfer
open Fin.NatCast

abbrev Pattern (n : ℕ) := Index n → Bool

variable {n : ℕ}

def encode (y : Pattern n) : ℕ := (BitVec.ofBoolListLE (List.ofFn y)).toNat

def see (n a : ℕ) : Pattern n := fun i => a.testBit i.val

theorem limit (y : Pattern n) : encode y < 2^(n + 5) := by
  simpa [encode] using (BitVec.ofBoolListLE (List.ofFn y)).isLt

theorem decode (y : Pattern n) : see n (encode y) = y := by
  funext i
  change (BitVec.ofBoolListLE (List.ofFn y)).getLsbD i.val = _
  rw [BitVec.getLsbD_ofBoolListLE]
  simp only [List.getD, List.getElem?_ofFn, i.isLt, dite_eq_left, Option.getD_some]

def move (y : Pattern n) (k : Index n) : Pattern n := fun i => y (k + i)

def ring (u : Index n → View) : Pattern n := fun i => !((u i).size == 5)

def digitAt (d a i : ℕ) := (a.testBit (i % d)).toNat

def triple (d a i : ℕ) :=
  4 * digitAt d a (i+d-1) + 2 * digitAt d a i + digitAt d a (i + 1)

theorem slots (u : Index n → View) (e : ∀ i, View.Link (u i) (u (i + 1)))
    (a : ℕ) (s : see n a = ring u) (k : ℕ) :
    tag (u k) = triple (n + 5) a k := by
  have b (j : ℕ) : digitAt (n + 5) a j = digit (u j).size := by
    have := congrFun s (j : Index n)
    unfold see ring at this
    unfold digitAt
    rw [← Fin.val_natCast, this]
    by_cases h : (u (j : Index n)).size = 5 <;> simp [h,digit]
  have p := e (↑(k+(n + 5)-1) : Index n)
  have w : (↑(k+(n + 5)-1) : Index n) + 1 = k := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega),Nat.cast_add]
    simp
  rw [w] at p
  have j := (e (k : Index n)).1
  rw [tag,triple,b,b,b,p.2.1,j,Nat.cast_add_one]

theorem close_ring (M : Machine) (u : Index n → View)
    (sup : ∀ i, M.Supports (u i) (u (i + 1))) (travel : ∀ i, View.Link (u i) (u (i + 1)))
    (a : ℕ) (s : see n a = ring u) (lo : 7 ≤ n + 5) (hi : n + 5 ≤ 12)
    (ok : M.closes (triple (n + 5) a) (n + 5)) :
    (∑ i, View.bill (u i) (u (i + 1))) + 216 ≤ 36 * ((n:ℤ)+5) := by
  have t := M.circuit (triple (n + 5) a) (fun j => u j)
    (fun j => by simpa using sup (j : Index n)) (slots u travel a s) (n + 5) lo hi
    (by simp) ok
  rw [← Fin.sum_univ_eq_sum_range] at t
  simpa using t

end Transfer


end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
