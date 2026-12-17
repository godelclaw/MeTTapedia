import Mettapedia.Combinatorics.WitnessRigidity.TriplePrices

/-!
# The cost of one missing equation on conference powers

On the product of the compressed diagonal alphabets,
a function of signal degree below three per block incurs
an exponential weighted error. An extra degree of deficit
on even powers increases the lower bound sixfold.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace ConferenceSection

open Observation

variable {J : Type*} [Fintype J] [DecidableEq J]

def floorCount (r : ℕ) := (if Even r then 6 else 1) * 2^r

def prices (J : Type*) [Fintype J] [DecidableEq J] (f : (J → Sample) → F) :=
  score ZMod.val (copiesOf J prize) (f - copiesOf J center)

variable {f : (J → Sample) → F} {n : ℕ}

theorem scale_error [Nonempty J] (h : f ∈ localPower J (bits F signal) n)
    (low : n < 3 * Fintype.card J) (par : Even n) :
    floorCount (Fintype.card J) ≤ prices J f := by
  let r := Fintype.card J
  have pos : 0 < r := Fintype.card_pos
  have shrink {m b : ℕ} (e : 6^(r-1) * b ≤ 3^(r-1) * m) :
      2^(r-1) * b ≤ m := by
    rw [show (6:ℕ) = 3*2 by decide,mul_pow,mul_assoc] at e
    exact Nat.le_of_mul_le_mul_left e (by positivity)
  have size : n < 3*r := low
  have aux {d b : ℕ}
      (bound : n ≤ (r-1)*3+d)
      (cost : ∀ g ∈ power (bits F signal) d,
        b ≤ score ZMod.val prize (g - fun x => (-1:F)^(r-1) * center x)) :
      2^(r-1) * b ≤ prices J f :=
    shrink ((residue_cost 3).amplify test_order test_center test_cost cost h bound)
  have pow : 2^r = 2^(r-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel pos]
  change floorCount r ≤ _
  rw [floorCount,pow]
  rcases Nat.even_or_odd r with he|ho
  · rw [ite_eq_left he]
    have o : Odd (r-1) := by rw [Nat.odd_iff]; rw [Nat.even_iff] at he; omega
    rw [Nat.even_iff] at par he
    have le := aux (d := 1) (b := 12) (by omega)
      (fun g hg => by rw [o.neg_one_pow]; exact degree_one_price g hg)
    omega
  rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho),one_mul]
  have e : Even (r-1) := by rw [Nat.even_iff]; rw [Nat.odd_iff] at ho; omega
  exact aux (d := 2) (by omega)
    (fun g hg => by rw [e.neg_one_pow]; exact degree_two_price g hg)

end ConferenceSection

end Mettapedia.Combinatorics.WitnessRigidity
