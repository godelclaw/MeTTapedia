import Mathlib.NumberTheory.Bertrand
import Mettapedia.Combinatorics.WitnessRigidity.PrimeTableRatio

/-!
# Choosing the prime for any accuracy and number of doubled variables
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
open Finset CrossRead
open scoped Classical

noncomputable section

variable {b k q p w s m r : ℕ}

def cap (s b : ℕ) := s*(8*b+12)

theorem choose (hs : 1 ≤ s) (hb : b < q) (hq : q ≤ 2*b) :
    ∃ p : ℕ, p.Prime ∧ q < p ∧ 3 < p ∧ s*(2*(q+2)+2) ≤ p ∧ p ≤ cap s b ∧
      3*b+2 ≤ WalkMix.width p ∧ 2*margin p q ≤ p*WalkMix.width p := by
  let t := s*(2*(q+2)+2)
  have he : 2*(q+2)+2 ≤ t := Nat.le_mul_of_pos_left _ hs
  obtain ⟨p,hp,ht,hu⟩ := Nat.exists_prime_lt_and_le_two_mul t (by omega)
  refine ⟨p,hp,by omega,by omega,ht.le,?_,?_,?_⟩
  · apply hu.trans
    unfold cap t
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  · exact le_trans (by omega) (wide hp.pos)
  rw [margin,← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem sizes (hb : b < q) (hk : k ≤ b) (hq : q < p) (hu : p ≤ cap s b)
    (hw : 3*b+2 ≤ WalkMix.width p) (hm : m = (b+k+p*WalkMix.width p)*(q*p^2)+(b+2)) :
    b+k+p*WalkMix.width p+b ≤ 8*(cap s b)^10 ∧ m ≤ 8*(cap s b)^13 ∧
      m ≤ ((p+1)*WalkMix.width p)*(q*p^2) := by
  have hp : 0 < p := by omega
  have he := states hb hk hw hm hp
  exact ⟨(length_bound hp hw hk).trans (by gcongr),(size_bound hq he).trans (by gcongr),he⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
