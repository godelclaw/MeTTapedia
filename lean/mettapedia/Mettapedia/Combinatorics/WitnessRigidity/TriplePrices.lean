import Mettapedia.Combinatorics.WitnessRigidity.OmittedSymbols

/-!
# Two local error bounds on the twenty triples

To cancel the value at zero in a contraction, the other
coefficients must pay at least two in degree two. In degree
one the least nonnegative residues for a specified sign
give the stronger lower bound of twelve.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace ConferenceSection

open Observation

variable {g : Sample → F}

def errorSum (g : Sample → F) := ∑ i : Fin 20, (g (some i)).val

theorem score_eq (a : F) :
    score ZMod.val prize (g - fun x => a * center x) =
      12 * (g none - a).val + errorSum g := by
  simp [score,Fintype.sum_option,prize,center,errorSum]

theorem score_large {a : F} (h : g none ≠ a) :
    12 ≤ score ZMod.val prize (g - fun x => a * center x) := by
  rw [score_eq]
  have pos : 0 < (g none - a).val := Nat.pos_of_ne_zero fun e =>
    sub_ne_zero.mpr h ((ZMod.val_eq_zero _).mp e)
  omega

theorem degree_two_price (g : Sample → F) (h : g ∈ power (bits F signal) 2) :
    2 ≤ score ZMod.val prize (g - fun x => 1 * center x) := by
  by_cases e : g none = 1
  swap
  · exact (show 2 ≤ 12 by decide).trans (score_large e)
  have he (c : Fin 6) : 1 ≤ ∑ i : Fin 20, (test c (some i)).val * (g (some i)).val := by
    have hz := test_zero c h
    rw [Observation.pair,Fintype.sum_option,e,test,mul_one] at hz
    have z : ∑ i : Fin 20, test c (some i) * g (some i) = 1 :=
      (neg_add_eq_zero.mp hz).symm
    have b := (residue_cost 3).pair_le (fun i : Fin 20 => test c (some i))
      (fun i => g (some i))
    rw [Observation.pair,z] at b
    rw [ZMod.val_one'' (show 3 ≠ 1 by decide)] at b
    exact b
  have b := sum_le_sum (s := univ) (fun c _ => he c)
  rw [sum_const_nat (fun _ _ => rfl),card_univ,Fintype.card_fin,sum_comm] at b
  have bo : 6 ≤ ∑ i : Fin 20, 3 * (g (some i)).val := by
    refine b.trans (sum_le_sum fun i _ => ?_)
    rw [← sum_mul]
    exact Nat.mul_le_mul_right _ (test_cost (some i))
  rw [← mul_sum] at bo
  rw [score_eq,errorSum]
  omega

def burden (a : Fin 6 → F) :=
  ∑ i : Fin 20, (-1 + ∑ j ∈ signal (some i), a j).val

set_option maxHeartbeats 1500000 in
theorem burden_ge (a : Fin 6 → F) : 12 ≤ burden a := by
  have check : ∀ b c d e f : F, 12 ≤ burden ![b,c,d,e,f,0] := by decide +kernel
  let v (i) := a i - a 5
  have ha : v = ![v 0,v 1,v 2,v 3,v 4,0] := by
    funext j
    fin_cases j <;> simp [v]
  have e : burden a = burden v := by
    apply sum_congr rfl
    intro i _
    simp only [v,sum_sub_distrib,sum_const,signal_card,nsmul_eq_mul,
      CharP.cast_eq_zero F 3,zero_mul,sub_zero]
  rw [e,ha]
  exact check _ _ _ _ _

theorem degree_one_price (g : Sample → F) (h : g ∈ power (bits F signal) 1) :
    12 ≤ score ZMod.val prize (g - fun x => -1 * center x) := by
  by_cases e : g none = -1
  swap
  · exact score_large e
  obtain ⟨u,hu,eq⟩ := power_bits.mp h
  have l := power_one.mp (power_id.mpr hu.degree)
  have h0 : u ∅ = -1 := (eq none).symm.trans e
  have es : errorSum g = burden (slope u) := by
    apply sum_congr rfl
    intro i _
    rw [eq,l.expand,h0]
  rw [score_eq,es]
  exact (burden_ge _).trans (Nat.le_add_left _ _)

end ConferenceSection

end Mettapedia.Combinatorics.WitnessRigidity
