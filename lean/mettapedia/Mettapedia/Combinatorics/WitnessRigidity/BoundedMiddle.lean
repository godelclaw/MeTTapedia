import Mettapedia.Combinatorics.WitnessRigidity.BoundedPhysical

/-!
# Isolating all intermediate-size sets from a bounded description language
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
open Finset CrossRead SkipHosts Isolation
open scoped Classical

noncomputable section

variable {M B a d s j m : ℕ}

variable {Y : Type*}

variable {X : Type*} [Fintype X] [Fintype Y]


omit [Fintype Y] in
theorem medium_failure (hm : 0 < m) (e : Y ↪ Seat B m) (S : Finset Y)
    (hs : 8*S.card ≤ B) :
    2^(2*S.card) * (lost e (d+2) S).card ≤ Fintype.card (Draws B m (d+2)) := by
  let N := Fintype.card (Round B m)
  have he : 4^S.card * (miss e S).card^2 ≤ N^2 := by
    by_cases hz : B = 0
    · have h₀ : S.card = 0 := by omega
      rw [h₀,pow_zero,one_mul]
      exact Nat.pow_le_pow_left (card_le_univ _) _
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.pos_of_ne_zero hz) S.card)
    rw [mul_assoc]
    refine (Nat.mul_le_mul_left _ (one hm e S (by omega))).trans ?_
    rw [mul_left_comm,← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hf : 2^(2*S.card) * (miss e S).card^(d+2) ≤ N^(d+2) := by
    rw [pow_mul,pow_add,pow_add N,mul_left_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (card_le_univ _) d) he
  simpa only [lost,Fintype.card_piFinset,prod_const,card_univ,
    Fintype.card_fin,Draws,Fintype.card_fun] using hf

def middle (A : X → Finset Y) (a B : ℕ) :=
  univ.filter (fun x => a < (A x).card ∧ 8*(A x).card ≤ B)

def missedMiddle (d : ℕ) (e : Y ↪ Seat B m) (A : X → Finset Y) (a : ℕ) :=
  (middle A a B).biUnion fun x => lost e (d+2) (A x)

omit [Fintype Y] in
theorem medium_count (hm : 0 < m) (e : Y ↪ Seat B m) (A : X → Finset Y)
    (hx : Fintype.card X ≤ 2^a) :
    2^(a+1) * (missedMiddle d e A a).card ≤ Fintype.card (Draws B m (d+2)) := by
  let N := Fintype.card (Draws B m (d+2))
  have hu : (missedMiddle d e A a).card * (2^a * 2^(a+1)) ≤ (middle A a B).card * N := by
    apply SkipHosts.union_bound
    intro x h
    obtain ⟨hl,hh⟩ := (mem_filter.mp h).2
    rw [mul_comm,← pow_add]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : a+(a+1) ≤ 2*(A x).card))).trans (medium_failure hm e _ hh)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^a by positivity)
  rw [← mul_assoc,mul_comm (2^a * _)]
  exact hu.trans (Nat.mul_le_mul_right _ ((card_le_univ _).trans hx))

end

end Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
