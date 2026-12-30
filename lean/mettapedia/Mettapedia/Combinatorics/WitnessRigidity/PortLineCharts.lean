import Mettapedia.Combinatorics.WitnessRigidity.PortLineCost
import Mettapedia.Combinatorics.WitnessRigidity.PortLinePeeling

/-!
# Translating the private face estimate through arbitrary permutations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PortLine
open Finset CrossRead PrivateFaces Priced
open scoped Classical

noncomputable section

open scoped BigOperators

variable {X Y : Type*} [Fintype X]

/-- Every column permutes the ambient set. Rows need not have disjoint images. -/
def slice (φ : X → Equiv.Perm Y) (B : Finset Y) (b : Y) :=
  univ.filter (fun z => φ z b ∈ B)

theorem total [Fintype Y] (φ : X → Equiv.Perm Y) (B : Finset Y) :
    ∑ b, (slice φ B b).card = Fintype.card X * B.card := by
  let f (y : Y) := if y ∈ B then (1:ℕ) else 0
  have he (b) : (slice φ B b).card = ∑ z, f (φ z b) := by
    simp [slice,f,sum_boole]
  have hb : ∑ y, f y = B.card := by simp [f]
  simp_rw [he]
  rw [sum_comm]
  simp_rw [Equiv.sum_comp,hb,sum_const,card_univ,smul_eq_mul]

variable {A L : Type*} [Fintype A] [Fintype L] {m r : ℕ} {H : Finset (Finset A)}

theorem spread [Fintype Y] (φ : (A → L) → Equiv.Perm Y) (B : Finset Y)
    (b : L) (hq : m * (basis H (fun _ => b)).card ≤ Fintype.card (A → L))
    (h : ∀ y, ∀ z ∈ slice φ B y, ∃ S ∈ H,
      ((slice φ B y).filter (agrees (univ \ S) z)).card ≤ r) :
    m * B.card ≤ Fintype.card Y * r := by
  have he (y) : m * (slice φ B y).card ≤ Fintype.card (A → L) * r := by
    have hh (z) (hz : z ∈ slice φ B y) :
        ∃ c, face H z c ∧
          ((slice φ B y).filter (face H · c)).card ≤ r := by
      obtain ⟨S,hs,hc⟩ := h y z hz
      exact ⟨(S,z),⟨hs,fun _ _ => rfl⟩,
        le_trans (card_le_card fun _ hw => mem_filter.mpr
          ⟨(mem_filter.mp hw).1,(mem_filter.mp hw).2.2⟩) hc⟩
    obtain ⟨T,_,p,hp,ht⟩ := thin_card hh
    refine le_trans (Nat.mul_le_mul_left _ ht) ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (le_trans
      (Nat.mul_le_mul_left _ (private_card hp (fun _ => b))) hq)
  have ht := sum_le_sum (s := univ) (fun y _ => he y)
  rw [← mul_sum,total,sum_const,card_univ,smul_eq_mul,mul_left_comm,mul_left_comm
    (Fintype.card Y)] at ht
  have : Nonempty L := ⟨b⟩
  exact Nat.le_of_mul_le_mul_left ht Fintype.card_pos

end

end Mettapedia.Combinatorics.WitnessRigidity.PortLine
