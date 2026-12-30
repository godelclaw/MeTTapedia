import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandFrequent

/-!
# The incidence threshold for mixing the two kinds of labels
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {G H : Finset I} {Z : I → Finset J} {X Y : Finset J}

variable {f : I → ℕ} {P : Finset ℕ}

variable {D : Finset (Fin b × Fin b)} {z : I → Fin b × Fin b}


def price (b u n : ℕ) := sInf {s : ℕ | 2*n*b^2 ≤ s*(b^2*u+n)}

theorem priced (hn : n ≤ b^2*u) :
    2*n*b^2 ≤ price b u n * (b^2*u+n) ∧ price b u n ≤ b^2 := by
  have he : 2*n*b^2 ≤ b^2*(b^2*u+n) := by
    linarith [Nat.mul_le_mul_right (b^2) hn]
  let P := {s : ℕ | 2*n*b^2 ≤ s*(b^2*u+n)}
  have hx : b^2 ∈ P := he
  have hh := Nat.sInf_mem (s := P) ⟨b^2,hx⟩
  exact ⟨hh,Nat.sInf_le hx⟩

theorem price_mono (hn : n ≤ b^2*u) (hm : m ≤ n) : price b u m ≤ price b u n := by
  obtain ⟨hh,hp⟩ := priced hn
  apply Nat.sInf_le (s := {s : ℕ | 2*m*b^2 ≤ s*(b^2*u+m)})
  change 2*m*b^2 ≤ _
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
  linarith [Nat.mul_le_mul_right d hp,Nat.zero_le (d*b^2)]

theorem price_upper (b u n : ℕ) :
    price b u n * (b^2*u+n) ≤ 2*n*b^2 + (b^2*u+n) := by
  by_cases hz : price b u n = 0
  · simp [hz]
  have hl : 2*n*b^2 > (price b u n - 1)*(b^2*u+n) := by
    by_contra! hh
    have he : price b u n ≤ price b u n - 1 :=
      Nat.sInf_le (s := {s : ℕ | 2*n*b^2 ≤ s*(b^2*u+n)}) hh
    omega
  rw [Nat.sub_mul,one_mul] at hl
  omega

theorem effective (H : Finset I) (z : I → Fin b × Fin b) (hb : 0 < b)
    (hn : H.card ≤ b^2*u) :
    ∃ D, D.card = price b u H.card ∧
      2*H.card ≤ price b u H.card*u+(chosen H z D).card := by
  obtain ⟨hh,hs⟩ := priced hn
  obtain ⟨D,hd,he⟩ := heaviest H z hs
  refine ⟨D,hd,?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < b^2 by positivity)
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
