import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandWindow

/-!
# Removing full tests before applying the band estimate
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


theorem full_row (hd : Proper V G z) (hu : b^2*u < G.card) :
    ∃ T ⊆ G, T.card = u ∧ Partial V T u {T} := by
  let F := fun c => G.filter fun i => z i = c
  have he : G.card = ∑ c, (F c).card :=
    card_eq_sum_card_fiberwise (f := z) fun _ _ => mem_univ _
  have hx : ∃ c, u ≤ (F c).card := by
    by_contra! h
    have hh := he.le.trans (sum_le_sum (fun c _ => (h c).le))
    exact hu.not_ge (by simpa [pow_two] using hh)
  obtain ⟨c,hc⟩ := hx
  obtain ⟨T,ht,hT⟩ := exists_subset_card_eq hc
  have hs : T ⊆ G := ht.trans (filter_subset ..)
  refine ⟨T,hs,hT,⟨by simp [hT],?_⟩⟩
  intro i hi j hij
  exact ⟨T,mem_singleton_self _,hi,fun hj => hd _ (hs hi) _ (hs hj) hij
    ((mem_filter.mp (ht hi)).2.trans (mem_filter.mp (ht hj)).2.symm)⟩

theorem peel (hd : Proper V G z) (hu : 0 < u) :
    ∃ R ⊆ G, R.card ≤ b^2*u ∧
      ∃ A, Partial V (G \ R) u A ∧ A.card*u+R.card ≤ G.card := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases h : G.card ≤ b^2*u
    · exact ⟨G,Subset.rfl,h,∅,⟨by simp,by simp⟩,by simp⟩
    obtain ⟨T,hs,he,ht⟩ := full_row hd (lt_of_not_ge h)
    have hc := card_sdiff_of_subset hs
    have hh : G \ T ⊂ G :=
      ⟨sdiff_subset,fun hh => by
        have := card_le_card hh
        have := card_le_card hs
        omega⟩
    obtain ⟨R,hr,hR,A,ha,hk⟩ := ih _ hh (hd.restrict sdiff_subset)
    have he' : (G \ R) \ T = (G \ T) \ R := by ext; simp [and_assoc,and_comm,and_left_comm]
    rw [← he'] at ha
    refine ⟨R,hr.trans sdiff_subset,hR,_,ht.join ha,?_⟩
    have hd' := Nat.mul_le_mul_right u (card_union_le ({T} : Finset (Finset I)) A)
    rw [card_singleton,add_mul,one_mul] at hd'
    have := card_le_card hs
    omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
