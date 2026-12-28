import Mettapedia.Combinatorics.WitnessRigidity.LabelPivot

/-!
# Simultaneously growing three subsets with a missing label
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {B Y L : Type*}

theorem triples (e : Fin 3 ↪ L) (d : B → Y) (g : B → Y → L)
    {r : ℕ} {S : Finset B} (hs : 4^r ≤ S.card) :
    ∃ U : Fin 3 → Finset B, r ≤ ∑ j, (U j).card ∧
      ∀ j, U j ⊆ S ∧ Avoid d g (U j) (e j) := by
  induction r generalizing S with
  | zero => exact ⟨fun _ => ∅,Nat.zero_le _,by simp [Avoid]⟩
  | succ r ih =>
    rw [pow_succ'] at hs
    obtain ⟨i,hi,c,T,ht,hb,hc⟩ := pivot e d g hs (by positivity)
    obtain ⟨U,hu,h⟩ := ih hb
    let V (j : Fin 3) := if j = c then insert i (U j) else U j
    have tv (j : Fin 3) : (V j).card = (U j).card + if j = c then 1 else 0 := by
      have hn : i ∉ U j := fun he => notMem_erase i S (ht ((h j).1 he))
      by_cases hj : j = c
      · subst j; simp [V,card_insert_of_notMem hn]
      · simp [V,hj]
    refine ⟨V,?_,?_⟩
    · simp [tv,sum_add_distrib,hu]
    · intro j
      have he := (h j).1.trans (ht.trans (erase_subset _ _))
      by_cases hj : j = c
      · subst j
        simp [V]
        exact ⟨insert_subset hi he,(h c).2.insert (fun v hv => hc v ((h c).1 hv))⟩
      · simpa [V,hj] using And.intro he (h j).2

theorem large_avoid (e : Fin 3 ↪ L) (d : B → Y) (g : B → Y → L)
    {r : ℕ} {S : Finset B} (hs : 64^r ≤ S.card) :
    ∃ U ⊆ S, U.card = r ∧ ∃ a, Avoid d g U a := by
  have he : 4^(3*r) ≤ S.card := by rw [pow_mul];exact hs
  obtain ⟨U,hu,h⟩ := triples e d g he
  obtain ⟨j,hj⟩ : ∃ j, r ≤ (U j).card := by
    by_contra! hbad
    have hl := sum_lt_sum_of_nonempty univ_nonempty (fun j _ => hbad j)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hl
    exact (not_lt_of_ge hu) hl
  obtain ⟨V,hv,hc⟩ := exists_subset_card_eq hj
  exact ⟨V,hv.trans (h j).1,hc,e j,(h j).2.mono hv⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
