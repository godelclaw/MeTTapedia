import Mettapedia.Combinatorics.WitnessRigidity.ArrayDesignChoice

/-!
# Realizing all prescribed colors inside given candidate sets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
open Finset
open scoped Classical

noncomputable section

variable {F I J : Type} [Field F] [Fintype F]
variable {A C T U : Finset F} {x y a b u t : F}
variable {p q r n m d e k l v : ℕ} {S : Finset I}


variable {R : I → I → Finset F}

theorem Template.embed (h : Template d R) (hd : 0 < d)
    (hp : v*d^(2*v+2) < Fintype.card F)
    (hk : k + S.card = v) (Y : I → Finset F)
    (hy : ∀ i ∈ S, Fintype.card F ≤ d^k * (Y i).card) :
    ∃ f : I → F, (∀ i ∈ S, f i ∈ Y i) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → f j - f i ∈ R i j := by
  induction S using Finset.induction_on generalizing k Y with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at hk
    obtain ⟨x,hx,hb⟩ := h.step hd i (by omega) (by omega) hp Y hy
    obtain ⟨f,hf,hr⟩ := ih (k := k+1) (by omega)
      (fun j => neighbors (R i j) (Y j) x) hb
    have hh (j : I) (hj : j ∈ S) : j ≠ i := by rintro rfl; contradiction
    refine ⟨Function.update f i x,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hs
      · simpa
      · rw [Function.update_of_ne (hh j hs)]
        exact (mem_filter.mp (hf j hs)).1
    · intro j hj l hl hne
      rcases mem_insert.mp hj with rfl|hj' <;> rcases mem_insert.mp hl with rfl|hl'
      · exact False.elim (hne rfl)
      · rw [Function.update_self,Function.update_of_ne hne.symm]
        exact (mem_filter.mp (hf l hl')).2
      · rw [Function.update_self,Function.update_of_ne hne,← neg_sub]
        exact h.reverse _ _ _ (mem_filter.mp (hf j hj')).2
      · rw [Function.update_of_ne (hh j hj'),Function.update_of_ne (hh l hl')]
        exact hr j hj' l hl' hne

theorem Template.realize (h : Template d R) (hd : 0 < d)
    (hp : S.card*d^(2*S.card+2) < Fintype.card F) :
    ∃ f : I → F, Set.InjOn f S ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → f j - f i ∈ R i j := by
  obtain ⟨f,_,hr⟩ := h.embed (S := S) hd hp (k := 0) (by simp) (fun _ => univ) (by simp)
  refine ⟨f,?_,hr⟩
  intro i hi j hj he
  by_contra hn
  have hh := hr i hi j hj hn
  rw [he,sub_self] at hh
  exact (h.regular i j).excludes hh

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
