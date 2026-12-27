import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalInversion

/-!
# It suffices to agree on patterns that use no default letter
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
open Finset LocalDistribution
open scoped Classical

variable {V A M : Type*} [Fintype V] [DecidableEq V] [Fintype A] [AddCommGroup M]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → M}

noncomputable section

variable {F : Visible V} {p q : Data V A M}

def defaults (d : V → A) (s : Finset V) (a : V → A) :=
  s.filter fun i => a i = d i

omit [Fintype V] [Fintype A] in
theorem fewer {i : V} (hi : i ∈ s) (he : a i = d i) :
    (defaults d (s.erase i) a).card < (defaults d s a).card := by
  apply card_lt_card
  refine ⟨?_,fun h => ?_⟩
  · intro j hj
    exact mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp hj).1).2,(mem_filter.mp hj).2⟩
  · exact notMem_erase i s (mem_filter.mp (h (mem_filter.mpr ⟨hi,he⟩))).1

omit [Fintype V] [Fintype A] in
theorem fewer_change {i : V} (hi : i ∈ s) (he : a i = d i) {c : A} (hc : c ≠ a i) :
    (defaults d s (Function.update a i c)).card < (defaults d s a).card := by
  apply card_lt_card
  refine ⟨?_,fun h => ?_⟩
  · intro j hj
    obtain ⟨hj,eq⟩ := mem_filter.mp hj
    by_cases hij : j = i
    · subst j
      simp only [Function.update_self] at eq
      exact (hc (eq.trans he.symm)).elim
    · rw [Function.update_of_ne hij] at eq
      exact mem_filter.mpr ⟨hj,eq⟩
  · have eq := (mem_filter.mp (h (mem_filter.mpr ⟨hi,he⟩))).2
    rw [Function.update_self] at eq
    exact hc (eq.trans he.symm)

omit [Fintype V] in
theorem isolate (hp : Consistent F p) (hs : F s) {i : V} (hi : i ∈ s) (a : V → A) :
    p s a + ∑ c ∈ univ.erase (a i), p s (Function.update a i c) = p (s.erase i) a := by
  have he := hp.extension (s.erase i) i (notMem_erase _ _) (by rwa [insert_erase hi]) a
  rw [insert_erase hi,← add_sum_erase _ _ (mem_univ (a i)),Function.update_eq_self] at he
  exact he

omit [Fintype V] in
theorem agreement (hf : Lower F) (hp : Consistent F p) (hq : Consistent F q)
    (d : V → A) (h : ∀ s, F s → ∀ a, (∀ i ∈ s, a i ≠ d i) → p s a = q s a)
    (hs : F s) (a : V → A) : p s a = q s a := by
  induction n : (defaults d s a).card using Nat.strongRec generalizing s a with
  | ind k ih =>
    by_cases ha : ∀ i ∈ s, a i ≠ d i
    · exact h s hs a ha
    push Not at ha
    obtain ⟨i,hi,he⟩ := ha
    have hl := fewer hi he
    have ht := ih _ (by rw [← n]; exact hl) (hf (erase_subset _ _) hs) a rfl
    have hr : ∑ c ∈ univ.erase (a i), p s (Function.update a i c) =
        ∑ c ∈ univ.erase (a i), q s (Function.update a i c) := by
      refine sum_congr rfl fun c hc => ?_
      exact ih _ (by rw [← n]; exact fewer_change hi he (mem_erase.mp hc).1) hs _ rfl
    have hb := (isolate hp hs hi a).trans (ht.trans (isolate hq hs hi a).symm)
    rw [hr] at hb
    exact add_right_cancel hb

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
