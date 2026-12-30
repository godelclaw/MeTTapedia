import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveEven

/-!
# An affine optimum among all completion graphs is unique
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

open scoped symmDiff
variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {J K : Finset I}

variable {Z U V W : Finset I}

variable {l r : ℕ}

variable {X A C : Finset I}


theorem Optimal.unique (h : Optimal S R G k l) (hg : Coset S G) : G = evenWords S := by
  obtain ⟨hn,hr,ho⟩ := h.parity hg
  have hh : R.card+1 = S.card := by omega
  have he := even_graph h.sites hh
  refine Eq.symm (eq_of_subset_of_card_le ?_ (by rw [h.size,he.size]))
  obtain ⟨i,hi⟩ := card_eq_one.mp
    (show (S \ R).card = 1 by rw [card_sdiff_of_subset h.sites]; omega)
  obtain ⟨hs,hni⟩ := mem_sdiff.mp (hi.symm ▸ mem_singleton_self _ : i ∈ S \ R)
  obtain ⟨D,hd,hc⟩ := exists_subset_card_eq (show l ≤ R.card by omega)
  have hw : insert i D ∈ G := by
    have := h.force hd (by omega)
    rwa [hi,union_comm,singleton_union] at this
  have hw' : insert i D ∈ evenWords S := by
    refine mem_even.mpr ⟨insert_subset hs (hd.trans h.sites),?_⟩
    rw [card_insert_of_notMem (fun hj => hni (hd hj))]
    omega
  intro E hx
  obtain ⟨ht,hc⟩ := mem_even.mp hx
  by_cases hu : i ∈ E
  · have hh : E ∆ insert i D ⊆ R := by
      intro j hj
      have ha := Finset.ext_iff.mp hi j
      simp only [mem_sdiff,mem_symmDiff,mem_insert,mem_singleton] at hj ha
      grind
    have ha := h.even hg hh (mem_even.mp (sum_even hx hw')).2
    simpa only [symmDiff_symmDiff_cancel_right] using hg.plus h.zero ha hw
  refine h.even hg ?_ hc
  intro j hj
  by_contra hb
  have hh : j = i := mem_singleton.mp (hi ▸ mem_sdiff.mpr ⟨ht hj,hb⟩)
  exact hu (hh ▸ hj)

theorem Optimal.affine_iff (h : Optimal S R G k l) : Coset S G ↔ G = evenWords S :=
  ⟨h.unique,fun he => he.symm ▸ even_coset S⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
