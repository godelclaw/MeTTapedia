import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveParity

/-!
# The even words form an affine family with any one dependent coordinate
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


def evenWords (S : Finset I) := S.powerset.filter fun D => D.card % 2 = 0

theorem mem_even : D ∈ evenWords S ↔ D ⊆ S ∧ D.card % 2 = 0 := by
  rw [evenWords,mem_filter,mem_powerset]

theorem weight_add (A B : Finset I) :
    (A ∆ B).card + 2*(A ∩ B).card = A.card + B.card := by
  have hh : Disjoint (A \ B) (B \ A) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  have ha := card_sdiff_add_card_inter A B
  have hb := card_sdiff_add_card_inter B A
  rw [inter_comm] at hb
  rw [Finset.symmDiff_def,card_union_of_disjoint hh]
  omega

theorem sum_even (ha : A ∈ evenWords S) (hb : B ∈ evenWords S) :
    A ∆ B ∈ evenWords S := by
  obtain ⟨ha,hc⟩ := mem_even.mp ha
  obtain ⟨hb,hd⟩ := mem_even.mp hb
  exact mem_even.mpr ⟨symmDiff_subset_union.trans (union_subset ha hb),by
    have := weight_add A B
    omega⟩

theorem even_coset (S : Finset I) : Coset S (evenWords S) :=
  ⟨filter_subset _ _,⟨∅,mem_even.mpr ⟨empty_subset _,rfl⟩⟩,fun ha hb hc =>
    sum_even (sum_even ha hb) hc⟩

theorem even_graph (hr : R ⊆ S) (hc : R.card + 1 = S.card) :
    Transversal S R (evenWords S) := by
  obtain ⟨i,hi⟩ := card_eq_one.mp
    (show (S \ R).card = 1 by rw [card_sdiff_of_subset hr]; omega)
  obtain ⟨hs,hn⟩ := mem_sdiff.mp (hi.symm ▸ mem_singleton_self _ : i ∈ S \ R)
  have he : (evenWords S).Shatters R := by
    intro D hd
    by_cases hz : D.card % 2 = 0
    · exact ⟨_,mem_even.mpr ⟨hd.trans hr,hz⟩,inter_eq_right.mpr hd⟩
    have hu : i ∉ D := fun h => hn (hd h)
    refine ⟨insert i D,mem_even.mpr ⟨insert_subset hs (hd.trans hr),?_⟩,?_⟩
    · rw [card_insert_of_notMem hu]; omega
    ext
    simp only [mem_inter,mem_insert]
    grind
  refine ⟨hr,filter_subset _ _,he,?_⟩
  have hh : (restrictTo R (evenWords S)).card = (evenWords S).card := by
    refine card_image_iff.mpr fun A ha B hb ht => ?_
    have hw := sum_even ha hb
    obtain ⟨hu,hp⟩ := mem_even.mp hw
    have hm : A ∆ B ⊆ S \ R := by
      intro j hj
      refine mem_sdiff.mpr ⟨hu hj,fun h => ?_⟩
      have := Finset.ext_iff.mp ht j
      simp only [mem_inter,mem_symmDiff] at *
      tauto
    have := card_le_card hm
    rw [hi,card_singleton] at this
    exact symmDiff_eq_empty.mp (card_eq_zero.mp (by omega))
  rwa [trace_full.mp he,card_powerset,eq_comm] at hh

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
