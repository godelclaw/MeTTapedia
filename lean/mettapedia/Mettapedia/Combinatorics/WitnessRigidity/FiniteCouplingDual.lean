import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingOptimum

/-!
# Exact finite duality between selecting a tail and pricing a threshold
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset Real Concentration ReadProduct
open scoped Classical BigOperators

noncomputable section

variable {X I : Type*} [Fintype X] {f : X → ℝ} {a : ℝ} {P Q : X → Prop}

variable [Nonempty X]

theorem quantile_exists (P : X → Prop) (f : X → ℝ) : ∃ a, Quantile P f a := by
  let L := univ.filter (fun x => prob (fun u => f x < f u) ≤ prob P)
  obtain ⟨z,_,hz⟩ := exists_max_image univ f univ_nonempty
  have hn : L.Nonempty := by
    refine ⟨z,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [prob_le]
    have he : (univ.filter (fun u => f z < f u)) = ∅ :=
      filter_eq_empty_iff.mpr (fun x hx => (hz x hx).not_gt)
    simp [he]
  obtain ⟨x,hx,hmin⟩ := exists_min_image L f hn
  refine ⟨f x,(mem_filter.mp hx).2,?_⟩
  by_contra! hh
  have ht : (univ.filter (fun u => f u < f x)).Nonempty := by
    by_contra! h
    have he : (univ.filter (fun u => f x ≤ f u)) = univ := by
      exact filter_true_of_mem fun u _ => le_of_not_gt (fun hl =>
        (show u ∉ univ.filter (fun u => f u < f x) from by simp [h]) (by simp [hl]))
    exact hh.not_ge (prob_le.mpr (he.symm ▸ card_le_univ _))
  obtain ⟨y,hy,hmax⟩ := exists_max_image _ f ht
  have hy' : y ∈ L := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    apply le_trans _ hh.le
    rw [prob_le]
    exact card_le_card (fun z hz => mem_filter.mpr ⟨mem_univ _,le_of_not_gt (fun e =>
      (mem_filter.mp hz).2.not_ge (hmax z (mem_filter.mpr ⟨mem_univ _,e⟩)))⟩)
  exact (mem_filter.mp hy).2.not_ge (hmin _ hy')

theorem dual (P : X → Prop) (f : X → ℝ) :
    ∃ (a : ℝ) (σ : Equiv.Perm X), selected P f σ = tail P f a ∧
      (∀ τ, selected P f τ ≤ selected P f σ) ∧ (∀ t, tail P f a ≤ tail P f t) := by
  obtain ⟨a,h⟩ := quantile_exists P f
  obtain ⟨σ,he⟩ := h.attained
  exact ⟨a,σ,he,fun τ => (selected_le P f τ a).trans_eq he.symm,
    fun t => he.symm.trans_le (selected_le P f σ t)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
