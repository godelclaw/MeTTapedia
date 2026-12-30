import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveDown

/-!
# An exact representation of vertex boundaries by both deficits
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {J K : Finset I}


theorem Down.proper (h : Down S G) : S ∉ interior S G :=
  fun hj => h.top (mem_interior.mp hj).1

theorem Down.induced (h : Down S G) (hj : J ∈ G) :
    induces (upper S G) J = {∅} := by
  ext E
  rw [induces,mem_filter,upper,mem_insert,mem_sdiff,mem_singleton]
  exact ⟨fun ⟨he,hs⟩ => he.resolve_right fun hu => hu.2 (h.mono hj hs),by
    rintro rfl
    exact ⟨.inl rfl,empty_subset _⟩⟩

theorem Down.loss (h : Down S G) :
    defect S (upper S G) + 1 = (rim S G).card := by
  have hh : blind S (upper S G) = (upper S G).card + (interior S G).card := by
    rw [blind_count (upper_in _ _),h.stable,sum_insert h.proper,induces_all (upper_in _ _)]
    congr 1
    rw [sum_congr rfl (fun J hj => congrArg card (h.induced (mem_interior.mp hj).1))]
    simp
  have he := upper_size h
  have ha := interior_split G S
  unfold defect
  have hp : (rim S G).card ≠ 0 := by
    intro hz
    have hu : ∀ E ⊆ S, E ∈ G := by
      intro E hs
      induction E using Finset.induction_on with
      | empty => exact h.zero
      | @insert i E _ ih =>
        have hg := ih ((subset_insert i E).trans hs)
        exact ((mem_interior.mp (mem_sdiff.mpr ⟨hg,by simp [card_eq_zero.mp hz]⟩ :
          E ∈ interior S G)).2 i (hs (mem_insert_self _ _))).1
    exact h.top (hu S (Subset.refl _))
  omega

theorem Down.attains (h : Down S G) :
    defect S (upper S G) = excess S (upper S G) := by
  apply (exact_at_top (upper_in S G)).mpr
  intro J hj hn
  obtain ⟨hs,hf⟩ := mem_stable.mp hj
  have hg := (mem_interior.mp (h.fixed_mem hs hn hf)).1
  have hz : singletons S (upper S G) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
    have he : {i} ∈ induces (upper S G) J :=
      mem_filter.mpr ⟨(mem_filter.mp hi).2,singleton_subset_iff.mpr (singleton_min hf hi)⟩
    simp [h.induced hg] at he
  rw [h.induced hg,hz,powerset_empty]

theorem Down.excess_boundary (h : Down S G) :
    excess S (upper S G) + 1 = (rim S G).card := h.attains ▸ h.loss

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
