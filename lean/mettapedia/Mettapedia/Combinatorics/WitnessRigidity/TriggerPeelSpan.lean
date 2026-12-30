import Mettapedia.Combinatorics.WitnessRigidity.TriggerPeeling

/-!
# Peelability is equivalent to generation from the complementary sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I} {P Q D : Finset I} {K A B C J X Y : Finset I}


theorem Fixed.inter (h : Fixed F J) (h' : Fixed F K) : Fixed F (J ∩ K) :=
  fun _ he _ hi ht => mem_inter.mpr
    ⟨h _ he _ hi (ht.trans inter_subset_left),h' _ he _ hi (ht.trans inter_subset_right)⟩

theorem fixed_support (hf : F ⊆ S.powerset) : Fixed F S :=
  fun _ he _ hi _ => mem_powerset.mp (hf he) hi

theorem peel_iff (hf : F ⊆ S.powerset) :
    Y ∈ peelable S F ↔ Y ⊆ S ∧ Spans F (S \ Y) S := by
  rw [peelable,mem_inside]
  apply and_congr_right
  intro _
  constructor
  · intro h K hk hu
    by_contra hn
    have ne : S \ K ≠ ∅ := mt sdiff_eq_empty_iff_subset.mp hn
    have he : S \ K ∈ stopped S F := by
      refine mem_stopped.mpr ⟨ne,sdiff_subset,(fixed_iff hf).mp ?_⟩
      have hh : S \ (S \ K) = S ∩ K := by
        ext i
        simp only [mem_sdiff,mem_inter]
        tauto
      rw [hh]
      exact (fixed_support hf).inter hk
    exact h _ he (fun i hi => by_contra fun ha =>
      (mem_sdiff.mp hi).2 (hu (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,ha⟩)))
  intro h E he hu
  obtain ⟨hne,hs,hh⟩ := mem_stopped.mp he
  have ht := h (S \ E) ((fixed_iff hf).mpr hh) (sdiff_subset_sdiff (Subset.refl _) hu)
  exact hne (eq_empty_iff_forall_notMem.mpr fun _ hi => (mem_sdiff.mp (ht (hs hi))).2 hi)

def induces (F : Finset (Finset I)) (J : Finset I) := F.filter (· ⊆ J)

theorem induced_in (F : Finset (Finset I)) (J : Finset I) :
    induces F J ⊆ J.powerset := fun _ h => mem_powerset.mpr (mem_filter.mp h).2

theorem induces_all (hf : F ⊆ S.powerset) : induces F S = F :=
  filter_true_of_mem fun _ he => mem_powerset.mp (hf he)

theorem local_span (hj : Fixed F J) (hy : Y ⊆ J) :
    Spans (induces F J) Y J ↔ Spans F Y J := by
  constructor
  · exact fun h _ hk hu => h _ (hk.mono (filter_subset _ _)) hu
  intro h K hk hu
  have hh : Fixed F (J ∩ K) := by
    intro E he i hi ht
    have hu := ht.trans inter_subset_left
    have hi' := hj E he i hi hu
    have hs : E ⊆ J := fun j ha => by
      by_cases hh : j = i
      · exact hh.symm ▸ hi'
      exact hu (mem_erase.mpr ⟨hh,ha⟩)
    exact mem_inter.mpr ⟨hi',hk E (mem_filter.mpr ⟨he,hs⟩) i hi (ht.trans inter_subset_right)⟩
  exact (h _ hh (subset_inter hy hu)).trans inter_subset_right

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
