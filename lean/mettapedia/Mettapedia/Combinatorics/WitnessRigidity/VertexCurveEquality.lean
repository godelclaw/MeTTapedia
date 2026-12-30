import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveUpper

/-!
# When the top excess accounts for every lost setting
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {J K : Finset I}


def singletons (S : Finset I) (F : Finset (Finset I)) := S.filter fun i => {i} ∈ F

theorem singleton_min (hj : Fixed F J) : singletons S F ⊆ J := by
  intro i hi
  exact hj _ (mem_filter.mp hi).2 i (mem_singleton_self _) (by simp)

theorem local_zero (hj : J ∈ stableSets S F) :
    slackAt F J = 0 ↔ induces F J = (singletons S F).powerset := by
  obtain ⟨hs,hj⟩ := mem_stable.mp hj
  have hh : slackAt F J = 0 ↔
      (peelable J (induces F J)).card = (induces F J).card := by
    have := peel_bound (induced_in F J)
    unfold slackAt
    omega
  rw [hh,peel_exact (induced_in _ _)]
  refine ⟨?_,fun h => ⟨_,singleton_min hj,h⟩⟩
  rintro ⟨R,hr,he⟩
  suffices R = singletons S F by rw [he,this]
  ext i
  rw [← singleton_subset_iff,← mem_powerset,← he,induces,mem_filter,singletons,mem_filter,
    singleton_subset_iff]
  exact ⟨fun h => ⟨hs h.2,h.1⟩,fun h => ⟨h.2,singleton_min hj (mem_filter.mpr h)⟩⟩

theorem remaining_defect (hf : F ⊆ S.powerset) :
    defect S F = excess S F + ∑ J ∈ (stableSets S F).erase S, slackAt F J := by
  have hh := mem_stable.mpr ⟨Subset.refl S,fixed_support hf⟩
  rw [closure_decomposition hf,← slack_eq hf,add_sum_erase _ _ hh]

theorem exact_at_top (hf : F ⊆ S.powerset) :
    defect S F = excess S F ↔
      ∀ J ∈ stableSets S F, J ≠ S → induces F J = (singletons S F).powerset := by
  rw [remaining_defect hf,Nat.add_eq_left,sum_eq_zero_iff_of_nonneg
    (fun _ _ => Nat.zero_le _)]
  refine ⟨fun h J hj hn => (local_zero hj).mp (h _ (mem_erase.mpr ⟨hn,hj⟩)),?_⟩
  intro h J hj
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  exact (local_zero hj).mpr (h J hj hne)

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
