import Mettapedia.Combinatorics.WitnessRigidity.SensorGradeRestriction

/-!
# A unique least dictionary for exact observation

Only groups that change the value relative to every proper subset have
to be recorded. This remains true if one is free to retune every stored
value and to assign arbitrary behaviour above the deadline's arity.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Dissimilarity
open Finset
variable {I : Type*} {g : Dissimilarity I} {H : Finset I → Prop} {b : ℕ}

def Essential (g : Dissimilarity I) (s : Finset I) :=
  1 < s.card ∧ ∀ t, t ⊂ s → g.birth t < g.birth s

theorem essential_support (g : Dissimilarity I) : g.Supported g.Essential := by
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases small : s.card ≤ 1
    · exact ⟨s,(mem_parts _).mpr ⟨Subset.rfl,.inl small⟩,rfl⟩
    by_cases top : ∀ t, t ⊂ s → g.birth t < g.birth s
    · exact ⟨s,(mem_parts _).mpr ⟨Subset.rfl,.inr ⟨lt_of_not_ge small,top⟩⟩,rfl⟩
    push Not at top
    obtain ⟨t,sub,le⟩ := top
    obtain ⟨u,hu,e⟩ := ih t sub
    obtain ⟨ut,ok⟩ := (mem_parts _).mp hu
    exact ⟨u,(mem_parts _).mpr ⟨ut.trans sub.1,ok⟩,(le_antisymm le (g.mono sub.1)).trans e⟩

theorem exact_dictionary :
    (∃ h : Dissimilarity I, h.Supported H ∧ g.Distorts h b 0) ↔
      ∀ s : Finset I, s.card ≤ b → g.Essential s → H s := by
  constructor
  · rintro ⟨h,supp,fit⟩ s size ⟨big,top⟩
    obtain ⟨t,ht,eq⟩ := supp s
    obtain ⟨sub,ok⟩ := (mem_parts _).mp ht
    by_cases e : t = s
    · subst t
      exact ok.resolve_left big.not_ge
    have smaller := top t (Finset.ssubset_iff_subset_ne.mpr ⟨sub,e⟩)
    linarith [fit.2 s size,fit.1 t ((card_le_card sub).trans size)]
  · intro includeAll
    refine ⟨g.restrict H,g.supported_restrict H,?_,?_⟩
    · intro s _
      simpa using g.restrict_le H s
    · intro s size
      obtain ⟨t,ht,eq⟩ := g.essential_support s
      obtain ⟨sub,ok⟩ := (mem_parts _).mp ht
      have inc : t ∈ parts H s := (mem_parts _).mpr
        ⟨sub,ok.imp_right (includeAll t ((card_le_card sub).trans size))⟩
      rw [add_zero,eq]
      exact g.included inc

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Dissimilarity
