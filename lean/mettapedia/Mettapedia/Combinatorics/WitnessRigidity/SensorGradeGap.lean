import Mettapedia.Combinatorics.WitnessRigidity.SensorGradeOptimal

/-!
# Exact uniform distance to a lower order of observation

If the dictionary contains all pairs, the best two-sided error is half
the largest loss of the unadjusted restriction. The threshold statement
works even on an infinite carrier.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Dissimilarity
open Finset
variable {I : Type*} {g : Dissimilarity I} {H : Finset I → Prop}
  {b k : ℕ} {d e : ℚ}

def Pairs (H : Finset I → Prop) := ∀ t : Finset I, t.card = 2 → H t

theorem Pairs.attain (pairs : Pairs H) (g : Dissimilarity I) {s : Finset I}
    (big : 1 < s.card) : ∃ t ⊆ s, 1 < t.card ∧ H t ∧
      (g.restrict H).birth s = g.birth t := by
  obtain ⟨t,ht,eq⟩ := exists_mem_eq_sup' (parts_ne H s) g.birth
  change (g.restrict H).birth s = _ at eq
  obtain ⟨sub,ok⟩ := (mem_parts _).mp ht
  by_cases small : t.card ≤ 1
  · obtain ⟨u,us,card⟩ := exists_subset_card_eq (show 2 ≤ s.card from big)
    refine ⟨u,us,by omega,pairs u card,le_antisymm ?_ ?_⟩
    · rw [eq,g.small _ small]
      exact g.nonneg _
    exact g.included ((mem_parts _).mpr ⟨us,.inr (pairs _ card)⟩)
  exact ⟨t,sub,lt_of_not_ge small,ok.resolve_left small,eq⟩

theorem split_error (pairs : Pairs H) (hd : 0 ≤ d) (he : 0 ≤ e) :
    (∃ h : Dissimilarity I, h.Supported H ∧ g.Expands h b d ∧ h.Expands g b e) ↔
      (g.restrict H).Expands g b (d+e) := by
  constructor
  · rintro ⟨h,supp,one,two⟩ s size
    obtain ⟨t,ht,eq⟩ := supp s
    have le := (card_le_card ((mem_parts _).mp ht).1).trans size
    linarith [two s size,one t le,g.included ht]
  · intro gap
    apply (dictionary_iff hd he).mpr
    intro s size active
    have big : 1 < s.card := by
      by_contra! tiny
      exact active.not_ge ((g.small _ tiny).le.trans he)
    obtain ⟨t,sub,big,keep,eq⟩ := pairs.attain g big
    exact ⟨t,sub,big,keep,by linarith [gap s size]⟩

theorem half_gap (pairs : Pairs H) (hd : 0 ≤ d) :
    (∃ h : Dissimilarity I, h.Supported H ∧ g.Distorts h b d) ↔
      ∀ s : Finset I, s.card ≤ b → g.birth s - (g.restrict H).birth s ≤ 2*d := by
  unfold Distorts
  rw [split_error pairs hd hd]
  exact forall_congr' fun s => forall_congr' fun _ => by constructor <;> intro <;> linarith

def orderAtMost (k : ℕ) (s : Finset I) := s.card ≤ k

theorem pairs_of_two_le (hk : 2 ≤ k) : Pairs (orderAtMost (I := I) k) :=
  fun _ e => e.le.trans hk

/-- On finite input types the optimal threshold is attained. -/
theorem optimum [Fintype I] (g : Dissimilarity I) (b : ℕ) (pairs : Pairs H) :
    ∃ s : Finset I, s.card ≤ b ∧ ∀ d : ℚ, 0 ≤ d →
      ((∃ h : Dissimilarity I, h.Supported H ∧ g.Distorts h b d) ↔
        (g.birth s - (g.restrict H).birth s)/2 ≤ d) := by
  classical
  let F : Finset (Finset I) := univ.filter (fun t => t.card ≤ b)
  have ne : F.Nonempty := ⟨∅,by simp [F]⟩
  obtain ⟨s,hs,maximal⟩ := exists_max_image F
    (fun s => g.birth s - (g.restrict H).birth s) ne
  refine ⟨s,(mem_filter.mp hs).2,fun d hd => ?_⟩
  rw [half_gap pairs hd]
  constructor
  · intro bound
    linarith [bound s (mem_filter.mp hs).2]
  · intro bound t ht
    exact (maximal t (mem_filter.mpr ⟨mem_univ _,ht⟩)).trans (by linarith)

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Dissimilarity
