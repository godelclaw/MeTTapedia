import Mettapedia.Combinatorics.WitnessRigidity.SensorGradeRestriction

/-!
# Sharp approximation with a prescribed dictionary

The two directions may have different error budgets. There is a
pointwise greatest allowed approximation in the expanding direction.
Testing the opposite inequality on that one approximation is complete.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Dissimilarity
open Finset
variable {I : Type*} {g h : Dissimilarity I} {H : Finset I → Prop}
  {b : ℕ} {d e : ℚ}

def raise (g : Dissimilarity I) (hd : 0 ≤ d) : Dissimilarity I where
  birth t := if t.card ≤ 1 then 0 else min 1 (g.birth t + d)
  nonneg t := by
    split
    · exact le_rfl
    exact le_min zero_le_one (add_nonneg (g.nonneg t) hd)
  bounded t := by
    split
    · exact zero_le_one
    exact min_le_left _ _
  mono := by
    intro s t sub
    have le := card_le_card sub
    dsimp only
    split_ifs with hs ht ht
    · exact le_rfl
    · exact le_min zero_le_one (add_nonneg (g.nonneg t) hd)
    · exact (hs (le.trans ht)).elim
    exact min_le_min le_rfl (add_le_add_left (g.mono sub) d)
  small t ht := by simp [ht]

noncomputable def best (g : Dissimilarity I) (H : Finset I → Prop) (hd : 0 ≤ d) :=
  (g.raise hd).restrict H

theorem upper (g : Dissimilarity I) (H : Finset I → Prop) (b : ℕ) (hd : 0 ≤ d) :
    g.Expands (g.best H hd) b d := by
  intro t _
  apply le_trans ((g.raise hd).restrict_le H t)
  change (if t.card ≤ 1 then 0 else min 1 (g.birth t + d)) ≤ _
  split
  · exact add_nonneg (g.nonneg t) hd
  exact min_le_right _ _

theorem Supported.maximal (supp : h.Supported H) (hd : 0 ≤ d)
    (fit : g.Expands h b d) {s : Finset I} (size : s.card ≤ b) :
    h.birth s ≤ (g.best H hd).birth s := by
  refine supp.greatest (g := g.raise hd) ?_ size
  intro t ht
  change _ ≤ if t.card ≤ 1 then 0 else min 1 (g.birth t + d)
  split
  · rename_i tiny
    exact (h.small _ tiny).le
  exact le_min (h.bounded _) (fit t ht)

theorem best_iff (hd : 0 ≤ d) :
    (∃ h : Dissimilarity I, h.Supported H ∧ g.Expands h b d ∧ h.Expands g b e) ↔
      (g.best H hd).Expands g b e := by
  constructor
  · rintro ⟨h,supp,one,two⟩ t ht
    exact (two t ht).trans (add_le_add_left (supp.maximal hd one ht) e)
  · exact fun ok => ⟨_,(g.raise hd).supported_restrict H,g.upper H b hd,ok⟩

/-- A set that matters beyond the downward allowance needs one stored
subset accounting for all but the sum of the two error budgets. -/
theorem dictionary_iff (hd : 0 ≤ d) (he : 0 ≤ e) :
    (∃ h : Dissimilarity I, h.Supported H ∧ g.Expands h b d ∧ h.Expands g b e) ↔
      ∀ s : Finset I, s.card ≤ b → e < g.birth s →
        ∃ t ⊆ s, 1 < t.card ∧ H t ∧ g.birth s ≤ g.birth t + d + e := by
  rw [best_iff hd]
  constructor
  · intro fit s size big
    have le := fit s size
    obtain ⟨t,ht,eq⟩ := exists_mem_eq_sup' (parts_ne H s) (g.raise hd).birth
    obtain ⟨sub,ok⟩ := (mem_parts _).mp ht
    change ((g.best H hd).birth s) = _ at eq
    rw [eq] at le
    unfold raise at le
    dsimp only at le
    split at le
    · linarith
    · rename_i nt
      exact ⟨t,sub,lt_of_not_ge nt,ok.resolve_left nt,
        le.trans (add_le_add_left (min_le_right _ _) _)⟩
  · intro ok s size
    rcases le_or_gt (g.birth s) e with le | lt
    · exact le.trans (le_add_of_nonneg_left ((g.best H hd).nonneg s))
    obtain ⟨t,sub,big,keep,le⟩ := ok s size lt
    have part : t ∈ parts H s := (mem_parts H).mpr ⟨sub,.inr keep⟩
    refine le_trans ?_ (add_le_add_left ((g.raise hd).included part) e)
    simp only [raise,big.not_ge,↓reduceIte]
    rw [← min_add_add_right]
    exact le_min ((g.bounded s).trans (le_add_of_nonneg_right he)) le

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Dissimilarity
