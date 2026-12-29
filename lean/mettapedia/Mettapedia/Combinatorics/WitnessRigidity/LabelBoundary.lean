import Mettapedia.Combinatorics.WitnessRigidity.LabelTightEdit

/-!
# The only obstructions at the threshold are uniform partitions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Y L : Type*} {F : K → Finset Y} {d : Y}
variable {J U : Finset K} {q n : ℕ}

variable [Fintype K]

def weight (F : K → Finset Y) (q : ℕ) (d : Y) := ∑ j ∈ incident F d, share q (F j)

/-- Each point belongs to exactly one column, which has size q.
This local version also allows unused indices. -/
def Parts (F : K → Finset Y) (q : ℕ) :=
  ∀ d, ∃ j, (F j).card = q ∧ incident F d = {j}

theorem weight_ge {j : K} (hj : d ∈ F j) (hs : (F j).card ≤ q) :
    1 ≤ share q (F j) ∧ share q (F j) ≤ weight F q d := by
  have hh := card_pos.mpr (show (F j).Nonempty from ⟨_,hj⟩)
  refine ⟨?_,single_le_sum (f := fun i => share q (F i))
    (fun _ _ => share_pos _ _) (mem_incident.mpr hj)⟩
  rw [share,le_div_iff₀ (Nat.cast_pos.mpr hh),one_mul]
  exact_mod_cast hs

theorem single_part (hw : weight F q d ≤ 1) (h : ¬ Tight F q (incident F d)) :
    ∃ j, (F j).card = q ∧ incident F d = {j} := by
  obtain ⟨j,hj,hs⟩ : ∃ j ∈ incident F d, (F j).card ≤ q := by
    by_contra! hn
    exact h ⟨hw,hn⟩
  have hd := mem_incident.mp hj
  have hp := card_pos.mpr (show (F j).Nonempty from ⟨_,hd⟩)
  have he := weight_ge hd hs
  have hl := he.2.trans hw
  rw [share,div_le_iff₀ (Nat.cast_pos.mpr hp),one_mul] at hl
  refine ⟨j,le_antisymm hs (Nat.cast_le.mp hl),eq_singleton_iff_unique_mem.mpr ⟨hj,?_⟩⟩
  intro i hi
  by_contra hn
  have hf := card_pos.mpr (show (F i).Nonempty from ⟨_,mem_incident.mp hi⟩)
  have hq : 0 < q := by omega
  have hc : 0 < share q (F i) := by unfold share;positivity
  have hu : ({i,j} : Finset K) ⊆ incident F d := insert_subset hi (singleton_subset_iff.mpr hj)
  have hh := (sum_le_sum_of_subset_of_nonneg (f := fun i => share q (F i)) hu
    (fun _ _ _ => share_pos _ _)).trans hw
  rw [sum_pair hn] at hh
  exact (not_lt_of_ge hh) (lt_of_le_of_lt he.1 (lt_add_of_pos_left _ hc))

variable [Fintype Y]

theorem total_weight (F : K → Finset Y) (q : ℕ) :
    ∑ d, weight F q d ≤ (Fintype.card K : ℝ) * q := by
  simp only [weight,incident,sum_filter]
  rw [sum_comm]
  exact (sum_le_sum (s := univ) (fun j _ => share_total q (F j))).trans_eq (by simp)

theorem tight_or_parts (F : K → Finset Y) (h : Fintype.card K * q ≤ Fintype.card Y) :
    (∃ d, Tight F q (incident F d)) ∨ Parts F q := by
  by_cases he : ∃ d, Tight F q (incident F d)
  · exact Or.inl he
  push Not at he
  have hl (d : Y) : 1 ≤ weight F q d := by
    by_contra! hh
    obtain ⟨j,hj,hu⟩ := single_part hh.le (he d)
    have hd := mem_incident.mp (show j ∈ incident F d by simp [hu])
    have hc := weight_ge hd hj.le
    exact hh.not_ge (hc.1.trans hc.2)
  right
  intro d
  apply single_part _ (he d)
  by_contra! ht
  have hh := sum_lt_sum (s := univ) (fun j _ => hl j) ⟨d,mem_univ _,ht⟩
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
  exact (hh.trans_le (total_weight F q)).not_ge (by exact_mod_cast h)

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
