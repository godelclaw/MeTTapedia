import Mettapedia.Combinatorics.WitnessRigidity.LabelAffordable

/-!
# A deficit proportional to the number of columns larger than q
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Y L : Type*} {F : K → Finset Y} {d : Y}
variable {J U : Finset K} {q n : ℕ}

variable [Fintype K]

def little (F : K → Finset Y) (q : ℕ) := below F univ q

def big (F : K → Finset Y) (q : ℕ) := (little F q)ᶜ

def unguarded (F : K → Finset Y) (q : ℕ) (d : Y) := ∀ j ∈ incident F d, q < (F j).card

theorem mem_little {j : K} : j ∈ little F q ↔ (F j).card ≤ q := by simp [little,below]

theorem mem_big {j : K} : j ∈ big F q ↔ q < (F j).card := by simp [big,mem_little]

theorem split_count (F : K → Finset Y) (q : ℕ) :
    (little F q).card + (big F q).card = Fintype.card K := by
  rw [big,card_compl]
  have := card_le_univ (little F q)
  omega

variable [Fintype Y]

theorem high_charge (h : ∀ d, ¬ Affordable F q (incident F d)) :
    6 * (univ.filter (unguarded F q)).card ≤ 5 * ((big F q).card * q) := by
  let T := univ.filter (unguarded F q)
  let A (y : Y) := ∑ j ∈ big F q, if y ∈ F j then share q (F j) else 0
  have hh (d : Y) (hd : d ∈ T) : (6:ℝ) ≤ 5 * A d := by
    have hu := (mem_filter.mp hd).2
    have he : (big F q).filter (fun j => d ∈ F j) = incident F d := by
      ext j
      rw [mem_filter,mem_incident]
      exact ⟨fun h => h.2,fun hj => ⟨mem_big.mpr (hu j (mem_incident.mpr hj)),hj⟩⟩
    unfold A
    rw [← sum_filter,he]
    exact le_of_not_gt (fun hl => h d ⟨hl,hu⟩)
  have he := sum_le_sum hh
  have hp (d : Y) : 0 ≤ A d := sum_nonneg fun j _ => by
    split
    · exact share_pos _ _
    exact le_rfl
  have hl := sum_le_sum_of_subset_of_nonneg (f := A) (subset_univ T) (fun d _ _ => hp d)
  unfold A at hl
  rw [sum_comm (s := univ)] at hl
  have hc := hl.trans (sum_le_sum (s := big F q) (fun j _ => share_total q (F j)))
  rw [sum_const,nsmul_eq_mul] at hc
  rw [sum_const,nsmul_eq_mul,mul_comm,← mul_sum] at he
  exact_mod_cast he.trans (mul_le_mul_of_nonneg_left hc (by norm_num))

theorem deficit (h : ∀ d, ¬ Affordable F q (incident F d)) :
    6 * Fintype.card Y + (big F q).card * q ≤ 6 * (Fintype.card K * q) := by
  have he : univ ⊆ (little F q).biUnion F ∪ univ.filter (unguarded F q) := by
    intro d _
    by_cases hd : unguarded F q d
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hd⟩)
    unfold unguarded at hd
    push Not at hd
    obtain ⟨j,hj,hc⟩ := hd
    exact mem_union_left _ (mem_biUnion.mpr ⟨j,mem_little.mpr hc,mem_incident.mp hj⟩)
  have hl := (card_le_card he).trans (card_union_le _ _)
  rw [card_univ] at hl
  have hm := (card_biUnion_le (s := little F q) (t := F)).trans
    (sum_le_sum (fun j hj => mem_little.mp hj))
  rw [sum_const,smul_eq_mul] at hm
  have hc := high_charge h
  rw [← split_count F q,add_mul]
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
