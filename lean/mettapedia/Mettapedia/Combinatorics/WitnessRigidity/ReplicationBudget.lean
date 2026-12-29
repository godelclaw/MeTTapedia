import Mettapedia.Combinatorics.WitnessRigidity.ReplicationImage

/-!
# The exact worst replication number on a bounded support
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Replication
open Finset CrossRead CrossMass SkipTrace SkipProgram ProbeProjection
open scoped Classical

noncomputable section

variable {I J K : Type*} {p : Wiring I J} {q : Wiring J K}
variable {h l : List I} {i : I} {j : J}

theorem lift_set {u : Finset J} {s : Finset I} (hs : s ⊆ p.support u) :
    ∃ t ⊆ u, t.card ≤ s.card ∧ p.support t = s := by
  have he (i : ↥s) : ∃ j ∈ u, p.tap j = some i.val :=
    (p.mem_support u i.val).mp (hs i.property)
  choose f hf hg using he
  refine ⟨univ.image f,?_,?_,?_⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact hf i
  · simpa using card_image_le (s := (univ : Finset ↥s)) (f := f)
  · ext i
    rw [Wiring.mem_support]
    constructor
    · rintro ⟨j,hj,h⟩
      obtain ⟨a,_,rfl⟩ := mem_image.mp hj
      exact (Option.some.inj ((hg a).symm.trans h)) ▸ a.property
    · intro hi
      let a : ↥s := ⟨i,hi⟩
      exact ⟨f a,mem_image_of_mem _ (mem_univ _),hg a⟩

theorem attained (p : Wiring I J) (u : Finset J) (r : ℕ) :
    ∃ l : List J, l.toFinset = u ∧ (reused l).card ≤ r ∧
      (reused (p.trace l)).card = min (p.support u).card ((aliases p u).card + r) := by
  let v := p.support u \ aliases p u
  obtain ⟨s,hs,hh⟩ := exists_subset_card_eq (min_le_right r v.card)
  obtain ⟨t,ht,ht',he⟩ := lift_set (p := p) (u := u)
    (show s ⊆ p.support u from hs.trans sdiff_subset)
  have he' : reused (u.toList ++ t.toList) = t := by
    rw [reused_append,reused_nodup (nodup_toList _),reused_nodup (nodup_toList _),
      toList_toFinset,toList_toFinset,inter_eq_right.mpr ht,empty_union,empty_union]
  have hu : (u.toList ++ t.toList).toFinset = u := by simp [union_eq_left.mpr ht]
  refine ⟨_,hu,by rw [he']; exact ht'.trans (hh.le.trans (min_le_left _ _)),?_⟩
  have hd : Disjoint s (aliases p u) := disjoint_left.mpr fun _ hi => (mem_sdiff.mp (hs hi)).2
  rw [reused_trace,he',hu,he,card_union_of_disjoint hd,hh]
  have ha : aliases p u ⊆ p.support u := filter_subset _ _
  have hh' : v.card = (p.support u).card - (aliases p u).card := card_sdiff_of_subset ha
  have := card_le_card ha
  omega

theorem exact_budget (p : Wiring I J) (u : Finset J) (r b : ℕ) :
    (∀ l : List J, l.toFinset ⊆ u → (reused l).card ≤ r → (reused (p.trace l)).card ≤ b) ↔
      min (p.support u).card ((aliases p u).card + r) ≤ b := by
  constructor
  · intro h
    obtain ⟨l,hl,hr,he⟩ := attained p u r
    rw [← he]
    exact h l hl.le hr
  · intro h l hl hr
    have hh := (optimal p u _).mpr le_rfl l hl
    have hs := reused_sub (p.trace l)
    rw [← Wiring.support_trace] at hs
    have he := card_le_card (hs.trans (support_sub p hl))
    omega

end

end Mettapedia.Combinatorics.WitnessRigidity.Replication
