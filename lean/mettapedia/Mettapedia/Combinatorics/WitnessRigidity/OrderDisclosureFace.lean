import Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosureCorners

/-!
# Tight sets and exposure of positive order profiles
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
open Finset DecisionObserver ObserverDensity
open scoped Classical

variable {I : Type*} [Fintype I]

noncomputable section

theorem unique_tight {ε : I → ℝ} (h : Allowed ε) {s t : Finset I}
    (hs : ∑ i ∈ s, ε i = inside ends unitWeight s)
    (ht : ∑ i ∈ t, ε i = inside ends unitWeight t) (he : s.card = t.card) :
    s = t := by
  by_contra hn
  have hh : (s ∩ t).card < s.card := by
    by_contra! hh
    have hu := eq_of_subset_of_card_le inter_subset_left hh
    exact hn (eq_of_subset_of_card_le (hu ▸ inter_subset_right) he.ge)
  have hc : ((s ∩ t).card : ℝ) < s.card := by exact_mod_cast hh
  rw [Allowed,transfer pairs_avoid pairs_nn] at h
  have hm := add_le_add (h (s ∪ t)) (h (s ∩ t))
  rw [sum_union_inter,hs,ht] at hm
  simp only [pairs_count,← he] at hm
  have hv : ((s ∪ t).card : ℝ) + (s ∩ t).card = s.card + (s.card : ℝ) := by
    exact_mod_cast (card_union_add_card_inter s t).trans (by rw [he])
  have hu : ((s ∪ t).card : ℝ) = 2 * s.card - (s ∩ t).card := by linarith
  rw [hu] at hm
  nlinarith [sq_pos_of_pos (sub_pos.mpr hc)]

def extend (x y : I → ℝ) (u : ℝ) (i : I) := x i + u * (x i - y i)

variable {n : ℕ} {p q : Equiv.Perm (Fin n)} {s t : Finset (Fin n)}

theorem shared_face {u : ℝ} (hu : 0 < u) (h : Allowed (extend (corner p) (corner q) u))
    (hs : s ∈ shapes (ranked p)) : ∑ i ∈ s, corner q i = inside ends unitWeight s := by
  have hh := (transfer pairs_avoid pairs_nn).mp h s
  have hg := (transfer pairs_avoid pairs_nn).mp (corner_allowed q) s
  simp only [extend,sum_add_distrib,← mul_sum,sum_sub_distrib,corner_tight hs] at hh
  exact le_antisymm (by nlinarith) hg

theorem same_record {u : ℝ} (hu : 0 < u) (h : Allowed (extend (corner p) (corner q) u)) :
    shapes (ranked p) = shapes (ranked q) := by
  apply eq_of_subset_of_card_le _ (by rw [single_order,single_order])
  intro s hs
  obtain ⟨i,hi,he⟩ := (ranked_shapes p _).mp hs
  have ht : first q i ∈ shapes (ranked q) := (ranked_shapes q _).mpr ⟨i,hi,rfl⟩
  have hh := unique_tight (corner_allowed q) (shared_face hu h hs) (corner_tight ht)
    (by rw [he,first_size,first_size])
  rwa [hh]

end

end Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
