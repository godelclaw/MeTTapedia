import Mettapedia.Combinatorics.WitnessRigidity.GaussianStarUnique

/-!
# Counting the three planes and their exceptional points
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianStar
open AddMonoidAlgebra Complex PhaseChoice GaussianTerm Finset
open scoped Classical

variable {F : Frame} {y z : Row} {i j k : Idx} {S : Finset Row}

noncomputable def points (S : Finset Row) (k : Idx) := S.filter (fun y => Hits y k)
noncomputable def missed (S : Finset Row) (k : Idx) := S.filter (fun y => Gap y k)
noncomputable def block (S : Finset Row) (k : Idx) := points S k ∪ missed S k

theorem mem_points : y ∈ points S k ↔ y ∈ S ∧ Hits y k := mem_filter
theorem mem_missed : y ∈ missed S k ↔ y ∈ S ∧ Gap y k := mem_filter

theorem missed_le (a : ∀ y ∈ S, F.Solves y) (k : Idx) :
    (missed S k).card ≤ 1 := by
  apply card_le_one.mpr
  intro y u z v
  obtain ⟨p,q⟩ := mem_missed.mp u
  obtain ⟨r,s⟩ := mem_missed.mp v
  exact q.only s (a _ p) (a _ r)

theorem points_le (a : ∀ y ∈ S, F.Solves y) (k : Idx) (n : F.A k ≠ F.C) :
    (points S k).card ≤ 2 := by
  by_cases b : (points S k).card ≤ 1
  · omega
  rw [card_le_one] at b
  push Not at b
  obtain ⟨y,h,z,l,ne⟩ := b
  obtain ⟨p,q⟩ := mem_points.mp h
  obtain ⟨r,s⟩ := mem_points.mp l
  refine le_trans (card_le_card (show points S k ⊆ {y,z} from ?_)) card_le_two
  intro w t
  obtain ⟨u,v⟩ := mem_points.mp t
  simpa using q.two_points s v (a y p) (a z r) (a w u) ne n

theorem blocks_cover (a : ∀ y ∈ S, F.Solves y) (h : Tri i j k) :
    S ⊆ block S i ∪ block S j ∪ block S k := by
  intro y p
  have exists_block : ∃ t, y ∈ block S t := by
    by_cases b : Miss y
    · obtain ⟨t,g⟩ := b.gap (a _ p)
      exact ⟨t,mem_union_right _ (mem_missed.mpr ⟨p,g⟩)⟩
    unfold Miss at b
    push Not at b
    obtain ⟨t,g⟩ := b
    exact ⟨t,mem_union_left _ (mem_points.mpr ⟨p,g⟩)⟩
  obtain ⟨t,u⟩ := exists_block
  simp only [mem_union]
  rcases h.all t with rfl | rfl | rfl <;> tauto

theorem block_le (a : ∀ y ∈ S, F.Solves y) (k : Idx) (n : F.A k ≠ F.C) :
    (block S k).card ≤ 3 :=
  le_trans (card_union_le _ _) (Nat.add_le_add (points_le a k n) (missed_le a k))

theorem nine (a : ∀ y ∈ S, F.Solves y) (n : ∀ k, F.A k ≠ F.C) : S.card ≤ 9 := by
  have m := card_le_card (blocks_cover a (show Tri 0 1 2 by unfold Tri; decide))
  have p := card_union_le (block S 0) (block S 1)
  have q := card_union_le (block S 0 ∪ block S 1) (block S 2)
  have i := block_le a 0 (n 0)
  have j := block_le a 1 (n 1)
  have k := block_le a 2 (n 2)
  omega

end Mettapedia.Combinatorics.WitnessRigidity.GaussianStar
