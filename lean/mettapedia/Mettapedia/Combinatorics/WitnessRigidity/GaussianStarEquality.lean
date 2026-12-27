import Mettapedia.Combinatorics.WitnessRigidity.GaussianStarCount

/-!
# Counting equality forces a unique label and a missed point for each pair
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianStar
open AddMonoidAlgebra Complex PhaseChoice GaussianTerm Finset
open scoped Classical

variable {F : Frame} {y z : Row} {i j k : Idx} {S : Finset Row}

structure Full (F : Frame) (S : Finset Row) : Prop where
  ok : ∀ y ∈ S, F.Solves y
  diff : ∀ k, F.A k ≠ F.C
  large : 9 ≤ S.card

namespace Full

theorem filled (f : Full F S) (h : Tri i j k) :
    Disjoint (block S i) (block S j) ∧ (block S k).card = 3 := by
  have m := card_le_card (blocks_cover f.ok h)
  have p := card_union_le (block S i) (block S j)
  have q := card_union_le (block S i ∪ block S j) (block S k)
  have r := block_le f.ok i (f.diff i)
  have s := block_le f.ok j (f.diff j)
  have t := block_le f.ok k (f.diff k)
  have n := f.large
  rw [← card_union_eq_card_add_card]
  constructor <;> omega

theorem size (f : Full F S) (k : Idx) :
    (points S k).card = 2 ∧ (missed S k).card = 1 := by
  obtain ⟨i,j,h⟩ := sides k
  have p := (f.filled h).2
  have q := card_union_le (points S k) (missed S k)
  have m := missed_le f.ok k
  have n := points_le f.ok k (f.diff k)
  unfold block at p
  omega

theorem gap (f : Full F S) (k : Idx) : ∃ y ∈ S, Gap y k := by
  obtain ⟨y,h⟩ := card_pos.mp ((f.size k).2.symm ▸ (by decide : 0 < 1))
  exact ⟨y,mem_missed.mp h⟩

theorem another (f : Full F S) (k : Idx) (y : Row) : ∃ z ∈ S, Hits z k ∧ z ≠ y := by
  by_contra! h
  have b : points S k ⊆ {y} := by
    intro z g
    obtain ⟨hz,t⟩ := mem_points.mp g
    exact mem_singleton.mpr (h z hz t)
  have p := card_le_card b
  rw [(f.size k).1,card_singleton] at p
  omega

theorem unambiguous (f : Full F S) (e : y ∈ block S i) (d : y ∈ block S j) :
    i = j := by
  by_contra n
  obtain ⟨k,h⟩ := third n
  exact disjoint_left.mp (f.filled h).1 e d

theorem one_gap (f : Full F S) (b : y ∈ S) (u : Gap y i) (v : Gap y j) : i = j :=
  f.unambiguous (mem_union_right _ (mem_missed.mpr ⟨b,u⟩))
    (mem_union_right _ (mem_missed.mpr ⟨b,v⟩))

theorem one_hit (f : Full F S) (b : y ∈ S) (u : Hits y i) (v : Hits y j) : i = j :=
  f.unambiguous (mem_union_left _ (mem_points.mpr ⟨b,u⟩))
    (mem_union_left _ (mem_points.mpr ⟨b,v⟩))

theorem distinct (f : Full F S) : F.Distinct := by
  refine ⟨fun i j e => ?_,f.diff⟩
  by_contra n
  obtain ⟨k,h⟩ := third n
  obtain ⟨y,b,g⟩ := f.gap k
  exact (g.ne h (f.ok y b)) e

end Full

end Mettapedia.Combinatorics.WitnessRigidity.GaussianStar
