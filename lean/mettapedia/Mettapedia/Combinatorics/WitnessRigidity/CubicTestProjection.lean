import Mettapedia.Combinatorics.WitnessRigidity.CubicTestLevels

/-!
# Deleting a doubled letter gives a bijection on each remaining alphabet
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubicTest
open Finset
open scoped Classical

variable {I : Type*} {a b c d : Probe I} {s t u : Finset I}
variable {w f g : I → ℚ} {L : List (Probe I)} {i j k : I}

theorem Levels.trichotomy {d : ℕ} (l : Levels a s d) (hi : i ∈ s) :
    a.height i = l.x ∨ a.height i = l.y ∨ a.height i = l.z := by
  have h := mem_image_of_mem a.height hi
  rwa [l.image,mem_insert,mem_insert,mem_singleton] at h

theorem Levels.cover {d : ℕ} (l : Levels a s d) {x : ℚ} (ne : x ≠ l.z)
    (hi : i ∈ s) (h : a.height i = x) : Nonempty {r : Levels a s d // r.x = x ∧ r.z = l.z} := by
  have m := l.trichotomy hi
  rw [h] at m
  rcases m with e|e|e
  · exact ⟨l,e.symm,rfl⟩
  · exact ⟨l.flip,e.symm,rfl⟩
  contradiction

theorem Levels.single (l : Levels a s 2) :
    ∃ i ∈ s, a.height i = l.z ∧ ∀ j ∈ s, a.height j = l.z → j = i := by
  have size := l.fz
  obtain ⟨i,eq⟩ := card_eq_one.mp (by omega : (fiber a s l.z).card = 1)
  have m : i ∈ fiber a s l.z := by rw [eq]; exact mem_singleton_self i
  exact ⟨i,(mem_filter.mp m).1,(mem_filter.mp m).2,fun j hj e =>
    mem_singleton.mp (eq ▸ (show j ∈ fiber a s l.z from mem_filter.mpr ⟨hj,e⟩))⟩

theorem Levels.singleton (l : Levels a s 2) (hi : i ∈ s) (hj : j ∈ s)
    (x : a.height i = l.z) (y : a.height j = l.z) : i = j := by
  obtain ⟨_,_,_,only⟩ := l.single
  exact (only i hi x).trans (only j hj y).symm

theorem projection (p : Costs s [a,b,c]) (five : s.card = 5) (l : Levels a s 2) :
    let t := s \ fiber a s l.x
    Set.InjOn b.height t ∧ t.image b.height = s.image b.height := by
  have small : (s \ fiber a s l.x).card = 3 := by
    rw [card_sdiff_of_subset (fiber_sub _ _ _),five,l.fx]
  have sub := pair (p.drop (Kill.level a s l.x)) small.le
  exact ⟨sub.2,eq_of_subset_of_card_le (image_mono _ sdiff_subset) (by
    rw [spectrum p.swap five,card_image_of_injOn sub.2,small])⟩

theorem avoids (p : Costs s [a,b,c]) (five : s.card = 5) (l : Levels a s 2)
    (r : Levels b s 2) (hi : i ∈ s) (z : b.height i = r.z) : a.height i ≠ l.x := by
  have h := mem_image_of_mem b.height hi
  rw [← (projection p five l).2] at h
  obtain ⟨j,hj,e⟩ := mem_image.mp h
  have eq := r.singleton (mem_sdiff.mp hj).1 hi (e.trans z) z
  subst j
  exact fun bad => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨hi,bad⟩)

theorem aligned (p : Costs s [a,b,c]) (five : s.card = 5)
    (l : Levels a s 2) (r : Levels b s 2) (hi : i ∈ s) :
    a.height i = l.z ↔ b.height i = r.z := by
  constructor
  · intro z
    exact ((r.trichotomy hi).resolve_left (avoids p.swap five r l hi z)).resolve_left
      (avoids p.swap five r.flip l hi z)
  intro z
  exact ((l.trichotomy hi).resolve_left (avoids p five l r hi z)).resolve_left
    (avoids p five l.flip r hi z)

theorem unique (p : Costs s [a,b,c]) (five : s.card = 5) (hi : i ∈ s) (hj : j ∈ s)
    (x : a.height i = a.height j) (y : b.height i = b.height j) : i = j := by
  obtain ⟨l⟩ := triple_levels p five
  have fresh (r : Levels a s 2) (ne : a.height i ≠ r.x) : i = j := by
    refine (projection p five r).1 ?_ ?_ y
    · exact mem_sdiff.mpr ⟨hi,fun m => ne (mem_filter.mp m).2⟩
    exact mem_sdiff.mpr ⟨hj,fun m => ne (x.trans (mem_filter.mp m).2)⟩
  by_cases e : a.height i = l.x
  · exact fresh l.flip (fun ec => l.xy (e.symm.trans ec))
  exact fresh l e

end Mettapedia.Combinatorics.WitnessRigidity.CubicTest
