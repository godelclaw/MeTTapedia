import Mettapedia.Combinatorics.WitnessRigidity.RootPackingSegment

/-!
# Growing the invariant at a maximal feasible segment
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RootPacking
open Finset
open scoped Classical

variable {X I : Type*}

noncomputable section

variable {G : System I X} {P A K : Parts I X} {i j r : I} {S T : Finset X} {a b : X}
    {t : I → ℕ}
variable [Fintype X]

theorem Frame.segment (f : Frame G t r A K) (hb : Free K b) (h : Touch G A b) :
    ∃ i S, Segment G t K i b S ∧ ∀ T, Segment G t K i b T → T.card ≤ S.card := by
  obtain ⟨P,p⟩ := f.extend
  have hn : ∃ i, b ∈ P i := by
    by_contra! h₁
    exact f.stable p h₁ h
  obtain ⟨i,hi⟩ := hn
  obtain ⟨U,hu,h₀,h₁,h₂,h₃⟩ := G.before (f.part i) (p.ok i) (p.incl i) hi (hb i)
  have he : Segment G t K i b U := ⟨hu,h₀,h₂,h₃,P,p,insert_subset hi h₁⟩
  let L := univ.filter (Segment G t K i b)
  obtain ⟨S,hs,hm⟩ := L.exists_max_image card ⟨U,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  exact ⟨i,S,(mem_filter.mp hs).2,fun T ht => hm T (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩

omit [Fintype X] in
theorem Frame.advance (f : Frame G t r A K) (h : Touch G A b) (s : Segment G t K i b S)
    (hm : ∀ T, Segment G t K i b T → T.card ≤ S.card) :
    Frame G t r (Function.update A i S) (Function.update K i (insert b S)) := by
  have hi : i ≠ r := by
    rintro rfl
    exact s.bound.not_ge (f.size ▸ card_le_card s.sub)
  have hr := Ne.symm hi
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j
    by_cases hj : j = i
    · simp [hj,s.ok]
    · simpa [hj] using f.active j
  · intro j
    by_cases hj : j = i
    · simp [hj,s.last]
    · simpa [hj] using f.part j
  · intro j
    by_cases hj : j = i
    · simp [hj]
    · simpa [hj] using f.sub j
  · simpa [hr] using f.full
  · simpa [hr] using f.size
  · intro j hj
    by_cases he : j = i
    · simp [he,card_insert_of_notMem s.missing]
    · simpa [he] using f.gap j hj
  · obtain ⟨P,p,hs⟩ := s.extend
    refine ⟨P,p.toPack,fun j => ?_⟩
    by_cases he : j = i
    · simpa [he] using hs
    · simpa [he] using p.incl j
  · rintro Q a q ha ⟨j,hj⟩
    have q₀ := q.restrict (s.sub.trans (subset_insert _ _))
    by_cases he : j = i
    · subst j
      rw [Function.update_self] at hj
      have hh : insert b S ⊆ Q i := by simpa using q.incl i
      rcases (show S.card + 1 ≤ t i from s.bound).eq_or_lt with hc|hc
      · obtain ⟨P,p,hb⟩ := s.swap q₀ hh ha hj hc
        exact f.stable p hb h
      · have ho : a ∉ S := fun ha' => ha i (hh (mem_insert_of_mem ha'))
        have hl := hm _ (s.advance q₀ hh ha hj hc)
        rw [card_insert_of_notMem ho] at hl
        omega
    · rw [Function.update_of_ne he] at hj
      exact f.stable q₀ ha ⟨j,hj⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.RootPacking
