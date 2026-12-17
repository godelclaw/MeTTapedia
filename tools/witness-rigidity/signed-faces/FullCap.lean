import SixMinimum

/-!
# Large full layers in six-site minima

Counting the two signed letters leaves room for just two lower
incidences per column when there are sixteen full words. Every active
low column then has a signed deletion at equality on five sites.
-/

namespace SignedFaces.Six

open Finset Incidence

abbrev low (S : Row) := S.filter fun z => ¬Full z

structure Min (S : Row) (a : Z → ℚ) (c : ℚ) : Prop where
  size : S.card = 23
  legal : allowed c
  expr : expansion S a c

variable {S : Row} {a : Z → ℚ} {c : ℚ} {i j : I} {z : Z} {u : Letter}

theorem count_low (S : Row) : (cube S).card + (low S).card = S.card :=
  card_filter_add_card_filter_not Full

theorem count_column (S : Row) (i : I) :
    (cube S).card + (keep (low S) i 1).card = (keep S i 1).card := by
  have l : cube S = (keep S i 1).filter Full := by
    ext z
    rw [cube,keep,mem_filter,mem_filter,mem_filter]
    exact ⟨fun ⟨m,f⟩ => ⟨⟨m,f i⟩,f⟩,fun ⟨m,f⟩ => ⟨m.1,f⟩⟩
  have r : keep (low S) i 1 = (keep S i 1).filter fun z => ¬Full z := by
    ext z; simp [keep,low,and_right_comm]
  rw [l,r]
  exact card_filter_add_card_filter_not Full

theorem Min.bound (h : Min S a c) (i : I) (u : Letter) : 14 ≤ (keep S i u).card :=
  five.kept h.legal ⟨a,h.expr⟩ i u

theorem Min.pattern (h : Min S a c) (e : Omit S i u) :
    Pattern (keep S i u) i (coeff a i u) (-slope u * c) :=
  (distinct_patterns (SignedFaces.Five.columns Cube.regular)
    (SignedFaces.Five.zero Cube.regular Cube.balanced)
    _ _ _ _ (shift h.legal u) (contract (a := a) h.expr i u)).2 e

theorem Min.inc (h : Min S a c) (i : I) :
    (cube S).card + (keep (low S) i 1).card ≤ 18 := by
  rw [count_column]
  have := h.bound i 0
  have := h.bound i 2
  have := h.size
  have := lengths S i
  omega

theorem Min.cap (h : Min S a c) : (cube S).card ≤ 16 := by
  by_contra! e
  have q (i : I) := h.inc i
  have l : (cube S).card ≤ 18 := by have := q 0; omega
  have t := count_low S
  have := h.size
  obtain ⟨i,p⟩ : ∃ i, 0 < (keep (low S) i 1).card := by
    by_contra v
    have zero (z : Z) (m : z ∈ low S) (i : I) : z i = 1 := by
      by_contra d
      exact v ⟨i,card_pos.mpr ⟨z,mem_filter.mpr ⟨m,d⟩⟩⟩
    have low' : (low S).card ≤ 1 := card_le_one.mpr
      (fun x mx y my => funext fun i => (zero x mx i).trans (zero y my i).symm)
    omega
  have v := count_column S i
  have l := lengths S i
  have := h.bound i 0
  have := h.bound i 2
  have b : Omit S i 0 := by unfold Omit; omega
  have d : Omit S i 2 := by unfold Omit; omega
  have top0 := (h.pattern b).eight
  have top2 := (h.pattern d).eight
  have ub : (cube S).card ≤ (top (keep S i 0) i).card + (top (keep S i 2) i).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro z m
    obtain ⟨mz,fz⟩ := mem_filter.mp m
    apply mem_union.mpr
    by_cases w : z i = 0
    · exact .inr (mem_filter.mpr ⟨mem_filter.mpr ⟨mz,by rw [w]; decide⟩,fun j _ => fz j⟩)
    exact .inl (mem_filter.mpr ⟨mem_filter.mpr ⟨mz,w⟩,fun j _ => fz j⟩)
  omega

structure Many (S : Row) (a : Z → ℚ) (c : ℚ) : Prop extends Min S a c where
  full : (cube S).card = 16

variable (h : Many S a c)
include h

theorem Many.seven : (low S).card = 7 := by
  have := h.full
  have := h.size
  have := count_low S
  omega

theorem Many.limit (i : I) : (keep (low S) i 1).card ≤ 2 := by
  have := h.inc i
  have := h.full
  omega

theorem Many.sign (e : 0 < (keep (low S) i 1).card) : ∃ u, u ≠ 1 ∧ Omit S i u := by
  have := lengths S i
  have := h.bound i 0
  have := h.bound i 2
  have := h.size
  have := h.full
  have := count_column S i
  rcases show Omit S i 0 ∨ Omit S i 2 by unfold Omit; omega with q|q
  · exact ⟨0,by decide,q⟩
  exact ⟨2,by decide,q⟩

end SignedFaces.Six
