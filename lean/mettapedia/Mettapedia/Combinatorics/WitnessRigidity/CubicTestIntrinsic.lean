import Mettapedia.Combinatorics.WitnessRigidity.CubicTestMidpoint

/-!
# Overlapping optima determine the same letters and midpoint
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubicTest
open Finset
open scoped Classical

variable {I : Type*} {a b c d : Probe I} {s t u : Finset I}
variable {w f g : I → ℚ} {L : List (Probe I)} {i j k : I}

theorem full_image (p : Costs s [a,b,c]) (five : s.card = 5)
    (sub : s ⊆ t) (flat : Flat a t) : s.image a.height = t.image a.height :=
  eq_of_subset_of_card_le (image_mono _ sub) (by rw [spectrum p five]; exact a.cap t flat)

theorem centroid (e : Exact s w [a,b,c]) (five : s.card = 5) (l : Levels a s 2) :
    ∑ x ∈ s.image a.height, x = 3*l.z := by
  rw [l.image,sum_insert (by simp [l.xy,l.xz]),sum_insert (by simp [l.yz]),
    sum_singleton,← add_assoc,midpoint e.swap five l]
  ring

theorem same_middle (e : Exact s w [a,b,c]) (h : Exact t f [a,b,c])
    (five : s.card = 5) (size : t.card = 5) (hi : i ∈ s) (hit : i ∈ t)
    (l : Levels a s 2) (l' : Levels a t 2) : l.z = l'.z := by
  have p : Costs s [a,b,c] := ⟨_,e⟩
  have q : Costs t [a,b,c] := ⟨_,h⟩
  have flat := (plane p five).join (plane q size) hi hit
  apply mul_left_cancel₀ (by decide : (3:ℚ) ≠ 0)
  rw [← centroid e five l,← centroid h size l',full_image p five subset_union_left flat,
    full_image q size subset_union_right flat]

theorem heavy_value (e : Exact s w [a,b,c]) (five : s.card = 5)
    (l : Levels a s 2) (m : Levels b s 2) (n : Levels c s 2)
    (hi : i ∈ s) (heavy : a.height i ≠ l.z) :
    w i * ((2*(a.height i - l.z)) * ((2*(b.height i - m.z)) * (c.height i - n.z))) = 1 := by
  have p : Costs s [a,b,c] := ⟨_,e⟩
  have other := mt (aligned p five l m hi).mpr heavy
  obtain ⟨u,hx,hz⟩ := l.cover heavy hi rfl
  obtain ⟨v,hy,hw⟩ := m.cover other hi rfl
  have dx : 2 * (a.height i - l.z) = a.height i - u.y := by
    rw [← hx,← hz,mul_sub,← midpoint e.swap five u]
    ring
  have dy : 2 * (b.height i - m.z) = b.height i - v.y := by
    rw [← hy,← hw,mul_sub,← midpoint e five v]
    ring
  rw [dx,dy]
  exact isolate e five u v n hi hx.symm hy.symm

/-- Two shared indices suffice. At least one coefficient agrees and is nonzero. -/
theorem shared (e : Exact s w [a,b,c]) (h : Exact t f [a,b,c])
    (five : s.card = 5) (size : t.card = 5) (many : 2 ≤ u.card)
    (left : u ⊆ s) (right : u ⊆ t) : ∃ i ∈ u, w i = f i ∧ w i ≠ 0 := by
  have p : Costs s [a,b,c] := ⟨_,e⟩
  have q : Costs t [a,b,c] := ⟨_,h⟩
  obtain ⟨l⟩ := triple_levels p five
  obtain ⟨i,hi,ne⟩ : ∃ i ∈ u, a.height i ≠ l.z := by
    by_contra! all
    have le := card_le_card (show u ⊆ fiber a s l.z from
      fun _ m => mem_filter.mpr ⟨left m,all _ m⟩)
    have cap := l.fz
    omega
  obtain ⟨l'⟩ := triple_levels q size
  obtain ⟨m⟩ := triple_levels p.swap five
  obtain ⟨m'⟩ := triple_levels q.swap size
  obtain ⟨n⟩ := triple_levels p.left.swap five
  obtain ⟨n'⟩ := triple_levels q.left.swap size
  have ea := same_middle e h five size (left hi) (right hi) l l'
  have eb := same_middle e.swap h.swap five size (left hi) (right hi) m m'
  have ec := same_middle e.left.swap h.left.swap five size (left hi) (right hi) n n'
  have hs := heavy_value e five l m n (left hi) ne
  rw [ea,eb,ec] at hs
  rw [ea] at ne
  have ht := heavy_value h size l' m' n' (right hi) ne
  exact ⟨i,hi,mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hs) (hs.trans ht.symm),
    left_ne_zero_of_mul_eq_one hs⟩

end Mettapedia.Combinatorics.WitnessRigidity.CubicTest
