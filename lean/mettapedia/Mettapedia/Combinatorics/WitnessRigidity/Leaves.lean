import Mettapedia.Combinatorics.WitnessRigidity.Contraction

/-!
# When a contraction loses a variable

Suppose a sign outside the contracted pair disappears. In the opposite
contraction it becomes a leaf joined to the merged sign. Every edge
along this leaf has at least one nonzero endpoint. At density one half
the edge has exactly one such endpoint. Three leaves incident to one
vertex would then have pairwise opposite differences at any zero.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Spin
open scoped symmDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i j k : ι} {x : Finset ι}
variable {f g : Finset ι → F} {A B : ι → ι → F} {e : F} {S T : Finset ι}

structure Leaf (f : Finset ι → F) (j k : ι) : Prop where
  ne : k ≠ j
  changes : ∀ x, f x ≠ f (turn k x)
  stable : ∀ i, i ≠ k → i ≠ j → ∀ x,
    f (turn i x) - f (turn k (turn i x)) = f x - f (turn k x)

theorem Quadratic.lost_leaf (q : Quadratic f A) (ne : i ≠ j) (he : e ≠ 0)
    (hk : k ∈ vertices A) (ki : k ≠ i) (kj : k ≠ j)
    (h : k ∉ vertices (merge A i j e)) : Leaf (contract f A i j (-e)) j k := by
  have z : ∀ l, merge A i j e k l = 0 := by simpa [mem_vertices] using h
  have rest (l) (li : l ≠ i) (lj : l ≠ j) : A k l = 0 :=
    (merge_rest ki kj li lj q.diag).symm.trans (z l)
  have last : A k j + e * A k i = 0 := by
    simpa [merge,ki,kj,ne.symm] using z j
  have edge : A k i ≠ 0 := by
    intro hz
    rw [hz,mul_zero,add_zero] at last
    obtain ⟨l,hl⟩ := mem_vertices.mp hk
    by_cases li : l = i
    · exact hl (li.symm ▸ hz)
    by_cases lj : l = j
    · exact hl (lj.symm ▸ last)
    exact hl (rest l li lj)
  have nz : A k j + -e * A k i ≠ 0 := by
    rw [neg_mul,← sub_eq_add_neg,ne_eq,sub_eq_zero]
    intro eq
    rw [eq,twice] at last
    exact neg_ne_zero.mpr (mul_ne_zero he edge) last
  let c := A k j + -e * A k i
  have eq (x) : contract f A i j (-e) x - contract f A i j (-e) (turn k x) =
      spin k x * (spin j x * c) := by
    rw [(q.contracted ne (-e)).diff,linear,sum_eq_single j]
    · simp [c,merge,ki,kj,ne.symm]
    · intro l _ lj
      by_cases li : l = i
      · simp [merge,li]
      rw [merge_rest ki kj li lj q.diag,rest l li lj,mul_zero]
    · simp
  refine ⟨kj,fun x => sub_ne_zero.mp ?_,?_⟩
  · rw [eq]
    exact mul_ne_zero (spin_ne _ _) (mul_ne_zero (spin_ne _ _) nz)
  intro l lk lj x
  rw [eq,eq,spin_other lk.symm,spin_other lj.symm]

omit [Fintype ι] in
theorem Leaf.edge (h : Leaf f j k) (x : Finset ι) :
    1 ≤ present (f x) + present (f (turn k x)) := by
  by_cases hx : f x = 0
  · have ne := h.changes x
    rw [hx] at ne
    rw [present_ne (Ne.symm ne)]
    omega
  rw [present_ne hx]
  omega

theorem Leaf.half (h : Leaf f j k) : 2^Fintype.card ι ≤ 2 * weight f := by
  have b := sum_le_sum (s := univ) (fun x _ => h.edge x)
  rw [sum_const_nat (m := 1) (fun _ _ => rfl),card_univ,Fintype.card_finset,mul_one,
    sum_add_distrib,sum_turn k (fun x => present (f x)),present_sum] at b
  omega

theorem Leaf.alternates (h : Leaf f j k) (w : 2 * weight f ≤ 2^Fintype.card ι)
    (hx : f x ≠ 0) : f (turn k x) = 0 := by
  by_contra hn
  have lt : 1 < present (f x) + present (f (turn k x)) := by
    rw [present_ne hx,present_ne hn]; decide
  have b := sum_lt_sum (s := univ) (fun x _ => h.edge x) ⟨x,mem_univ _,lt⟩
  rw [sum_const_nat (m := 1) (fun _ _ => rfl),card_univ,Fintype.card_finset,mul_one,
    sum_add_distrib,sum_turn k (fun x => present (f x)),present_sum] at b
  omega

theorem Leaf.opposite (a : Leaf f j i) (b : Leaf f j k) (ne : i ≠ k)
    (w : 2 * weight f ≤ 2^Fintype.card ι) (hx : f x = 0) :
    f (turn i x) = -f (turn k x) := by
  have hn := a.changes x
  rw [hx] at hn
  have eq := b.stable i ne a.ne x
  rwa [b.alternates w (Ne.symm hn),sub_zero,hx,zero_sub] at eq

theorem leaves_bound (h : ∀ i ∈ S, Leaf f j i) (w : 2 * weight f ≤ 2^Fintype.card ι) :
    S.card ≤ 2 := by
  by_contra! hS
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp hS
  have hz : ∃ x, f x = 0 := by
    by_cases he : f ∅ = 0
    · exact ⟨_,he⟩
    exact ⟨_,(h a ha).alternates w he⟩
  obtain ⟨x,hx⟩ := hz
  have e₁ := (h a ha).opposite (h b hb) ab w hx
  have e₂ := (h a ha).opposite (h c hc) ac w hx
  have e₃ := (h b hb).opposite (h c hc) bc w hx
  have hn := (h c hc).changes x
  rw [hx] at hn
  rw [e₃,neg_neg,e₂] at e₁
  exact (show ∀ z : F, 0 ≠ z → -z ≠ z by decide) _ hn e₁

/-- The active vertices outside the contracted pair. -/
def outside (A : ι → ι → F) (i j : ι) := vertices A \ {i,j}

theorem mem_outside : k ∈ outside A i j ↔ k ∈ vertices A ∧ k ≠ i ∧ k ≠ j := by
  simp [outside]

theorem outside_size (A : ι → ι → F) (i j : ι) :
    (vertices A).card ≤ (outside A i j).card + 2 :=
  card_le_card_sdiff_add_card.trans (Nat.add_le_add_left card_le_two _)

def Light (f : Finset ι → F) := 8 * weight f ≤ 3 * 2^Fintype.card ι

structure MinimumBound (f : Finset ι → F) (A : ι → ι → F) : Prop where
  lower : 2^Fintype.card ι ≤ 4 * weight f
  sharp : 4 * weight f = 2^Fintype.card ι → (vertices A).card ≤ 4

theorem Quadratic.retains (q : Quadratic f A) (ne : i ≠ j) (he : e ≠ 0)
    (big : 9 ≤ (vertices A).card) (lf : Light f)
    (small : MinimumBound (contract f A i j e) (merge A i j e)) :
    outside A i j ⊆ vertices (merge A i j e) := by
  let S := outside A i j \ vertices (merge A i j e)
  have leaves (k) (hk : k ∈ S) : Leaf (contract f A i j (-e)) j k := by
    obtain ⟨hk,hn⟩ := mem_sdiff.mp hk
    obtain ⟨ha,ki,kj⟩ := mem_outside.mp hk
    exact q.lost_leaf ne he ha ki kj hn
  intro k hk
  by_contra hn
  have high := (leaves k (mem_sdiff.mpr ⟨hk,hn⟩)).half
  have := small.lower
  have := q.split he i j
  unfold Light at lf
  have hc := small.sharp (by omega)
  have hb : S.card ≤ 2 := leaves_bound leaves (by omega)
  have ht : (outside A i j).card ≤ S.card + (vertices (merge A i j e)).card :=
    card_le_card_sdiff_add_card
  have := outside_size A i j
  omega

end Spin
end Mettapedia.Combinatorics.WitnessRigidity
