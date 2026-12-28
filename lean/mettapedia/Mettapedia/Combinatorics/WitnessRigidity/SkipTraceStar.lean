import Mettapedia.Combinatorics.WitnessRigidity.SkipTracePrice

/-!
# Star witnesses before and after the other blocks have been observed
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipTrace
open Finset CrossMass CrossRead SkipLaw
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {x y z : Bits I} {i j : I} {U F : Finset I}
variable {b : Block I} {d : B → Block I} {a c : B} {w m : Bits I → ℝ} {P : Bits I → Prop}
variable [Fintype B]
variable [Fintype I]
variable {side : I → Bool} {t : Bool} {O : Bits I → Finset I}
variable {h r e : ℕ}

def Private (d : B → Block I) (a : B) (x : Bits I) (i : I) :=
  i ∈ (d a).reads x ∧ ∀ k, i ∈ (d k).reads x → k = a

def Skip (d : B → Block I) (x : Bits I) (i : I) := ∀ k, i ∉ (d k).reads x

omit [Fintype I] in
theorem Private.out (h : Private d a x i) (c : B) : i ∉ outside d a c x := by
  intro hi
  obtain ⟨k,hk,hg⟩ := mem_biUnion.mp hi
  exact (mem_filter.mp hk).2.1 (h.2 k hg)

omit [Fintype I] in
theorem Private.out' (h : Private d c x i) (a : B) : i ∉ outside d a c x := by
  intro hi
  obtain ⟨k,hk,hg⟩ := mem_biUnion.mp hi
  exact (mem_filter.mp hk).2.2 (h.2 k hg)

omit [Fintype I] in
theorem Skip.out (h : Skip d x i) (a c : B) : i ∉ outside d a c x := by
  intro hi
  obtain ⟨k,_,hg⟩ := mem_biUnion.mp hi
  exact h k hg

structure Star (G : I → I → Prop) (d : B → Block I) (a c : B)
    (side : I → Bool) (t : Bool) (x : Bits I) (i j k : I) : Prop where
  left : Private d a x i
  right : Private d c x j
  skip : Skip d x k
  first : G i k
  second : G j k
  freeL : Clear G x i
  freeR : Clear G x j
  colorL : side i = t
  colorR : side j = t

def Stars (G : I → I → Prop) (d : B → Block I) (a c : B)
    (side : I → Bool) (t : Bool) (x : Bits I) (h : ℕ) :=
  ∃ u v k : Fin h → I, Pairs u v ∧ Function.Injective k ∧
    ∀ l, Star G d a c side t x (u l) (v l) (k l)

omit [Fintype I] in
theorem Star.after {k : I} (s : Star G d a c side t x i j k) (hn : a ≠ c)
    (ha : Agrees z x U) (hu : U = outside d a c x) :
    SkippedStar (residual G U) (view I) (view I)
      (recordOf (d a) U z x) (recordOf (d c) U z x) i j k := by
  have hk : k ∉ U := hu.symm ▸ s.skip.out a c
  have hi : i ∉ U := hu.symm ▸ s.left.out c
  have hj : j ∉ U := hu.symm ▸ s.right.out' a
  refine ⟨⟨s.first,hi,hk⟩,⟨s.second,hj,hk⟩,?_,?_,?_,?_⟩ <;> rw [reads_id _ ha]
  · exact fun h => s.skip _ (mem_sdiff.mp h).1
  · exact fun h => s.skip _ (mem_sdiff.mp h).1
  · exact fun h => hn (s.left.2 _ (mem_sdiff.mp h).1).symm
  · exact fun h => hn (s.right.2 _ (mem_sdiff.mp h).1)

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipTrace
