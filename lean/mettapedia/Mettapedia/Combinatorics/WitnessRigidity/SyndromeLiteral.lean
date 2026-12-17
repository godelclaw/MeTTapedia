import Mettapedia.Combinatorics.WitnessRigidity.SyndromeProjection

/-!
# Reading a Boolean affine output after fixing a syndrome

For each output the direction of the possible exception is independent
of both the syndrome and the values fixed outside the input block.
The sign or constant can depend on both.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Syndrome

open Module

variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module F V]
  {c : ι → V} {d : ι → F} {Y T U A B S x y : Finset ι} {i j : ι}
variable {M : Finset (Finset ι)} {b : F}

def Wired (M : Finset (Finset ι)) (T : Finset ι) (i : ι) :=
  ∃ e : Bool, (∀ z ∈ M, bit F i z = flip e 0) ∨
    ∃ j ∈ T, ∀ z ∈ M, bit F i z = flip e (bit F j z)

theorem wired_const (h : ∀ z ∈ M, bit F i z = b) : Wired M T i := by
  obtain ⟨e,he⟩ : ∃ e : Bool, b ≠ 2 → b = flip e 0 := by clear h; revert b; decide
  refine ⟨e,.inl fun z hz => (h z hz).trans (he ?_)⟩
  rw [← h z hz]
  exact bit_ok i z

theorem wired_single (hj : j ∈ T) (a : F)
    (h : ∀ z ∈ M, bit F i z = b + a * bit F j z) : Wired M T i := by
  have law : ∀ b a : F, ∃ e : Bool, (∀ t : F, t ≠ 2 → b + a*t ≠ 2 → b+a*t = flip e 0) ∨
      (∀ t : F, t ≠ 2 → b + a*t ≠ 2 → b+a*t = flip e t) := by decide
  have ok (z) (hz : z ∈ M) : b + a * bit F j z ≠ 2 := (h z hz) ▸ bit_ok i z
  obtain ⟨e,k|k⟩ := law b a
  · exact ⟨e,.inl fun z hz => (h z hz).trans (k _ (bit_ok j z) (ok z hz))⟩
  exact ⟨e,.inr ⟨j,hj,fun z hz => (h z hz).trans (k _ (bit_ok j z) (ok z hz))⟩⟩

theorem Unary.wired (h : Unary c T d) (v : V)
    (r : ∀ z ∈ M, bit F i z = b + total d (z ∩ T))
    (fixed : ∀ z ∈ M, total c (z ∩ T) = v) : Wired M T i := by
  obtain ⟨p,hp⟩ := h
  let e (j) := d j - p (c j)
  have f (z) (hz : z ∈ M) : bit F i z = b + p v + ∑ j ∈ z ∩ T, e j := by
    rw [r z hz,← fixed z hz,total,total,map_sum]
    simp only [e,sum_sub_distrib]
    ring
  by_cases bad : ∃ j ∈ T, p (c j) ≠ d j
  · obtain ⟨j,hj,hb⟩ := bad
    have zero (k) (hk : k ∈ T) (n : k ≠ j) : e k = 0 := by
      exact sub_eq_zero.mpr (by
        by_contra ne
        exact n (card_le_one.mp hp k (mem_filter.mpr ⟨hk,Ne.symm ne⟩) j
          (mem_filter.mpr ⟨hj,hb⟩)))
    refine wired_single (b := b + p v) hj (e j) ?_
    intro z hz
    rw [f z hz]
    by_cases hjz : j ∈ z
    · rw [sum_eq_single_of_mem j (mem_inter.mpr ⟨hjz,hj⟩)
        (fun k hk => zero k (mem_inter.mp hk).2)]
      simp [bit,hjz]
    rw [sum_eq_zero (fun k hk => zero k (mem_inter.mp hk).2 (by
      rintro rfl; exact hjz (mem_inter.mp hk).1))]
    simp [bit,hjz]
  push Not at bad
  refine wired_const (b := b + p v) fun z hz => ?_
  rw [f z hz,sum_eq_zero (fun k hk => show e k = 0 from
    sub_eq_zero.mpr (bad k (mem_inter.mp hk).2).symm),add_zero]

end Syndrome

end Mettapedia.Combinatorics.WitnessRigidity
