import Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueriesCombine

/-!
# The counting condition suffices even after deletions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueries
open Finset
open scoped Classical

variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]

noncomputable section

omit [Fintype V] [DecidableEq W] in
theorem label_block [Nonempty W] (H : Finset V) (h : H.card ≤ Fintype.card W) :
    ∃ j : V → W, Set.InjOn j ↑H := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥H ≤ Fintype.card W by simpa)
  let g (x : V) := if h : x ∈ H then j ⟨x,h⟩ else Classical.arbitrary W
  refine ⟨g,?_⟩
  intro x hx y hy he
  rw [show g x = j ⟨x,hx⟩ from dite_eq_left _,show g y = j ⟨y,hy⟩ from dite_eq_left _] at he
  exact congrArg Subtype.val (j.injective he)

theorem split_capacity {n h k q : ℕ} (hn : 0 < n) (hh : 0 < h) (hk : k = n - min n h)
    (hq : 2^n-1 ≤ (2^h-1)*q) :
    ∃ r, 2^k + r ≤ q ∧ 2^k-1 ≤ (2^h-1)*r := by
  have hp : 1 < 2^n := one_lt_pow₀ (by decide) hn.ne'
  have hb : 1 < 2^h := one_lt_pow₀ (by decide) hh.ne'
  by_cases hs : n ≤ h
  · have : k = 0 := by omega
    have hpos : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      omega
    refine ⟨0,?_,?_⟩ <;> simp only [this,pow_zero,mul_zero] <;> omega
  have he : (2^h-1)*2^k + 2^k = 2^n := by
    rw [← Nat.succ_mul, show Nat.succ (2^h-1) = 2^h by omega, ← pow_add,show h+k=n by omega]
  have hc : 0 < 2^k := by positivity
  have ht : 2^k ≤ q := by
    by_contra! hlt
    have := Nat.mul_lt_mul_of_pos_left hlt (show 0 < 2^h - 1 by omega)
    omega
  refine ⟨q-2^k,by omega,?_⟩
  rw [Nat.mul_sub]
  omega

omit [Fintype V] in
theorem coding [Nonempty W] (d : Finset V) (q : ℕ)
    (hq : 2^d.card-1 ≤ (2^Fintype.card W-1)*q) : ∃ c : Code V W, Good c d q := by
  induction d using strongInductionOn generalizing q with
  | _ d ih =>
    by_cases hd : d = ∅
    · subst d
      refine ⟨⟨fun _ _ => Classical.arbitrary W,fun _ => 0⟩,?_,?_⟩
      · intro a ha hn
        exact (hn.ne_empty (subset_empty.mp ha)).elim
      intro a b z ha hb hn
      exact (hn.ne_empty (subset_empty.mp ha)).elim
    have hd' := card_pos.mpr (nonempty_iff_ne_empty.mpr hd)
    have hw := Fintype.card_pos (α := W)
    obtain ⟨H,hs,hc⟩ := exists_subset_card_eq
      (min_le_left d.card (Fintype.card W))
    obtain ⟨j,hj⟩ := label_block (W := W) H (by omega)
    have hk : (d \ H).card = d.card - min d.card (Fintype.card W) := by
      rw [card_sdiff_of_subset hs,hc]
    obtain ⟨r,hr,hf⟩ := split_capacity hd' hw hk hq
    have hlt : d \ H ⊂ d := Finset.ssubset_iff_subset_ne.mpr
      ⟨sdiff_subset,fun he => by have := congrArg card he; omega⟩
    obtain ⟨c,hc'⟩ := ih _ hlt r hf
    exact combine j hj hc' hr

end

end Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueries
