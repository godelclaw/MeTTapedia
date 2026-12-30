import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthErrors

/-!
# One fixed monotone circuit works on every promised input
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {m k w n : ℕ} {ε η x y : ℝ}

open SelectiveBank

theorem error_le (hm : 0 < m) (hk : 0 < k)
    (hy : η < 1) (hl : 2*(m:ℝ)*k*ε^w ≤ 1) (hu : 1 ≤ (m:ℝ)*(1-η)^w)
    (x : Bits I) :
    2^k * (errorSet m k w ε η x).card ≤ (1+k)*Fintype.card (Table I m k w) := by
  obtain ⟨ha,hb⟩ := counts x
  have hc : (weight x : ℝ) + misses x = Fintype.card I := by exact_mod_cast hb
  unfold errorSet
  apply (Nat.mul_le_mul_left _ (card_union_le _ _)).trans
  rw [mul_add,add_mul,one_mul]
  apply Nat.add_le_add
  · split
    · apply falseAlarm_le _ hm hk
      rw [ha]
      have h := mul_le_mul_of_nonneg_right hl (pow_nonneg
        (Nat.cast_nonneg (α := ℝ) (Fintype.card I)) w)
      rw [one_mul,mul_assoc _ (ε^w),← mul_pow] at h
      rw [mul_assoc (2:ℝ)] at h
      have hh := (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg (weight x)) ‹_› w) (by positivity)).trans h
      exact_mod_cast hh
    · simp
  split
  · apply dropOut_le _ hm
    rw [ha]
    have h := mul_le_mul_of_nonneg_right hu (pow_nonneg
      (Nat.cast_nonneg (α := ℝ) (Fintype.card I)) w)
    rw [one_mul,mul_assoc,← mul_pow] at h
    have hh := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by have := sub_pos.mpr hy; positivity)
      (by linarith : (1-η)*Fintype.card I ≤ (weight x : ℝ)) w) (by positivity))
    exact_mod_cast hh
  simp

/-- Sufficient inequalities for the three fan-ins. All gates have a
fixed nonadaptive wiring, including on inputs in the gray zone. -/
theorem exists_table (hn : 0 < n) (hm : 0 < m) (hk : 0 < k)
    (hy : η < 1) (hl : 2*(m:ℝ)*k*ε^w ≤ 1) (hu : 1 ≤ (m:ℝ)*(1-η)^w)
    (hc : 2^n * (1+k) < 2^k) :
    ∃ f : Table (Fin n) m k w, Computes (terms f) (layer m) ε η := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let S := (univ : Finset (Bits (Fin n))).biUnion (errorSet m k w ε η)
  have he := scaled_union (univ : Finset (Bits (Fin n))) (errorSet m k w ε η)
    (fun x _ => error_le hm hk hy hl hu x)
  rw [card_univ,show Fintype.card (Bits (Fin n)) = 2^n by
    simp [Bits],← mul_assoc] at he
  have hs : S.card < Fintype.card (Table (Fin n) m k w) :=
    lt_of_mul_lt_mul_left' (he.trans_lt (Nat.mul_lt_mul_of_pos_right hc Fintype.card_pos))
  have hf : ∃ f, f ∉ S := by
    by_contra! h
    exact hs.not_ge (by simpa using card_le_card (show univ ⊆ S from fun f _ => h f))
  obtain ⟨f,hf⟩ := hf
  exact ⟨f,avoids fun x hx => hf (mem_biUnion.mpr ⟨x,mem_univ _,hx⟩)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
