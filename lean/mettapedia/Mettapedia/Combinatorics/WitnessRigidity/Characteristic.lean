import Mettapedia.Combinatorics.WitnessRigidity.AffineLift

/-!
# When can a Boolean indicator lie between the minimum and three halves?

An indicator twisted by parity takes only the nonzero values ±1 on
its support. In the strict interval both singleton and double cells
occur. Their totals agree up to sign, forcing three to vanish in the
field.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}
variable {m d : ℕ}

theorem Vanishes.small_pivot (h : Vanishes f m) (lo : 0 < weight f)
    (hi : 2*weight f < 3*2^m) : ∃ Y, SmallPivot f Y ∧ Y.card = m := by
  obtain ⟨Y,p⟩ := exists_pivot (weight_pos.mp lo)
  have hy : Y.card = m := by
    have := p.le h
    by_contra hn
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+1 ≤ Y.card by omega)
    rw [pow_succ] at he
    have := p.minimum
    omega
  exact ⟨Y,⟨p,by rwa [hy]⟩,hy⟩

theorem SmallPivot.singleton (p : SmallPivot f Y) : ∃ y ⊆ Y, (cell f Y y).card = 1 := by
  by_contra! h
  have he (y) (hy : y ∈ Y.powerset) : 2 ≤ (cell f Y y).card := by
    have := card_pos.mpr (p.nonempty (mem_powerset.mp hy))
    have := h y (mem_powerset.mp hy)
    omega
  have hs := sum_le_sum he
  rw [sum_const_nat (m := 2) (fun _ _ => rfl),card_powerset,sum_cell_card] at hs
  have := p.small
  omega

theorem SmallPivot.double (p : SmallPivot f Y) (lo : 2^Y.card < weight f) :
    ∃ y ⊆ Y, (cell f Y y).card = 2 := by
  obtain ⟨i,hi⟩ := exists_residual lo
  obtain ⟨y,hy⟩ := weight_pos.mp (p.variance_pos hi)
  have hs : y ⊆ Y := by
    by_contra hn
    exact hy ((p.cov_test i i).outside y hn)
  exact ⟨y,hs,by rw [p.cell_size hi hs,ite_eq_left hy]⟩

/-- A ternary characteristic obstruction independent of the ambient
field's cardinality. -/
theorem SmallPivot.signs (p : SmallPivot f Y) (lo : 2^Y.card < weight f)
    (hs : ∀ x, f x ≠ 0 → f x = 1 ∨ f x = -1) : (3:K) = 0 := by
  obtain ⟨u,hu,h₁⟩ := p.singleton
  obtain ⟨v,hv,h₂⟩ := p.double lo
  obtain ⟨a,ha⟩ := card_eq_one.mp h₁
  obtain ⟨b,c,hne,hb⟩ := card_eq_two.mp h₂
  have h₀ (y) (hy : y ⊆ Y) :
      (face f Y y)^2 = (face f Y ∅)^2 := by
    have he := congrArg (fun z : K => z^2) (p.lower.constant le_rfl hy)
    have sg : ((-1:K)^y.card)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul,neg_sq,one_pow,one_pow]
    simpa only [signed,mul_pow,sg,one_mul] using he
  have e := (h₀ v hv).trans (h₀ u hu).symm
  rw [face_eq_sum f Y v,face_eq_sum f Y u,hb,ha,sum_singleton,sum_pair hne] at e
  have sa := hs a (mem_cell.mp (show a ∈ cell f Y u by simp [ha])).1
  have sb := hs b (mem_cell.mp (show b ∈ cell f Y v by simp [hb])).1
  have sc := hs c (mem_cell.mp (show c ∈ cell f Y v by simp [hb])).1
  rcases sa with ha|ha <;> rcases sb with hb|hb <;> rcases sc with hc|hc <;>
    rw [ha,hb,hc] at e <;> first | linear_combination e | norm_num at e

theorem Vanishes.signs_gap (h : Vanishes f m)
    (hs : ∀ x, f x ≠ 0 → f x = 1 ∨ f x = -1) (hc : (3:K) ≠ 0) :
    weight f = 0 ∨ weight f = 2^m ∨ 3*2^m ≤ 2*weight f := by
  rcases Nat.eq_zero_or_pos (weight f) with e|lo
  · exact Or.inl e
  rcases le_or_gt (3*2^m) (2*weight f) with hi|hi
  · exact .inr (.inr hi)
  obtain ⟨Y,p,hy⟩ := h.small_pivot lo hi
  rcases p.minimum.eq_or_lt with he|hl
  · exact .inr (.inl (by rw [← hy,he]))
  · exact (hc (p.signs hl hs)).elim

theorem DegreeLE.indicator_gap (h : DegreeLE f d)
    (hf : ∀ x, f x = 0 ∨ f x = 1) (hc : (3:K) ≠ 0) :
    weight f = 0 ∨ weight f = 2^(Fintype.card ι - d) ∨
      3 * 2^(Fintype.card ι - d) ≤ 2*weight f := by
  rw [← weight_twist f]
  apply (degree_iff.mp h).signs_gap _ hc
  intro x hx
  rcases hf x with h₀|h₁
  · simp [twist,h₀] at hx
  · rw [twist,h₁,mul_one]
    rcases Nat.even_or_odd x.card with he|ho
    · exact .inl he.neg_one_pow
    · exact .inr ho.neg_one_pow

end Mettapedia.Combinatorics.WitnessRigidity
