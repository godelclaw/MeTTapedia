import Mettapedia.QuantumTheory.YangMills.WilsonCenteredPaths

/-!
# Stationary stars of a centered Wilson block

Scale the central rows by the fourth power of the side. Aligned
stationary configurations are allowed a priori to have zero rows.
A singular row would quantize all four opposite pair sums in the
common direction. Summing these integer relations rules it out.
-/

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace
open Finset

namespace Mettapedia.QuantumTheory.YangMills.CenteredStar

open CenteredConnectors WilsonCenteredPaths

abbrev Index := Fin 8

def opp : Equiv.Perm Index := Equiv.addRight 4

@[simp] theorem opp_opp : ∀ i, opp (opp i) = i := by decide

theorem direction_opp (i : Index) : direction (opp i) = -direction i := by
  fin_cases i <;> decide

def side (k : ℕ) : ℝ := 2*(k:ℝ)+1

def common (k : ℕ) : ℝ := ((side k)^4-1)/8

theorem side_pos (k : ℕ) : 0 < side k := by unfold side; positivity

theorem common_bound {k : ℕ} (hk : 1 ≤ k) : 2*(k:ℝ)*side k < common k := by
  let t := (k:ℝ)
  have ht : 1 ≤ t := by unfold t; exact_mod_cast hk
  unfold common side
  change 2*t*(2*t+1) < ((2*t+1)^4-1)/8
  have hh : 1 < 2*t^2+4*t-1 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_left hh (show 0 < t^2 by positivity)]

theorem common_large {k : ℕ} (hk : 1 ≤ k) : 10*side k ≤ 3*common k := by
  have ht : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hi := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) (by unfold side; linarith : 3 ≤ side k) 3
  have hp := mul_le_mul_of_nonneg_right hi (side_pos k).le
  unfold common
  linarith [show 3 ≤ side k by unfold side; linarith]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def drift (k : ℕ) (a : Index → E) := common k • (∑ i, a i)

def row (k : ℕ) (a : Index → E) (i : Index) :=
  drift k a + ((k:ℝ)+1) • a i - (k:ℝ) • a (opp i)

theorem scaled (k : ℕ) (a : Index → E) (i : Index) :
    (side k)^4 • centralMean k a i (opp i) = row k a i := by
  have hn := ne_of_gt (pow_pos (side_pos k) 4)
  change side k ^ 4 • (((side k ^ 4-1)/(8*side k ^ 4)) • (∑ j, a j) +
    ((((k:ℝ)+1)/side k ^ 4) • a i - ((k:ℝ)/side k ^ 4) • a (opp i))) = _
  rw [← add_sub_assoc,smul_sub,smul_add,smul_smul,smul_smul,smul_smul, mul_div_cancel₀ _ hn, mul_div_cancel₀ _ hn]
  rw [show side k ^ 4 * ((side k ^ 4-1)/(8*side k ^ 4)) = common k by
    unfold common; field_simp [(side_pos k).ne']]
  rfl

structure Aligned (k : ℕ) (a : Index → E) (r : Index → ℝ) : Prop where
  unit : ∀ i, ‖a i‖ = 1
  nonneg : ∀ i, 0 ≤ r i
  eq : ∀ i, row k a i = r i • a i

namespace Aligned

variable {k : ℕ} {a : Index → E} {r : Index → ℝ} (h : Aligned k a r)

include h

theorem pair_diff (i : Index) :
    (r i-side k) • a i = (r (opp i)-side k) • a (opp i) := by
  have hi := h.eq i
  have hj := h.eq (opp i)
  rw [row,opp_opp] at hj
  rw [row] at hi
  rw [sub_smul,sub_smul,← hi,← hj,side]
  module

theorem pair_eq (i : Index) :
    drift k a = (r i-side k) • a i + (k:ℝ) • (a i + a (opp i)) := by
  rw [sub_smul, ← h.eq,row,side]
  module

theorem pair (i : Index) :
    (r i = side k ∧ drift k a = (k:ℝ) • (a i + a (opp i))) ∨
    (a (opp i) = a i ∧ drift k a = (r i-1) • a i) ∨
    (a (opp i) = -a i ∧ drift k a = (r i-side k) • a i) := by
  have hd := h.pair_diff i
  have he := h.pair_eq i
  by_cases hh : r i = side k
  · left
    exact ⟨hh,by simpa [hh] using he⟩
  have hm := congrArg norm hd
  simp only [norm_smul,h.unit,mul_one,Real.norm_eq_abs] at hm
  rcases abs_eq_abs.mp hm with hm|hm
  · have hj : a (opp i) = a i := by
      rw [← hm] at hd
      exact (smul_right_injective E (sub_ne_zero.mpr hh) hd).symm
    rw [hj,side] at he
    exact .inr (.inl ⟨hj, he.trans (by module)⟩)
  · have hj : a (opp i) = -a i := by
      rw [show r (opp i)-side k = -(r i-side k) by linarith,neg_smul] at hd
      apply smul_right_injective E (sub_ne_zero.mpr hh)
      dsimp only
      rw [smul_neg,hd,neg_neg]
    exact .inr (.inr ⟨hj,by simpa [hj] using he⟩)

private theorem pair_integer {m : ℕ} (hm : ‖drift k a‖ = m) (i : Index) :
    ∃ n : ℤ, ((k:ℝ)*m) • (a i + a (opp i)) = (n:ℝ) • drift k a := by
  rcases h.pair i with ⟨_,he⟩|⟨hi,he⟩|⟨hi,_⟩
  · exact ⟨m,by rw [he]; push_cast; module⟩
  · rw [he,norm_smul,h.unit,mul_one,Real.norm_eq_abs] at hm
    rw [hi,he]
    rcases (abs_cases (r i-1)) with hh|hh
    · refine ⟨2*(k:ℤ),?_⟩
      push_cast
      rw [show (m:ℝ) = r i-1 by linarith [hh.2,hh.1]]
      module
    · refine ⟨-(2*(k:ℤ)),?_⟩
      push_cast
      rw [show (m:ℝ) = -(r i-1) by linarith [hh.2,hh.1]]
      module
  · exact ⟨0,by simp [hi]⟩

/-- An integral drift length in this interval is impossible. -/
theorem drift_not_integer (hk : 1 ≤ k) (m : ℕ) (hm : 0 < m)
    (hu : (m:ℝ) ≤ side k) : ‖drift k a‖ ≠ m := by
  intro he
  choose n hn using h.pair_integer he
  have hh := Finset.sum_congr (s₁ := univ) (s₂ := univ) rfl (fun i _ => hn i)
  rw [← smul_sum,sum_add_distrib, Equiv.sum_comp opp a,← sum_smul,← two_smul ℝ] at hh
  let z := ∑ i, n i
  have hz : (z:ℝ) = ∑ i, (n i:ℝ) := by simp [z]
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have ht : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hc := (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*(k:ℝ))).trans_lt
    (common_bound hk)
  have hp : 0 < common k := lt_trans (by positivity) hc
  have hnz : (∑ i, a i) ≠ 0 := by
    intro h₀
    rw [drift,h₀,smul_zero,norm_zero] at he
    exact hm'.ne he
  rw [← hz,drift,smul_smul,smul_smul] at hh
  have hf := smul_left_injective ℝ hnz hh
  have hz' : (0:ℝ) < z := pos_of_mul_pos_left (hf ▸ (by positivity :
    (0:ℝ) < k * (m:ℝ) * 2)) hp.le
  have hz'' : (1:ℝ) ≤ z := by
    have h₀ : (0:ℤ) < z := by exact_mod_cast hz'
    exact_mod_cast (show 1 ≤ z by omega)
  linarith only [hc,hf,mul_le_mul_of_nonneg_right hz'' hp.le]

theorem positive (hk : 1 ≤ k) (i : Index) : 0 < r i := by
  refine lt_of_le_of_ne (h.nonneg i) ?_
  intro hz
  rcases h.pair i with ⟨he,_⟩|⟨_,he⟩|⟨_,he⟩
  · linarith [side_pos k]
  · have hn := h.drift_not_integer hk 1 (by decide)
      (by unfold side; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
    apply hn
    simp [he,← hz,h.unit]
  · have hn := h.drift_not_integer hk (2*k+1) (by omega)
      (by unfold side; push_cast; exact le_rfl)
    apply hn
    rw [he,← hz,norm_smul,h.unit,mul_one,Real.norm_eq_abs,zero_sub,abs_neg,
      abs_of_pos (side_pos _)]
    simp [side]

private theorem large_drift (hb : side k < ‖drift k a‖) (i : Index) :
    drift k a = ‖drift k a‖ • a i := by
  have he {t : ℝ} (ht : t ≤ side k) (hm : drift k a = (r i-t) • a i) :
      drift k a = ‖drift k a‖ • a i := by
    have hi : ‖drift k a‖ = |r i - t| := by
      rw [hm,norm_smul,h.unit,mul_one,Real.norm_eq_abs]
    have hn : 0 ≤ r i - t := by
      by_contra! hne
      rw [abs_of_neg hne] at hi
      linarith [h.nonneg i]
    rw [hi,abs_of_nonneg hn]
    exact hm
  rcases h.pair i with ⟨_,hm⟩|⟨_,hm⟩|⟨_,hm⟩
  · rw [hm,norm_smul,Real.norm_eq_abs,Nat.abs_cast] at hb
    have hh := norm_add_le (a i) (a (opp i))
    rw [h.unit,h.unit] at hh
    unfold side at hb
    linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) k)]
  · exact he (by unfold side; linarith [Nat.cast_nonneg (α := ℝ) k]) hm
  · exact he le_rfl hm

theorem drift_le (ha : ∃ i j, a i ≠ a j) : ‖drift k a‖ ≤ side k := by
  by_contra! hb
  obtain ⟨i,j,hi⟩ := ha
  have hp := lt_trans (side_pos k) hb
  exact hi (smul_right_injective E hp.ne' ((h.large_drift hb i).symm.trans (h.large_drift hb j)))

theorem upper (ha : ∃ i j, a i ≠ a j) (i : Index) : r i ≤ 2*side k := by
  have ht := norm_sub_le (drift k a + ((k:ℝ)+1) • a i) ((k:ℝ) • a (opp i))
  have hi := ht.trans (add_le_add_left (norm_add_le (drift k a) (((k:ℝ)+1) • a i)) _)
  change ‖row k a i‖ ≤ _ at hi
  rw [h.eq,norm_smul,norm_smul,norm_smul,h.unit,h.unit,Real.norm_eq_abs,abs_of_nonneg
    (h.nonneg _),Real.norm_eq_abs,abs_of_pos (by positivity),Real.norm_eq_abs,Nat.abs_cast] at hi
  have hh := h.drift_le ha
  unfold side at *
  linarith

end Aligned
end Mettapedia.QuantumTheory.YangMills.CenteredStar
