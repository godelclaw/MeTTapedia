import Mettapedia.QuantumTheory.YangMills.CenteredStar

/-!
# Exact stationary radii on a centered star

A nonconstant aligned configuration has either zero drift or three
tilted pairs and one negative pair. The latter is possible only at
side three. The statement concerns the eight rows before and after
division by the fourth power of the side.
-/

set_option autoImplicit false
noncomputable section

open Finset
open Mettapedia.QuantumTheory.YangMills.WilsonCenteredPaths

namespace Mettapedia.QuantumTheory.YangMills.CenteredStar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def first (i : Index) (j : Fin 4) : Index := Fin.castAdd 4 j + i

omit [InnerProductSpace ℝ E] in
private theorem sum_pairs (a : Index → E) (i : Index) :
    ∑ j, (a (first i j) + a (opp (first i j))) = ∑ u, a u := by
  have he : ∀ i j, opp (first i j) = Fin.natAdd 4 j + i := by decide
  have hh := Equiv.sum_comp (Equiv.addRight i) a
  rw [Fin.sum_univ_add (a := 4) (b := 4)] at hh
  simp_rw [he,sum_add_distrib]
  exact hh

private theorem total {p : ℕ} {l : ℤ} {k : ℕ} {t : ℝ} (hk : 1 ≤ k)
    (ht : 0 < t) (ht' : t ≤ side k)
    (hp : p ≤ 4) (hl : (p:ℤ)-4 ≤ l) (hn : l < 0 → t < 1)
    (he : (p*t + 2*k*l)*common k = k*t) :
    k = 1 ∧ p = 3 ∧ l = -1 ∧ t = 20/29 := by
  have hK : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hK0 : (0:ℝ) < k := by linarith
  have hc : (k:ℝ) < common k := by
    have hh := common_bound hk
    unfold side at hh
    nlinarith
  have h0 : 0 < common k := by linarith
  have hl' : l < 0 := by
    by_contra! h
    have hz : (0:ℝ) ≤ l := by exact_mod_cast h
    by_cases h₁ : p = 0
    · subst p
      simp only [Nat.cast_zero,zero_mul,zero_add] at he
      by_cases h₂ : l = 0
      · subst l
        simp only [Int.cast_zero,mul_zero,zero_mul] at he
        exact (ne_of_lt (by positivity : 0 < (k:ℝ)*t)) he
      have hh : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
      have hs := common_bound hk
      unfold side at hs ht'
      have hm : t < common k := by nlinarith only [hs,hK,ht',ht]
      nlinarith only [he,mul_lt_mul_of_pos_left hm (by linarith : 0 < (k:ℝ)),
        mul_le_mul_of_nonneg_right hh (show 0 ≤ (2:ℝ)*k*common k by positivity),
        mul_pos (by linarith : (0:ℝ)<k) h0]
    · have h₁' : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
      nlinarith only [he,mul_le_mul_of_nonneg_right h₁' (show 0 ≤ t*common k by positivity),
        mul_lt_mul_of_pos_right hc ht, show (0:ℝ) ≤ 2*k*l*common k by positivity]
  have hb := hn hl'
  have hl₂ : (l:ℝ) ≤ -1 := by exact_mod_cast (show l ≤ -1 by omega)
  have he₁ : 0 < (p:ℝ)*t+2*k*l :=
    pos_of_mul_pos_left (he.symm ▸ (by positivity : 0 < (k:ℝ)*t)) h0.le
  have hx : 2*k < p := by
    have : 2*(k:ℝ) < (p:ℝ) := by
      nlinarith only [he₁,mul_le_mul_of_nonneg_left hl₂ (Nat.cast_nonneg (α := ℝ) k),
        mul_le_mul_of_nonneg_left hb.le (Nat.cast_nonneg (α := ℝ) p)]
    exact_mod_cast this
  have h₁ : k = 1 := by omega
  have h₂ : p = 3 := by omega
  have h₃ : l = -1 := by omega
  refine ⟨h₁,h₂,h₃,?_⟩
  norm_num [h₁,h₂,h₃,common,side] at he
  linarith

namespace Aligned

variable {k : ℕ} {a : Index → E} {r : Index → ℝ} (h : Aligned k a r)
include h

private theorem pieces (hk : 1 ≤ k) (i : Index) :
    ∃ (p : ℕ) (l : ℤ), p ≤ 1 ∧ (p:ℤ)-1 ≤ l ∧
      (l < 0 → ‖drift k a‖ < 1) ∧
      ((k:ℝ)*‖drift k a‖) • (a i + a (opp i)) =
        (p*‖drift k a‖ + 2*k*l) • drift k a ∧
      (p = 1 → r i = side k) ∧ (l = -1 → r i = 1 - ‖drift k a‖) := by
  rcases h.pair i with ⟨hr,he⟩|⟨hi,he⟩|⟨hi,_⟩
  · refine ⟨1,0,by decide,by decide,by simp,?_,fun _ => hr,by simp⟩
    simp only [Int.cast_zero,mul_zero,Nat.cast_one,one_mul,add_zero]
    conv_rhs => rhs; rw [he]
    module
  · have hh : ‖drift k a‖ = |r i-1| := by
      rw [he,norm_smul,h.unit,mul_one,Real.norm_eq_abs]
    rcases le_total 1 (r i) with ht|ht
    · rw [abs_of_nonneg (sub_nonneg.mpr ht)] at hh
      refine ⟨0,1,by decide,by decide,by simp,?_,by simp,by simp⟩
      rw [hh,he,hi]
      push_cast
      module
    · rw [abs_of_nonpos (sub_nonpos.mpr ht)] at hh
      refine ⟨0,-1,by decide,by decide,fun _ => by linarith [h.positive hk i],
        ?_,by simp,fun _ => by linarith⟩
      rw [hh,he,hi]
      push_cast
      module
  · exact ⟨0,0,by decide,by decide,by simp,by simp [hi],by simp,by simp⟩

private theorem row_value (hk : 1 ≤ k) (ha : ∃ i j, a i ≠ a j) (i : Index) :
    (‖drift k a‖ = 0 ∧ (r i = 1 ∨ r i = side k)) ∨
    (k = 1 ∧ ‖drift k a‖ = 20/29 ∧ (r i = 9/29 ∨ r i = side k)) := by
  rcases (norm_nonneg (drift k a)).eq_or_lt with hz | ht
  · refine .inl ⟨hz.symm,?_⟩
    rcases h.pair i with ⟨he,_⟩|⟨_,he⟩|⟨_,he⟩
    · exact .inr he
    · rw [he,norm_smul,h.unit,mul_one,Real.norm_eq_abs,eq_comm,abs_eq_zero] at hz
      exact .inl (sub_eq_zero.mp hz)
    · rw [he,norm_smul,h.unit,mul_one,Real.norm_eq_abs,eq_comm,abs_eq_zero] at hz
      exact .inr (sub_eq_zero.mp hz)
  right
  choose p l hp hl hn he hv hw using fun j => h.pieces hk (first i j)
  let P := ∑ j, p j
  let L := ∑ j, l j
  have hm := sum_congr (s₁ := univ) (s₂ := univ) rfl fun j _ => he j
  rw [← smul_sum,sum_pairs,← sum_smul,sum_add_distrib,← sum_mul,← mul_sum,
    ← Nat.cast_sum,← Int.cast_sum] at hm
  have hnz : (∑ j, a j) ≠ 0 := by
    intro hz
    rw [drift,hz,smul_zero,norm_zero] at ht
    exact lt_irrefl _ ht
  have he' : ((P:ℝ)*‖drift k a‖+2*k*L)*common k = k*‖drift k a‖ := by
    conv_rhs at hm => rhs; rw [drift]
    rw [smul_smul] at hm
    exact smul_left_injective ℝ hnz hm.symm
  have hP : P ≤ 4 := (sum_le_sum fun j _ => hp j).trans (by simp)
  have hL : (P:ℤ)-4 ≤ L := by
    have hh := sum_le_sum (s := univ) fun j _ => hl j
    simpa [sum_sub_distrib,P,L] using hh
  have hneg : L < 0 → ‖drift k a‖ < 1 := by
    intro hh
    by_contra! hle
    exact hh.not_ge (sum_nonneg fun j _ => le_of_not_gt fun h' => (hn j h').not_ge hle)
  obtain ⟨hk',hp',hl',ht'⟩ := total hk ht (h.drift_le ha) hP hL hneg he'
  have heq : ∀ j, (p j : ℤ)-1 = l j := by
    have hh : ∑ j, (l j - ((p j:ℤ) - 1)) = 0 := by
      rw [sum_sub_distrib,sum_sub_distrib,← Nat.cast_sum]
      change L - ((P:ℤ) - _) = 0
      simp [hp',hl']
    intro j
    have h₁ := single_le_sum (f := fun u => l u - ((p u:ℤ)-1))
      (fun u _ => sub_nonneg.mpr (hl u)) (mem_univ j)
    rw [hh] at h₁
    exact (hl j).antisymm (sub_nonpos.mp h₁)
  refine ⟨hk',ht',?_⟩
  rcases (hp 0).eq_or_lt with hu|hu
  · exact .inr (by simpa [first] using hv 0 hu)
  · have hh := hw 0 (by have := heq 0; omega)
    rw [ht'] at hh
    have hx : first i 0 = i := by simp [first]
    rw [hx] at hh
    exact .inl (by linarith)

/-- Joint classification. Nonzero drift occurs only at side three. -/
theorem classify (hk : 1 ≤ k) (ha : ∃ i j, a i ≠ a j) :
    (‖drift k a‖ = 0 ∧ ∀ i, r i = 1 ∨ r i = side k) ∨
    (k = 1 ∧ ‖drift k a‖ = 20/29 ∧ ∀ i, r i = 9/29 ∨ r i = side k) := by
  by_cases hz : ‖drift k a‖ = 0
  · left
    refine ⟨hz,fun i => ?_⟩
    rcases h.row_value hk ha i with hh | hh
    · exact hh.2
    · linarith [hh.2.1]
  · have hh (i : Index) := (h.row_value hk ha i).resolve_left (fun ht => hz ht.1)
    exact .inr ⟨(hh 0).1,(hh 0).2.1,fun i => (hh i).2.2⟩

/-- Only the ternary block has the third possible nonconstant radius. -/
theorem radii (hk : 1 ≤ k) (ha : ∃ i j, a i ≠ a j) (i : Index) :
    ‖centralMean k a i (opp i)‖ = 1 / side k ^ 3 ∨
    ‖centralMean k a i (opp i)‖ = 1 / side k ^ 4 ∨
    (k = 1 ∧ ‖centralMean k a i (opp i)‖ = 1/261) := by
  have he := congrArg norm (scaled k a i)
  rw [h.eq,norm_smul,norm_smul,Real.norm_eq_abs, Real.norm_eq_abs, h.unit,
    mul_one,abs_of_pos (pow_pos (side_pos k) 4),abs_of_nonneg (h.nonneg i)] at he
  have hp := side_pos k
  have hf (hi : r i = side k) : ‖centralMean k a i (opp i)‖ = 1 / side k ^ 3 := by
    rw [hi,pow_succ _ 3,mul_right_comm] at he
    rw [eq_div_iff (by positivity)]
    exact mul_right_cancel₀ hp.ne' (by linarith only [he])
  rcases h.classify hk ha with ⟨_,hh⟩|⟨h₁,_,hh⟩
  · rcases hh i with hi|hi
    · exact .inr (.inl ((eq_div_iff (by positivity)).mpr (by linarith only [he,hi])))
    · exact .inl (hf hi)
  · rcases hh i with hi|hi
    · refine .inr (.inr ⟨h₁,?_⟩)
      rw [hi] at he
      simp only [side,h₁,Nat.cast_one] at he ⊢
      linarith
    · exact .inl (hf hi)

/-- A single lower bound for use in stability under small perturbations. -/
theorem radius_lower (hk : 1 ≤ k) (ha : ∃ i j, a i ≠ a j) (i : Index) :
    (1:ℝ)/(4*side k ^ 4) < ‖centralMean k a i (opp i)‖ := by
  have hs : (1:ℝ) ≤ side k := le_add_of_nonneg_left (by positivity)
  have hp := side_pos k
  rcases h.radii hk ha i with hh | hh | ⟨rfl,hh⟩
  · rw [hh]
    have hl := pow_le_pow_right₀ hs (show 3 ≤ 4 by decide)
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith [pow_pos hp 4])
  · rw [hh]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith [pow_pos hp 4])
  · rw [hh]
    norm_num [side]

end Aligned

end Mettapedia.QuantumTheory.YangMills.CenteredStar
