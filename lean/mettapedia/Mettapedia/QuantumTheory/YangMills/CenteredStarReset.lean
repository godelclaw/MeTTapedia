import Mettapedia.QuantumTheory.YangMills.CenteredStarBalance
import Mathlib.Analysis.Quaternion

/-!
# Comparing a disturbed central draw with a constant list

The sum of all row lengths dominates the length of their sum. Keeping
that term together with the common part of the terminal pairing gives
a gain when the terminal sum is sufficiently large. The comparison
uses one left quaternion rotation for the whole observation.
-/

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace
open Finset

namespace Mettapedia.QuantumTheory.YangMills.CenteredStar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Balance

variable {k : ℕ} {a : E} {x y z : Index → E} {s t : ℝ}

theorem row_sum (k : ℕ) (x : Index → E) :
    ∑ i, row k x i = side k ^ 4 • (∑ i, x i) := by
  simp only [row,drift,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,
    Index,Fintype.card_fin,←smul_sum,Equiv.sum_comp opp x,common]
  module

theorem form_upper (hk : 1 ≤ k) (hx : ∀ i, ‖x i‖ = 1) (hy : ∀ i, ‖y i‖ = 1) :
    form k y x ≤ side k ^ 4 * (‖∑ i, x i‖ * ‖∑ i, y i‖ / 8 + 8/27) := by
  have hc : 0 ≤ common k := by linarith [common_large hk,side_pos k]
  have hs : 3 ≤ side k := by
    have hh : (1:ℝ) ≤ k := by exact_mod_cast hk
    unfold side
    linarith
  have hu : 27 * side k ≤ side k ^ 4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hs 3
    linarith only [mul_le_mul_of_nonneg_right hh (side_pos k).le]
  have h1 : ∑ i, ⟪y i,x i⟫ ≤ 8 := by
    apply (sum_le_sum (s := univ) (fun i _ => real_inner_le_norm (y i) (x i))).trans
    simp [Index,hx,hy]
  have h2 : -(8:ℝ) ≤ ∑ i, ⟪y i,x (opp i)⟫ := by
    have hn (i : Index) : -(1:ℝ) ≤ ⟪y i,x (opp i)⟫ := by
      simpa only [hx,hy,mul_one] using (abs_le.mp (abs_real_inner_le_norm (y i) (x (opp i)))).1
    simpa [Index] using sum_le_sum (s := univ) (fun i _ => hn i)
  have he := mul_le_mul_of_nonneg_left (real_inner_le_norm (∑ i, y i) (∑ i, x i)) hc
  rw [form_eq]
  have hf : common k * ⟪∑ i, y i,∑ i, x i⟫ ≤ side k ^ 4 * (‖∑ i, x i‖ * ‖∑ i, y i‖ / 8) := by
    apply he.trans
    unfold common
    linarith only [mul_nonneg (norm_nonneg (∑ i, y i)) (norm_nonneg (∑ i, x i))]
  have hh : side k = 2*(k:ℝ)+1 := rfl
  linarith only [hh,hu,hf,mul_le_mul_of_nonneg_left h1 (show 0 ≤ (k:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) k)]

theorem bill_lower (hk : 1 ≤ k) (hx : ∀ i, ‖x i‖ = 1) (hy : ∀ i, ‖y i‖ = 1) :
    side k ^ 4 * (‖∑ i, x i‖ - ‖∑ i, x i‖ * ‖∑ i, y i‖ / 8 - 8/27) ≤ bill k x y := by
  have hl := norm_sum_le univ (row k x)
  rw [row_sum,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos (side_pos k) 4)] at hl
  have hp := form_upper hk hx hy
  rw [bill,sum_sub_distrib]
  unfold form at hp
  linarith only [hl,hp]

theorem bill_nonneg (k : ℕ) (x : Index → E) (hy : ∀ i, ‖y i‖ = 1) :
    0 ≤ bill k x y := by
  refine sum_nonneg fun l _ => sub_nonneg.mpr ((real_inner_le_norm ..).trans ?_)
  rw [hy,one_mul]

theorem action_lower (hk : 1 ≤ k) (ha : ‖a‖ = 1)
    (hx : ∀ i, ‖x i‖ = 1) (hy : ∀ i, ‖y i‖ = 1) (ht : 0 ≤ t) (hst : t ≤ s) :
    (s-t)*(8-‖∑ i, x i‖) + t*(8-8/27-‖∑ i, x i‖*‖∑ i, y i‖/8) ≤
      action k s t (fun _ => a) x y := by
  have hn := pow_pos (side_pos k) 4
  have hb := mul_le_mul_of_nonneg_left (bill_lower hk hx hy) (div_nonneg ht hn.le)
  rw [← mul_assoc,div_mul_cancel₀ _ hn.ne'] at hb
  have he := real_inner_le_norm a (∑ i, x i)
  rw [ha,one_mul] at he
  simp only [action,ha,sum_sub_distrib,← inner_sum,sum_const,card_univ,Index,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [hb,mul_le_mul_of_nonneg_left he (ht.trans hst)]

theorem row_constant (k : ℕ) (a : E) (i : Index) :
    row k (fun _ => a) i = side k ^ 4 • a := by
  simp only [row,drift,sum_const,card_univ,Index,Fintype.card_fin,common]
  module

theorem action_constant (k : ℕ) (s t : ℝ) (ha : ‖a‖ = 1) (z : Index → E) :
    action k s t (fun _ => a) (fun _ => a) z = t * (8 - ⟪∑ i, z i,a⟫) := by
  have hn := pow_pos (side_pos k) 4
  simp only [action,ha,real_inner_self_eq_norm_sq,one_pow,sub_self,sum_const_zero,mul_zero,
    zero_add,bill,row_constant,norm_smul,Real.norm_eq_abs,abs_of_pos hn,mul_one,
    real_inner_smul_right,sum_sub_distrib,←mul_sum,←sum_inner,sum_const,card_univ,Index,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  field_simp [(side_pos k).ne']

open scoped Quaternion

theorem aim {a : ℍ} (ha : ‖a‖ = 1) (y : Index → ℍ) :
    ∃ r : ℍ, ‖r‖ = 1 ∧ ⟪∑ i, r*y i,a⟫ = ‖∑ i, y i‖ := by
  let z := ∑ i, y i
  by_cases hn : z = 0
  · exact ⟨1,norm_one,by simp [show ∑ i, y i = 0 from hn]⟩
  have hw : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  refine ⟨‖z‖ • (a * z⁻¹),?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),norm_mul,
      norm_inv,ha,one_mul,mul_inv_cancel₀ hw]
  rw [← Finset.mul_sum]
  change ⟪(‖z‖ • (a * z⁻¹))*z,a⟫ = ‖z‖
  rw [smul_mul_assoc,inv_mul_cancel_right₀ hn,real_inner_smul_left,
    real_inner_self_eq_norm_sq,ha,one_pow,mul_one]

theorem reset {a : ℍ} {x y : Index → ℍ}
    (hk : 1 ≤ k) (ha : ‖a‖ = 1) (hx : ∀ i, ‖x i‖ = 1) (hy : ∀ i, ‖y i‖ = 1)
    (hu : ‖∑ i, x i‖ ≤ 6) (hl : 2 ≤ ‖∑ i, y i‖)
    (ht : 0 ≤ t) (hst : t ≤ s) :
    ∃ r : ℍ, ‖r‖ = 1 ∧
      action k s t (fun _ => a) (fun _ => a) (fun i => r*y i) + s/5 ≤
        action k s t (fun _ => a) x y := by
  obtain ⟨r,hr,he⟩ := aim ha y
  refine ⟨r,hr,?_⟩
  rw [action_constant k s t ha,he]
  refine le_trans ?_ (action_lower hk ha hx hy ht hst)
  have he' := mul_le_mul_of_nonneg_right hu (norm_nonneg (∑ i, y i))
  linarith only [mul_le_mul_of_nonneg_left he' ht,mul_le_mul_of_nonneg_left hl ht,
    mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hst),ht,hst]

theorem row_radius (hk : 1 ≤ k) (hx : ∀ i, x i = a ∨ x i = -a)
    {r : ℝ} (hr : 2 ≤ r) (hs : ∑ i, x i = r • a) (l : Index) :
    ∃ b : ℝ, 17/81 ≤ b ∧ (side k ^ 4)⁻¹ • row k x l = b • a := by
  have ht : 3 ≤ side k := by
    have hh : (1:ℝ) ≤ k := by exact_mod_cast hk
    unfold side
    linarith
  have hu : 27 * side k ≤ side k ^ 4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) ht 3
    linarith only [mul_le_mul_of_nonneg_right hh (side_pos k).le]
  have hc : 0 ≤ common k := by linarith [common_large hk,side_pos k]
  have hh : (17/81) * side k ^ 4 ≤ common k * r - side k := by
    have hp := mul_le_mul_of_nonneg_left hr hc
    unfold common at hp ⊢
    linarith only [hp,hu,ht]
  have hp : ∃ q : ℝ, -side k ≤ q ∧
      ((k:ℝ)+1) • x l - (k:ℝ) • x (opp l) = q • a := by
    rcases hx l with e|e <;> rcases hx (opp l) with f|f
    · exact ⟨1,by linarith,by rw [e,f]; module⟩
    · exact ⟨side k,by linarith,by rw [e,f,side]; module⟩
    · exact ⟨-side k,le_rfl,by rw [e,f,side]; module⟩
    · exact ⟨-1,by linarith,by rw [e,f]; module⟩
  obtain ⟨q,hq,eq⟩ := hp
  refine ⟨(side k ^ 4)⁻¹ * (common k * r + q),?_,?_⟩
  · rw [mul_comm,←div_eq_mul_inv]
    exact (le_div_iff₀ (pow_pos (side_pos k) 4)).mpr (by linarith)
  rw [row,drift,add_sub_assoc,eq,hs,smul_smul,←add_smul,smul_smul]

variable {u : ℝ}

def three (k : ℕ) (s t u : ℝ) (a : E) (x y z : Index → E) :=
  action k s t (fun _ => a) x y + (u/side k^4) * bill k y z

theorem three_eq (k : ℕ) (s t u : ℝ) (a : E) (x y z : Index → E) :
    three k s t u a x y z =
      s * (∑ i, (‖a‖ - ⟪a,x i⟫)) +
        action k t u (fun i => (side k ^ 4)⁻¹ • row k x i) y z := by
  have hn := inv_pos.mpr (pow_pos (side_pos k) 4)
  simp only [three,action,bill,norm_smul,Real.norm_eq_abs,abs_of_pos hn,
    real_inner_smul_left,←mul_sub,←mul_sum,div_eq_mul_inv,
    real_inner_comm (y _) (row k x _)]
  ring

theorem three_constant (k : ℕ) (s t u : ℝ) (ha : ‖a‖ = 1) (z : Index → E) :
    three k s t u a (fun _ => a) (fun _ => a) z = u*(8-⟪∑ i, z i,a⟫) := by
  rw [three_eq]
  simp only [row_constant,inv_smul_smul₀ (pow_pos (side_pos k) 4).ne',ha,
    real_inner_self_eq_norm_sq,one_pow,sub_self,sum_const_zero,mul_zero,zero_add]
  exact action_constant k t u ha z

theorem mean_reset {a : ℍ} {x y z : Index → ℍ}
    (hk : 1 ≤ k) (ha : ‖a‖ = 1) (hx : ∀ i, ‖x i‖ = 1)
    (hy : ∀ i, ‖y i‖ = 1) (hy' : ∑ i, y i = 0)
    (hz : ∀ i, ‖z i‖ = 1) (hl : 8*0.04 ≤ ‖∑ i, z i‖)
    (hu : 0 ≤ u) (htu : u ≤ t) (hst : t ≤ s) :
    ∃ r : ℍ, ‖r‖ = 1 ∧ three k s t u a (fun _ => a) (fun _ => a)
        (fun i => r*z i) + t/50 ≤ three k s t u a x y z := by
  have hn : ‖∑ i, x i‖ ≤ 8 :=
    (norm_sum_le _ _).trans (by simp [hx,Index])
  have he := action_lower hk ha hx hy (hu.trans htu) hst
  rw [hy',norm_zero,mul_zero,zero_div,sub_zero] at he
  obtain ⟨r,hr,h⟩ := aim ha z
  refine ⟨r,hr,?_⟩
  rw [three_constant k s t u ha,h,three]
  have hp := mul_nonneg (div_nonneg hu (pow_pos (side_pos k) 4).le) (bill_nonneg k y hz)
  linarith only [hp,he,hu,htu,mul_le_mul_of_nonneg_left hl hu,
    mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hn)]

/-- Once a balanced sign list has been reached from a positive
majority, either replace both lists by constants or improve on two
arrows of the balanced list. The third list is completely arbitrary. -/
theorem balanced_reset {a : ℍ} {x y z : Index → ℍ}
    (b : OrthonormalBasis (Fin 4) ℝ ℍ) (hk : 1 ≤ k) (ha : ‖a‖ = 1)
    (hx : ∀ i, x i = a ∨ x i = -a)
    {r : ℝ} (hr : 2 ≤ r) (hs : ∑ i, x i = r • a)
    (hy : ∀ i, y i = a ∨ y i = -a) (hy' : ∑ i, y i = 0)
    (hz : ∀ i, ‖z i‖ = 1) (hu : 0 ≤ u) (htu : u ≤ t) (hst : t ≤ s) :
    (∃ g : ℍ, ‖g‖ = 1 ∧ three k s t u a (fun _ => a) (fun _ => a)
        (fun i => g*z i) + t/50 ≤ three k s t u a x y z) ∨
    (∃ (i j : Index) (v : Index → ℍ), i ≠ j ∧ opp i ≠ j ∧
      (∀ l, ‖v l‖ = 1) ∧ (∀ l, 1/2 ≤ ‖row k v l‖) ∧
      (∀ l, l ≠ i → l ≠ j → v l = y l) ∧
      three k s t u a x v z + t/(320*side k^4) ≤ three k s t u a x y z) := by
  rcases le_total (8*0.04) ‖∑ i, z i‖ with hl|hl
  · have ex : ∀ i, ‖x i‖ = 1 := fun i => by rcases hx i with e|e <;> simp [e,ha]
    have ey : ∀ i, ‖y i‖ = 1 := fun i => by rcases hy i with e|e <;> simp [e,ha]
    exact .inl (mean_reset hk ha ex ey hy' hz hl hu htu hst)
  obtain ⟨i,j,v,hij,ho,hv,hv',hv'',h⟩ :=
    balanced_change b hk ha hy' hy hz hl (fun l _ => row_radius hk hx hr hs l) hu htu
  refine .inr ⟨i,j,v,hij,ho,hv,hv',hv'',?_⟩
  rw [three_eq,three_eq,add_assoc]
  exact add_le_add_right h _

end Balance

end Mettapedia.QuantumTheory.YangMills.CenteredStar
