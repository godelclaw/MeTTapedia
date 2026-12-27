import Mettapedia.QuantumTheory.YangMills.CenteredStarMotion

/-!
# A finite descent at a balanced central star

Four arrows point along a fixed vector and four against it. Move two
of the negative arrows on distinct axes, using opposite tangential
increments. The sum of the increments is quadratic in the chord. The
large common coefficient of the centered mean therefore contributes
only at fourth order to the squared displacement.
-/

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace
open Finset

namespace Mettapedia.QuantumTheory.YangMills.CenteredStar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem row_add (k : ℕ) (u v : Index → E) :
    row k (u+v) = row k u + row k v := by
  ext i
  simp only [row,drift,Pi.add_apply,sum_add_distrib,smul_add]
  abel

theorem row_sub (k : ℕ) (u v : Index → E) :
    row k (u-v) = row k u - row k v := by
  ext i
  simp only [row,drift,Pi.sub_apply,sum_sub_distrib,smul_sub]
  abel

theorem square_row (k : ℕ) (u : Index → E) :
    square (row k u) =
      (side k ^ 8 - 1)/8 * ‖∑ i, u i‖^2 +
      (((k:ℝ)+1)^2 + (k:ℝ)^2) * square u -
      2*k*((k:ℝ)+1) * (∑ i, ⟪u i,u (opp i)⟫) := by
  have he : ∑ i, ‖u (opp i)‖^2 = ∑ i, ‖u i‖^2 :=
    Equiv.sum_comp opp (fun i => ‖u i‖^2)
  simp only [square,row,drift,norm_sub_sq_real,norm_add_sq_real,inner_add_left,
    real_inner_smul_left,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,
    sq_abs,sum_sub_distrib,sum_add_distrib,he,←mul_sum,sum_const,card_univ,
    Index,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,←inner_sum,
    Equiv.sum_comp opp u,real_inner_self_eq_norm_sq]
  unfold common
  ring

namespace Balance

variable {k : ℕ} {a v : E} {i j : Index} {h : ℝ}

theorem row_price (hk : 1 ≤ k) :
    ((k:ℝ)+1)^2 + (k:ℝ)^2 ≤ (5/81) * side k ^ 4 := by
  have ht : 3 ≤ side k := by
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    unfold side
    linarith
  have hs : 9 ≤ side k ^ 2 := by nlinarith
  have he : ((k:ℝ)+1)^2 + (k:ℝ)^2 = (side k ^ 2+1)/2 := by unfold side; ring
  nlinarith only [he,hs,sq_nonneg (side k ^ 2-9)]

def shift (i j : Index) (a v : E) (h : ℝ) (l : Index) :=
  (if l = i then h • a + v else 0) + (if l = j then h • a - v else 0)

theorem shift_sum : ∑ l, shift i j a v h l = (2*h) • a := by
  simp only [shift,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  module

theorem shift_sq (ha : ‖a‖ = 1) (hv : ‖v‖^2 = 2*h-h^2) (hij : i ≠ j) :
    square (shift i j a v h) = 4*h := by
  have he (l : Index) : ‖shift i j a v h l‖^2 =
      (if l = i then ‖h • a + v‖^2 else 0) +
      (if l = j then ‖h • a - v‖^2 else 0) := by
    by_cases hi : l = i
    · subst l; simp [shift,hij]
    · by_cases hj : l = j <;> simp [shift,hi,hj,hij.symm]
  simp only [square,he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,
    norm_add_sq_real,norm_sub_sq_real,norm_smul,ha,mul_one,Real.norm_eq_abs,sq_abs,hv]
  ring

theorem opp_ne : ∀ i, opp i ≠ i := by decide

theorem shift_opp (i j : Index) (ho : opp i ≠ j) (a v : E) (h : ℝ) :
    ∑ l, ⟪shift i j a v h l, shift i j a v h (opp l)⟫ = 0 := by
  apply sum_eq_zero
  intro l _
  have hoj : opp j ≠ i := by rintro rfl; simp at ho
  by_cases hi : l = i
  · subst l; simp [shift,ho,opp_ne]
  by_cases hj : l = j
  · subst l; simp [shift,hoj,opp_ne]
  simp [shift,hi,hj]

theorem squared_price (hk : 1 ≤ k) (ha : ‖a‖ = 1) (hv : ‖v‖^2 = 2*h-h^2)
    (hij : i ≠ j) (ho : opp i ≠ j) (hh : 0 ≤ h) (hs : side k ^ 4 * h ≤ 1/16) :
    square (row k (shift i j a v h)) ≤ 0.28 * side k ^ 4 * h := by
  rw [square_row,shift_opp i j ho,shift_sum,shift_sq ha hv hij,
    norm_smul,ha,mul_one,Real.norm_eq_abs,sq_abs]
  have hp := mul_le_mul_of_nonneg_right hs (show 0 ≤ side k ^ 4 * h by positivity)
  have he := mul_le_mul_of_nonneg_right (row_price hk) hh
  linarith only [hp,he,sq_nonneg h,mul_nonneg (pow_nonneg (side_pos k).le 4) hh]

theorem shift_unit {x : Index → E} (hx : ∀ l, ‖x l‖ = 1)
    (ha : ‖a‖ = 1) (hv : ‖v‖^2 = 2*h-h^2) (he : ⟪a,v⟫ = 0)
    (hij : i ≠ j) (hi : x i = -a) (hj : x j = -a) (l : Index) :
    ‖(x + shift i j a v h) l‖ = 1 := by
  by_cases hli : l = i
  · subst l
    have hu : (x + shift i j a v h) i = (h-1) • a + v := by
      simp [shift,hi,hij]
      module
    rw [hu]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_add_sq_real,real_inner_smul_left,he,norm_smul,ha,mul_one,
      Real.norm_eq_abs,sq_abs,hv]
    ring
  by_cases hlj : l = j
  · subst l
    have hu : (x + shift i j a v h) j = (h-1) • a - v := by
      simp [shift,hj,hij.symm]
      module
    rw [hu]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_sub_sq_real,real_inner_smul_left,he,norm_smul,ha,mul_one,
      Real.norm_eq_abs,sq_abs,hv]
    ring
  simp [shift,hli,hlj,hx]

theorem norm_increment (b v : E) (hb : ‖b‖ = 1) (r : ℝ) (hr : 1 ≤ r) :
    ‖r • b + v‖ ≤ ‖r • b‖ + ⟪b,v⟫ + ‖v‖^2 / 2 := by
  have he := norm_add_sq_real (r • b) v
  have er : ‖r • b‖ = r := by
    rw [norm_smul,hb,mul_one,Real.norm_eq_abs,abs_of_pos (by linarith)]
  rw [real_inner_smul_left,er] at he
  rw [er]
  apply le_of_mul_le_mul_left _ (show 0 < 2*r by linarith)
  linarith only [he,sq_nonneg (‖r • b + v‖ - r),mul_le_mul_of_nonneg_right hr (sq_nonneg ‖v‖)]

theorem shift_bilinear (y : Index → E) :
    ∑ l, ⟪y l,shift i j a v h l⟫ =
      h*(⟪y i,a⟫+⟪y j,a⟫)+⟪y i-y j,v⟫ := by
  have aux (c : Prop) [Decidable c] (x z : E) :
      ⟪x, if c then z else 0⟫ = if c then ⟪x,z⟫ else 0 := by split <;> simp
  simp only [shift,inner_add_right,aux,
    sum_add_distrib,sum_ite_eq',mem_univ,ite_true,inner_sub_right,
    real_inner_smul_right,inner_sub_left]
  ring

variable {x z : Index → E}

theorem mixed_row (hk : 1 ≤ k) (hx : ∀ l, ‖x l‖ = 1) (hz : ∀ l, ‖z l‖ = 1)
    (hb : ∑ l, x l = 0) (hm : ‖∑ l, z l‖ ≤ 8*0.04) (l : Index) :
    ‖row k (x-z) l‖ ≤ (0.04+2/27) * side k ^ 4 := by
  have ht : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hs : 3 ≤ side k := by unfold side; linarith
  have hc : 0 ≤ common k := by linarith [common_large hk]
  have hu : 27 * side k ≤ side k ^ 4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hs 3
    linarith only [mul_le_mul_of_nonneg_right hh (side_pos k).le]
  have hr (m : Index) : ‖(x-z) m‖ ≤ 2 := by
    simpa [hx,hz,one_add_one_eq_two] using norm_sub_le (x m) (z m)
  have he : ‖drift k (x-z)‖ ≤ common k * (8*0.04) := by
    simp only [drift,Pi.sub_apply,sum_sub_distrib,hb,zero_sub,norm_smul,norm_neg,
      Real.norm_eq_abs,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hm hc
  unfold row
  apply (norm_sub_le ..).trans
  apply (add_le_add_left (norm_add_le ..) _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  have he' : ((k:ℝ)+1)*‖(x-z) l‖ + k * ‖(x-z) (opp l)‖ ≤ 2 * side k := by
    unfold side
    linarith only [mul_le_mul_of_nonneg_left (hr l) (show 0 ≤ (k:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_left (hr (opp l)) (Nat.cast_nonneg (α := ℝ) k)]
  unfold common at he
  linarith only [he',he,hu]

def bill (k : ℕ) (x z : Index → E) :=
  ∑ l, (‖row k x l‖ - ⟪z l,row k x l⟫)

theorem bill_shift (hx : ∀ l, ‖x l‖ = 1)
    (hr : ∀ l, ∃ r : ℝ, 1 ≤ r ∧ row k x l = r • x l) (z d : Index → E) :
    bill k (x+d) z ≤ bill k x z + (∑ l, ⟪row k (x-z) l,d l⟫) + square (row k d) / 2 := by
  have he (l : Index) : ‖row k x l + row k d l‖ ≤ ‖row k x l‖ + ⟪x l,row k d l⟫ +
      ‖row k d l‖^2 / 2 := by
    obtain ⟨r,h,e⟩ := hr l
    rw [e]
    exact norm_increment _ _ (hx l) r h
  have hp := sum_le_sum (s := univ) (fun l _ => he l)
  have hf := symmetric k d (x-z)
  have hc (l : Index) : ⟪d l,row k (x-z) l⟫ = ⟪row k (x-z) l,d l⟫ := real_inner_comm ..
  simp only [form,hc,Pi.sub_apply,inner_sub_left,
    sum_sub_distrib] at hf
  simp only [sum_add_distrib,←sum_div] at hp
  simp only [bill,row_add,Pi.add_apply,inner_add_right,square,sum_sub_distrib,sum_add_distrib]
  linarith only [hf,hp]

theorem row_aligned (k : ℕ) (hb : ∑ l, x l = 0)
    (hx : ∀ l, x l = a ∨ x l = -a) (l : Index) :
    ∃ r : ℝ, 1 ≤ r ∧ row k x l = r • x l := by
  have he : x (opp l) = x l ∨ x (opp l) = -x l := by
    rcases hx (opp l) with ht|ht <;> rcases hx l with hu|hu <;> simp [ht,hu]
  rcases he with he|he
  · refine ⟨1,le_rfl,?_⟩
    rw [row,drift,hb,he]
    module
  · refine ⟨side k,by unfold side; linarith [Nat.cast_nonneg (α := ℝ) k],?_⟩
    rw [row,drift,hb,he,side]
    module

theorem bill_price (hk : 1 ≤ k) (ha : ‖a‖ = 1) (hv : ‖v‖^2 = 2*h-h^2)
    (hij : i ≠ j) (ho : opp i ≠ j) (hh : 0 ≤ h) (hs : side k ^ 4 * h ≤ 1/16)
    (hb : ∑ l, x l = 0) (hx : ∀ l, x l = a ∨ x l = -a)
    (hz : ∀ l, ‖z l‖ = 1) (hm : ‖∑ l, z l‖ ≤ 8*0.04)
    (hv' : ⟪row k (x-z) i - row k (x-z) j,v⟫ ≤ 0) :
    bill k (x + shift i j a v h) z ≤ bill k x z + 0.369 * side k ^ 4 * h := by
  have hu : ∀ l, ‖x l‖ = 1 := fun l => by rcases hx l with e|e <;> simp [e,ha]
  have hq := bill_shift hu (row_aligned k hb hx) z (shift i j a v h)
  rw [shift_bilinear] at hq
  have he (l : Index) : ⟪row k (x-z) l,a⟫ ≤ (0.04+2/27) * side k ^ 4 := by
    apply (real_inner_le_norm ..).trans
    rw [ha,mul_one]
    exact mixed_row hk hu hz hb hm l
  have hp := squared_price hk ha hv hij ho hh hs
  linarith only [hq,hp,hv',mul_le_mul_of_nonneg_left (add_le_add (he i) (he j)) hh,
    mul_nonneg (pow_nonneg (side_pos k).le 4) hh]

theorem radius_after (hk : 1 ≤ k) (ha : ‖a‖ = 1) (hv : ‖v‖^2 = 2*h-h^2)
    (hij : i ≠ j) (ho : opp i ≠ j) (hh : 0 ≤ h) (hs : side k ^ 4 * h ≤ 1/16)
    (hb : ∑ l, x l = 0) (hx : ∀ l, x l = a ∨ x l = -a) (l : Index) :
    1/2 ≤ ‖row k (x + shift i j a v h) l‖ := by
  obtain ⟨r,hr,he⟩ := row_aligned k hb hx l
  have hn : ‖x l‖ = 1 := by rcases hx l with e|e <;> simp [e,ha]
  have hp := squared_price hk ha hv hij ho hh hs
  have hl : ‖row k (shift i j a v h) l‖^2 ≤ square (row k (shift i j a v h)) :=
    single_le_sum (f := fun m => ‖row k (shift i j a v h) m‖^2)
      (fun m _ => sq_nonneg _) (mem_univ l)
  have he' : ‖row k (shift i j a v h) l‖ ≤ 1/2 := by
    nlinarith only [hp,hl,hs]
  have h := norm_sub_le (row k (x + shift i j a v h) l) (row k (shift i j a v h) l)
  rw [row_add,Pi.add_apply,add_sub_cancel_right,he,norm_smul,hn,mul_one,Real.norm_eq_abs,
    abs_of_pos (by linarith)] at h
  rw [row_add,Pi.add_apply,he]
  linarith

/-- The two incoming and outgoing costs of the eight arrows.
The second mean is in units of the unscaled centered block. -/
def action (k : ℕ) (s t : ℝ) (A x z : Index → E) :=
  s * (∑ l, (‖A l‖ - ⟪A l,x l⟫)) + (t / side k ^ 4) * bill k x z

variable {A : Index → E} {s t : ℝ}

/-- The improvement holds for a fixed positive chord, uniformly over output
directions of small common mean and all nonincreasing precisions. -/
theorem descent (hk : 1 ≤ k) (ha : ‖a‖ = 1) (hv : ‖v‖^2 = 2*h-h^2)
    (he : ⟪a,v⟫ = 0) (hij : i ≠ j) (ho : opp i ≠ j) (hh : 0 ≤ h)
    (hs : side k ^ 4 * h ≤ 1/16) (hb : ∑ l, x l = 0)
    (hx : ∀ l, x l = a ∨ x l = -a) (hi : x i = -a) (hj : x j = -a)
    (hz : ∀ l, ‖z l‖ = 1) (hm : ‖∑ l, z l‖ ≤ 8*0.04)
    (hi' : ∃ r : ℝ, 17/81 ≤ r ∧ A i = r • a)
    (hj' : ∃ r : ℝ, 17/81 ≤ r ∧ A j = r • a)
    (ht : 0 ≤ t) (hst : t ≤ s) :
    ∃ y : Index → E, (∀ l, ‖y l‖ = 1) ∧ (∀ l, 1/2 ≤ ‖row k y l‖) ∧
      (∀ l, l ≠ i → l ≠ j → y l = x l) ∧
      action k s t A y z + s*h/20 ≤ action k s t A x z := by
  obtain ⟨w,hw,hw',hw''⟩ : ∃ w : E, ‖w‖^2 = 2*h-h^2 ∧ ⟪a,w⟫ = 0 ∧
      ⟪row k (x-z) i - row k (x-z) j,w⟫ ≤ 0 := by
    rcases le_total ⟪row k (x-z) i - row k (x-z) j,v⟫ 0 with ht|ht
    · exact ⟨v,hv,he,ht⟩
    · exact ⟨-v,by rwa [norm_neg],by simp [he],by simpa using ht⟩
  have hu : ∀ l, ‖x l‖ = 1 := fun l => by rcases hx l with e|e <;> simp [e,ha]
  refine ⟨x + shift i j a w h,shift_unit hu ha hw hw' hij hi hj,
    radius_after hk ha hw hij ho hh hs hb hx,fun l hl hl' => by
      simp [shift,hl,hl'],?_⟩
  have hp := bill_price hk ha hw hij ho hh hs hb hx hz hm hw''
  have hn := pow_pos (side_pos k) 4
  have hp' : t / side k ^ 4 * bill k (x + shift i j a w h) z ≤
      t / side k ^ 4 * bill k x z + 0.369*t*h := by
    apply (mul_le_mul_of_nonneg_left hp (div_nonneg ht hn.le)).trans
    apply le_of_eq
    rw [mul_add]
    congr 1
    field_simp [(side_pos k).ne']
  have he' : h*(17/81+17/81) ≤ ∑ l, ⟪A l,shift i j a w h l⟫ := by
    obtain ⟨u,hu,eu⟩ := hi'
    obtain ⟨r,hr,er⟩ := hj'
    rw [shift_bilinear,eu,er,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_smul_left,real_inner_smul_left,hw',real_inner_self_eq_norm_sq,ha]
    linarith only [mul_le_mul_of_nonneg_left (add_le_add hu hr) hh]
  simp only [action,Pi.add_apply,inner_add_right,sum_sub_distrib,sum_add_distrib]
  linarith only [hp',mul_le_mul_of_nonneg_left he' (ht.trans hst),
    mul_le_mul_of_nonneg_right hst hh,mul_nonneg ht hh]

theorem pair_exists (ha : ‖a‖ = 1) (hb : ∑ l, x l = 0)
    (hx : ∀ l, x l = a ∨ x l = -a) :
    ∃ i j, i ≠ j ∧ opp i ≠ j ∧ x i = -a ∧ x j = -a := by
  classical
  have hn : a ≠ -a := by
    intro he
    have hu := congrArg (fun y => ⟪y,a⟫) he
    norm_num [ha] at hu
  have he (l : Index) : ⟪x l,a⟫ = 1 - 2 * (if x l = -a then (1:ℝ) else 0) := by
    rcases hx l with e|e <;> norm_num [e,hn,ha]
  have hs : ∑ l, ⟪x l,a⟫ = 0 := by rw [← sum_inner,hb,inner_zero_left]
  simp only [he,sum_sub_distrib,←mul_sum,sum_const,card_univ,Index,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at hs
  obtain ⟨i,hi⟩ : ∃ i, x i = -a := by
    by_contra! h
    norm_num [h] at hs
  by_contra! hh
  have hu (l : Index) : (if x l = -a then (1:ℝ) else 0) ≤
      (if l = i then 1 else 0) + (if l = opp i then 1 else 0) := by
    by_cases h : i = l
    · subst l; simp [hi,(opp_ne i).symm]
    by_cases h' : opp i = l
    · subst l; split <;> simp [opp_ne]
    simp [hh i l h h' hi,Ne.symm h,Ne.symm h']
  have hp := sum_le_sum (s := univ) (fun l _ => hu l)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at hp
  linarith

theorem transverse (b : OrthonormalBasis (Fin 4) ℝ E) (ha : ‖a‖ = 1)
    (hh : 0 ≤ h) (hs : h ≤ 1) : ∃ v, ‖v‖^2 = 2*h-h^2 ∧ ⟪a,v⟫ = 0 := by
  obtain ⟨u,hu,hl,hr⟩ := tangent (a := fun _ => a) (fun _ => ha) b
  let w := ∑ i, u i
  have hw : 0 < ‖w‖ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 6) (hl.trans hr)
  have he : ⟪a,w⟫ = 0 := by
    rw [real_inner_comm]
    unfold w
    rw [sum_inner]
    exact sum_eq_zero fun i _ => hu i
  refine ⟨(Real.sqrt (2*h-h^2)/‖w‖) • w,?_,by rw [real_inner_smul_right,he,mul_zero]⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_mul_cancel₀ _ hw.ne',
    Real.sq_sqrt (by nlinarith)]

/-- For every balanced sign configuration and every observation with
mean of norm at most 1/25, there is a two-arrow comparison saving at
least the incoming precision divided by 320 times the cell volume. -/
theorem balanced_change (b : OrthonormalBasis (Fin 4) ℝ E)
    (hk : 1 ≤ k) (ha : ‖a‖ = 1) (hb : ∑ l, x l = 0)
    (hx : ∀ l, x l = a ∨ x l = -a) (hz : ∀ l, ‖z l‖ = 1)
    (hm : ‖∑ l, z l‖ ≤ 8*0.04)
    (hA : ∀ l, x l = -a → ∃ r : ℝ, 17/81 ≤ r ∧ A l = r • a)
    (ht : 0 ≤ t) (hst : t ≤ s) :
    ∃ (i j : Index) (y : Index → E), i ≠ j ∧ opp i ≠ j ∧
      (∀ l, ‖y l‖ = 1) ∧ (∀ l, 1/2 ≤ ‖row k y l‖) ∧
      (∀ l, l ≠ i → l ≠ j → y l = x l) ∧
      action k s t A y z + s/(320*side k^4) ≤ action k s t A x z := by
  obtain ⟨i,j,hij,ho,hi,hj⟩ := pair_exists ha hb hx
  let h := 1/(16*side k^4)
  have hn := side_pos k
  have hp : 1 ≤ side k ^ 4 :=
    one_le_pow₀ (by unfold side; linarith [Nat.cast_nonneg (α := ℝ) k])
  have hh : 0 ≤ h := by unfold h; positivity
  have hu : h ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hs : side k ^ 4 * h ≤ 1/16 := by
    unfold h
    apply le_of_eq
    field_simp
  have he : s*h/20 = s/(320*side k^4) := by
    unfold h
    field_simp
    ring
  obtain ⟨v,hv,he'⟩ := transverse b ha hh hu
  obtain ⟨y,hy,hr,hf,hc⟩ :=
    descent hk ha hv he' hij ho hh hs hb hx hi hj hz hm (hA i hi) (hA j hj) ht hst
  exact ⟨i,j,y,hij,ho,hy,hr,hf,he ▸ hc⟩

end Balance

end Mettapedia.QuantumTheory.YangMills.CenteredStar
