import Mettapedia.QuantumTheory.YangMills.WilsonLatticeSobolev

/-!
# Finite tent windows on the four-dimensional torus

One-dimensional windows are convolutions of cyclic interval indicators.
For `0 < R <= L`, their squared mass is at least `R^3 / 2` and their
Dirichlet energy is at most `2 R`. Tensor products give actual finite
four-dimensional windows. Two different axis shifts have correlation
at least one quarter of the window mass when `R >= 2`.

The support lies in the coordinatewise product of interval--negative-interval
unions. No periodic boundary term is discarded; the construction allows `R = L`.
These counting identities supply volume-independent cutoff geometry.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
noncomputable section
open Finset
open scoped Classical
namespace Mettapedia.QuantumTheory.YangMills.WilsonLatticeWindows
open StrongCouplingCrossing

def interval (n R : ℕ) : Finset (ZMod (n+3)) := (range R).image (fun i : ℕ=>(i : ZMod (n+3)))

def indicator (n R : ℕ) (z : ZMod (n+3)) : ℝ := if z∈interval n R then 1 else 0

def tent (n R : ℕ) (z : ZMod (n+3)) : ℝ := ∑i∈range R,indicator n R (z+(i : ZMod (n+3)))

def tentSupport (n R : ℕ) : Finset (ZMod (n+3)) := interval n R ∪ (interval n R).image Neg.neg

lemma card_interval {n R : ℕ} (hR : R≤n+3) : (interval n R).card=R := by
  unfold interval
  rw [card_image_of_injOn]
  · exact card_range R
  · intro a ha b hb hab
    have haL : a<n+3 := (mem_range.mp ha).trans_le hR
    have hbL : b<n+3 := (mem_range.mp hb).trans_le hR
    have h:=congrArg (fun x : ZMod (n+3)=>x.val) hab
    simpa only [ZMod.val_natCast_of_lt haL,ZMod.val_natCast_of_lt hbL] using h

lemma sum_indicator {n R : ℕ} (hR : R≤n+3) : (∑z : ZMod (n+3),indicator n R z)=(R : ℝ) := by
  simp only [indicator,sum_boole]
  rw [filter_mem_eq_inter,univ_inter,card_interval hR]

lemma indicator_nonneg (n R : ℕ) (z : ZMod (n+3)) : 0≤ indicator n R z := by
  unfold indicator
  split_ifs <;> norm_num

lemma tent_nonneg (n R : ℕ) (z : ZMod (n+3)) : 0≤tent n R z :=
  sum_nonneg (fun _ _=>indicator_nonneg _ _ _)

lemma sum_tent {n R : ℕ} (hR : R≤n+3) : (∑z : ZMod (n+3),tent n R z)=(R : ℝ)^2 := by
  unfold tent
  rw [sum_comm]
  have hp (i : ℕ) : (∑z : ZMod (n+3),indicator n R (z+(i : ZMod (n+3))))=(R : ℝ) := by
    have h:=Equiv.sum_comp (Equiv.addRight (i : ZMod (n+3))) (indicator n R)
    change (∑z : ZMod (n+3),indicator n R (z+(i : ZMod (n+3))))=_ at h
    exact h.trans (sum_indicator hR)
  simp only [hp,sum_const,card_range,nsmul_eq_mul,pow_two]

lemma tent_difference (n R : ℕ) (z : ZMod (n+3)) :
    tent n R (z+1)-tent n R z=indicator n R (z+(R : ZMod (n+3)))-indicator n R z := by
  unfold tent
  rw [←sum_sub_distrib]
  have he (i : ℕ) : z+1+(i : ZMod (n+3))=z+((i+1 : ℕ) : ZMod (n+3)) := by push_cast;abel
  simp_rw [he]
  have h:=sum_range_sub (fun i : ℕ=>indicator n R (z+(i : ZMod (n+3)))) R
  simpa only [Nat.cast_zero,add_zero] using h

lemma tent_mem_support {n R : ℕ} (z : ZMod (n+3)) (hz : tent n R z≠0) : z∈tentSupport n R := by
  obtain ⟨i,hi,hiz⟩:=exists_ne_zero_of_sum_ne_zero hz
  have hiz' : z+(i : ZMod (n+3))∈interval n R := by
    by_contra hn
    exact hiz (by simp [indicator,hn])
  obtain ⟨j,hj,hji⟩:=mem_image.mp hiz'
  have hz' : z=(j : ZMod (n+3))-(i : ZMod (n+3)) := by rw [hji];abel
  by_cases hij : i≤j
  · apply mem_union_left
    apply mem_image.mpr
    refine ⟨j-i,mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) (mem_range.mp hj)),?_⟩
    rw [Nat.cast_sub hij,←hz']
  · apply mem_union_right
    apply mem_image.mpr
    have hji' : j ≤ i := le_of_lt (lt_of_not_ge hij)
    refine ⟨((i-j : ℕ) : ZMod (n+3)),?_,?_⟩
    · exact mem_image.mpr ⟨i-j,mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) (mem_range.mp hi)),rfl⟩
    · rw [Nat.cast_sub hji',hz']
      abel

lemma card_tentSupport {n R : ℕ} (hR : R≤n+3) : (tentSupport n R).card≤2*R := by
  have h:=(card_union_le (interval n R) ((interval n R).image Neg.neg)).trans
    (Nat.add_le_add_left (card_image_le) _)
  simpa only [tentSupport,card_interval hR,two_mul] using h

def tentMass (n R : ℕ) : ℝ := ∑z : ZMod (n+3),(tent n R z)^2

def tentBoundary (n R : ℕ) : ℝ := ∑z : ZMod (n+3),(tent n R (z+1)-tent n R z)^2

def tentCorrelation (n R : ℕ) : ℝ := ∑z : ZMod (n+3),tent n R (z+1)*tent n R z

lemma tentMass_nonneg (n R : ℕ) : 0≤tentMass n R := sum_nonneg (fun _ _=>sq_nonneg _)
lemma tentBoundary_nonneg (n R : ℕ) : 0≤tentBoundary n R := sum_nonneg (fun _ _=>sq_nonneg _)
lemma tentCorrelation_nonneg (n R : ℕ) : 0≤tentCorrelation n R :=
  sum_nonneg (fun _ _=>mul_nonneg (tent_nonneg _ _ _) (tent_nonneg _ _ _))

lemma tentMass_lower {n R : ℕ} (hR : R≤n+3) (hRpos : 0<R) : (R : ℝ)^3≤2*tentMass n R := by
  let s:=tentSupport n R
  have he : (∑z∈s,tent n R z)=(R : ℝ)^2 := by
    rw [←sum_tent hR]
    apply sum_subset (subset_univ s)
    intro z _ hzs
    by_contra hz
    exact hzs (tent_mem_support z hz)
  have hs:=sq_sum_le_card_mul_sum_sq (s:=s) (f:=tent n R)
  rw [he] at hs
  have hc : (s.card : ℝ)≤2*(R : ℝ) := by exact_mod_cast card_tentSupport hR
  have hsum : (∑z∈s,(tent n R z)^2)≤tentMass n R :=
    sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _=>sq_nonneg _)
  have hn : 0≤∑z∈s,(tent n R z)^2 := sum_nonneg (fun _ _=>sq_nonneg _)
  have h1:=mul_le_mul hc hsum hn (by positivity : 0≤2*(R : ℝ))
  have hr : (0:ℝ)<R := Nat.cast_pos.mpr hRpos
  have hp : (R : ℝ)*(R : ℝ)^3≤(R : ℝ)*(2*tentMass n R) := by nlinarith only [hs,h1]
  exact le_of_mul_le_mul_left hp hr

lemma tentBoundary_upper {n R : ℕ} (hR : R≤n+3) : tentBoundary n R≤2*(R : ℝ) := by
  have hp (z : ZMod (n+3)) :
      (indicator n R (z+(R : ZMod (n+3)))-indicator n R z)^2≤
        indicator n R (z+(R : ZMod (n+3)))+indicator n R z := by
    unfold indicator
    split_ifs <;> norm_num
  unfold tentBoundary
  simp_rw [tent_difference]
  have h:=sum_le_sum (fun z (_ : z∈(univ : Finset (ZMod (n+3))))=>hp z)
  rw [sum_add_distrib] at h
  have hs:=Equiv.sum_comp (Equiv.addRight (R : ZMod (n+3))) (indicator n R)
  change (∑z : ZMod (n+3),indicator n R (z+(R : ZMod (n+3))))=_ at hs
  rw [hs,sum_indicator hR] at h
  linarith only [h]

lemma tentBoundary_rate {n R : ℕ} (hR : R≤n+3) (hRpos : 0<R) :
    tentBoundary n R*(R : ℝ)^2≤4*tentMass n R := by
  have hm:=tentMass_lower hR hRpos
  have hb:=mul_le_mul_of_nonneg_right (tentBoundary_upper hR) (sq_nonneg (R : ℝ))
  nlinarith only [hm,hb]

lemma tentBoundary_eq (n R : ℕ) : tentBoundary n R=2*(tentMass n R-tentCorrelation n R) := by
  unfold tentBoundary tentMass tentCorrelation
  simp_rw [sub_sq]
  rw [sum_add_distrib,sum_sub_distrib]
  simp_rw [mul_assoc,←mul_sum]
  have hs:=Equiv.sum_comp (Equiv.addRight (1 : ZMod (n+3))) (fun z : ZMod (n+3)=>(tent n R z)^2)
  change (∑z : ZMod (n+3),(tent n R (z+1))^2)=_ at hs
  rw [hs]
  ring

lemma tentCorrelation_lower {n R : ℕ} (hR : R≤n+3) (hRtwo : 2≤R) :
    tentMass n R≤2*tentCorrelation n R := by
  have hpos : 0<R := by omega
  have hb:=tentBoundary_rate hR hpos
  have hn:=tentBoundary_nonneg n R
  have hRsq : (4:ℝ)≤(R : ℝ)^2 := by exact_mod_cast (by nlinarith only [hRtwo] : 4≤R^2)
  have hh:=mul_le_mul_of_nonneg_left hRsq hn
  have he:=tentBoundary_eq n R
  nlinarith only [hb,hh,he]


lemma sum_product (n : ℕ) (f : Fin 4 → ZMod (n+3) → ℝ) :
    (∑x : Site 4 n,∏μ : Fin 4,f μ (x μ))=∏μ : Fin 4,∑z : ZMod (n+3),f μ z := by
  simpa only [Fintype.piFinset_univ] using sum_prod_piFinset (univ : Finset (ZMod (n+3))) f

def window (n R : ℕ) (x : Site 4 n) : ℝ := ∏μ : Fin 4,tent n R (x μ)

def lineCorrelation (n R : ℕ) (a : ZMod (n+3)) : ℝ :=
  ∑z : ZMod (n+3),tent n R (z+a)*tent n R z

lemma lineCorrelation_zero (n R : ℕ) : lineCorrelation n R 0=tentMass n R := by
  simp only [lineCorrelation,add_zero,tentMass,pow_two]

lemma lineCorrelation_one (n R : ℕ) : lineCorrelation n R 1=tentCorrelation n R := rfl

lemma lineCorrelation_neg_one (n R : ℕ) : lineCorrelation n R (-1)=tentCorrelation n R := by
  have h:=Equiv.sum_comp (Equiv.addRight (1 : ZMod (n+3)))
    (fun z : ZMod (n+3)=>tent n R (z+(-1))*tent n R z)
  change (∑z : ZMod (n+3),tent n R (z+1+(-1))*tent n R (z+1))=lineCorrelation n R (-1) at h
  simp only [←sub_eq_add_neg,add_sub_cancel_right] at h
  rw [←h]
  unfold tentCorrelation
  apply sum_congr rfl
  intro z _
  ring

lemma window_mass (n R : ℕ) : (∑x : Site 4 n,(window n R x)^2)=tentMass n R^4 := by
  simp only [window,←prod_pow]
  rw [sum_product n (fun _ z=>(tent n R z)^2)]
  simp only [tentMass,prod_const,card_univ,Fintype.card_fin]

lemma window_correlation (n R : ℕ) (a : Site 4 n) :
    (∑x : Site 4 n,window n R (x+a)*window n R x)=∏μ : Fin 4,lineCorrelation n R (a μ) := by
  simp only [window,Pi.add_apply,←prod_mul_distrib]
  exact sum_product n (fun μ z=>tent n R (z+a μ)*tent n R z)

lemma window_unit_correlation (n R : ℕ) (μ : Fin 4) :
    (∑x : Site 4 n,window n R (x+step μ)*window n R x)=tentCorrelation n R*tentMass n R^3 := by
  rw [window_correlation]
  fin_cases μ <;> simp [Fin.prod_univ_succ,step,lineCorrelation_zero,lineCorrelation_one] <;> ring

lemma window_pair_correlation (n R : ℕ) (μ ν : Fin 4) (hlt : μ<ν) :
    (∑x : Site 4 n,window n R (x+(step μ-step ν))*window n R x)=
      tentCorrelation n R^2*tentMass n R^2 := by
  rw [window_correlation]
  fin_cases μ <;> fin_cases ν <;> norm_num at hlt
  all_goals simp [Fin.prod_univ_succ,step,lineCorrelation_zero,lineCorrelation_one,lineCorrelation_neg_one]
  all_goals ring

lemma window_pair_correlation_lower {n R : ℕ} (hR : R≤n+3) (hRtwo : 2≤R) (μ ν : Fin 4) (hlt : μ<ν) :
    (∑x : Site 4 n,(window n R x)^2)≤
      4*(∑x : Site 4 n,window n R (x+(step μ-step ν))*window n R x) := by
  rw [window_mass,window_pair_correlation n R μ ν hlt]
  have h:= (sq_le_sq₀ (tentMass_nonneg n R) (mul_nonneg (by norm_num) (tentCorrelation_nonneg n R))).mpr (tentCorrelation_lower hR hRtwo)
  have hh:=mul_le_mul_of_nonneg_right h (sq_nonneg (tentMass n R))
  nlinarith only [hh]


lemma tent_zero (n R : ℕ) : tent n R 0=(R : ℝ) := by
  unfold tent
  have hp (i : ℕ) (hi : i∈range R) : indicator n R (0+(i : ZMod (n+3)))=1 := by
    have hmem : (i : ZMod (n+3))∈interval n R := mem_image.mpr ⟨i,hi,rfl⟩
    simp only [zero_add,indicator,ite_eq_left hmem]
  rw [sum_congr rfl hp]
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one]

lemma window_zero (n R : ℕ) : window n R 0=(R : ℝ)^4 := by
  simp only [window,Pi.zero_apply,tent_zero,prod_const,card_univ,Fintype.card_fin]

lemma window_mass_pos {n R : ℕ} (hR : R≤n+3) (hRpos : 0<R) :
    0<(∑x : Site 4 n,(window n R x)^2) := by
  rw [window_mass]
  have hm:=tentMass_lower hR hRpos
  have hp : (0:ℝ)<(R : ℝ)^3 := by positivity
  exact pow_pos (by linarith only [hm,hp]) _

end Mettapedia.QuantumTheory.YangMills.WilsonLatticeWindows


namespace Mettapedia.QuantumTheory.YangMills.WilsonLatticeWindows
open StrongCouplingCrossing

lemma indicator_le_one (n R : ℕ) (z : ZMod (n+3)) : indicator n R z≤1 := by
  unfold indicator
  split_ifs <;> norm_num

lemma tent_le_radius (n R : ℕ) (z : ZMod (n+3)) : tent n R z≤(R : ℝ) := by
  have h:=sum_le_sum (fun i (_ : i∈range R)=>indicator_le_one n R (z+(i : ZMod (n+3))))
  simpa only [tent,sum_const,card_range,nsmul_eq_mul,mul_one] using h

lemma tent_difference_abs (n R : ℕ) (z : ZMod (n+3)) :
    |tent n R (z+1)-tent n R z|≤1 := by
  rw [tent_difference]
  unfold indicator
  split_ifs <;> norm_num

lemma window_nonneg (n R : ℕ) (x : Site 4 n) : 0≤window n R x :=
  prod_nonneg (fun _ _=>tent_nonneg _ _ _)

lemma window_le_radius (n R : ℕ) (x : Site 4 n) : window n R x≤(R : ℝ)^4 := by
  have h:=prod_le_prod (s:=(univ : Finset (Fin 4)))
    (f:=fun μ=>tent n R (x μ)) (g:=fun _=>(R : ℝ))
    (fun _ _=>tent_nonneg _ _ _) (fun _ _=>tent_le_radius _ _ _)
  simpa only [window,prod_const,card_univ,Fintype.card_fin] using h

lemma window_difference_abs (n R : ℕ) (x : Site 4 n) (μ : Fin 4) :
    |window n R (x+step (n:=n) μ : Site 4 n)-window n R x|≤(R : ℝ)^3 := by
  let P:=∏ν∈(univ : Finset (Fin 4)).erase μ,tent n R (x ν)
  have hP : 0≤P := prod_nonneg (fun _ _=>tent_nonneg _ _ _)
  have hPr : P≤(R : ℝ)^3 := by
    have h:=prod_le_prod (s:=(univ : Finset (Fin 4)).erase μ)
      (f:=fun ν=>tent n R (x ν)) (g:=fun _=>(R : ℝ))
      (fun _ _=>tent_nonneg _ _ _) (fun _ _=>tent_le_radius _ _ _)
    simpa only [P,prod_const,card_erase_of_mem (mem_univ μ),card_univ,Fintype.card_fin] using h
  have hnew:=mul_prod_erase (univ : Finset (Fin 4)) (fun ν=>tent n R ((x+step (n:=n) μ : Site 4 n) ν)) (mem_univ μ)
  have hold:=mul_prod_erase (univ : Finset (Fin 4)) (fun ν=>tent n R (x ν)) (mem_univ μ)
  have he : (∏ν∈(univ : Finset (Fin 4)).erase μ,tent n R ((x+step (n:=n) μ : Site 4 n) ν))=P := by
    apply prod_congr rfl
    intro ν hν
    have hne : ν≠μ := (mem_erase.mp hν).1
    simp only [Pi.add_apply,step,hne,ite_false,add_zero]
  unfold window
  rw [←hnew,←hold,he]
  have hμ : (x+step (n:=n) μ : Site 4 n) μ=x μ+1 := by simp [step]
  rw [hμ,←sub_mul,abs_mul,abs_of_nonneg hP]
  have h:=mul_le_mul (tent_difference_abs n R (x μ)) hPr hP (by norm_num : (0:ℝ)≤1)
  simpa only [one_mul] using h

def normalizedWindow (n R : ℕ) (x : Site 4 n) : ℝ := window n R x/(R : ℝ)^4

lemma normalizedWindow_nonneg (n R : ℕ) (x : Site 4 n) : 0≤normalizedWindow n R x :=
  div_nonneg (window_nonneg _ _ _) (pow_nonneg (Nat.cast_nonneg R) _)

lemma normalizedWindow_le_one {n R : ℕ} (hR : 0<R) (x : Site 4 n) : normalizedWindow n R x≤1 := by
  apply (div_le_one (pow_pos (Nat.cast_pos.mpr hR) _)).mpr
  exact window_le_radius n R x

lemma normalizedWindow_zero_iff {n R : ℕ} (hR : 0<R) (x : Site 4 n) :
    normalizedWindow n R x=0 ↔ window n R x=0 := by
  unfold normalizedWindow
  have hd : (R : ℝ)^4≠0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hR))
  simp only [div_eq_zero_iff,hd,or_false]

lemma normalizedWindow_difference_abs {n R : ℕ} (hR : 0<R) (x : Site 4 n) (μ : Fin 4) :
    |normalizedWindow n R (x+step (n:=n) μ : Site 4 n)-normalizedWindow n R x|≤1/(R : ℝ) := by
  have hr : (0:ℝ)<R := Nat.cast_pos.mpr hR
  unfold normalizedWindow
  rw [←sub_div,abs_div,abs_of_pos (pow_pos hr _)]
  calc
    _≤(R : ℝ)^3/(R : ℝ)^4 := div_le_div_of_nonneg_right (window_difference_abs n R x μ) (pow_nonneg hr.le _)
    _=_ := by field_simp

end Mettapedia.QuantumTheory.YangMills.WilsonLatticeWindows

namespace Mettapedia.QuantumTheory.YangMills.WilsonLatticeWindows
open StrongCouplingCrossing

lemma tent_nat_shift_abs (n R : ℕ) (z : ZMod (n+3)) : ∀m : ℕ,
    |tent n R (z+(m : ZMod (n+3)))-tent n R z|≤(m : ℝ) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have he : z+((m+1 : ℕ) : ZMod (n+3))=(z+(m : ZMod (n+3)))+1 := by push_cast;abel
    rw [he]
    have h:=abs_sub_le (tent n R ((z+(m : ZMod (n+3)))+1)) (tent n R (z+(m : ZMod (n+3)))) (tent n R z)
    have h1:=tent_difference_abs n R (z+(m : ZMod (n+3)))
    push_cast
    linarith only [h,h1,ih]

lemma tent_int_abs (n R : ℕ) (z : ℤ) :
    |tent n R (z : ZMod (n+3))-(R : ℝ)|≤(z.natAbs : ℝ) := by
  cases z with
  | ofNat m =>
    have h:=tent_nat_shift_abs n R 0 m
    simpa [tent_zero] using h
  | negSucc m =>
    have h:=tent_nat_shift_abs n R (-((m+1 : ℕ) : ZMod (n+3))) (m+1)
    simp only [neg_add_cancel,tent_zero] at h
    simpa only [Int.natAbs_negSucc,Int.cast_negSucc,abs_sub_comm] using h

lemma tent_lower_circle (n R : ℕ) (z : ZMod (n+3)) :
    (R : ℝ)-‖coordinateCircle n z‖≤tent n R z := by
  have h:=tent_int_abs n R z.valMinAbs
  rw [ZMod.coe_valMinAbs] at h
  rw [norm_coordinateCircle_eq]
  have hh:=abs_le.mp h
  linarith only [hh.1]

lemma normalizedWindow_interior {n R : ℕ} (hR : 0<R) (x : Site 4 n)
    (hx : ∀μ : Fin 4,‖coordinateCircle n (x μ)‖≤(R : ℝ)/2) :
    (1/16:ℝ)≤normalizedWindow n R x := by
  have hr : (0:ℝ)<R := Nat.cast_pos.mpr hR
  have ht (μ : Fin 4) : (R : ℝ)/2≤tent n R (x μ) := by
    have h:=tent_lower_circle n R (x μ)
    linarith only [h,hx μ]
  have hprod:=prod_le_prod (s:=(univ : Finset (Fin 4)))
    (f:=fun _=>(R : ℝ)/2) (g:=fun μ=>tent n R (x μ))
    (fun _ _=>by positivity) (fun μ _=>ht μ)
  simp only [prod_const,card_univ,Fintype.card_fin] at hprod
  apply (le_div_iff₀ (pow_pos hr 4)).mpr
  change (1/16:ℝ)*(R : ℝ)^4≤window n R x
  calc
    _=((R : ℝ)/2)^4 := by ring
    _≤_ := hprod

lemma normalizedWindow_interior_dist {n R : ℕ} (hR : 0<R) (l k : Link 4 n)
    (hnear : dist l k≤(R : ℝ)/2) :
    (1/16:ℝ)≤normalizedWindow n R (l.1-k.1) := by
  apply normalizedWindow_interior hR
  intro μ
  have h:=dist_le_pi_dist (position l) (position k) μ
  have he : dist (position l μ) (position k μ)=‖coordinateCircle n ((l.1-k.1) μ)‖ := by
    simp only [position,dist_eq_norm,←map_sub,Pi.sub_apply]
  rw [he] at h
  change _≤dist l k at h
  exact h.trans hnear

end Mettapedia.QuantumTheory.YangMills.WilsonLatticeWindows
