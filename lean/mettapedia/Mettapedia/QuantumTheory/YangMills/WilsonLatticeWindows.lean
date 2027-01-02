import Mettapedia.QuantumTheory.YangMills.WilsonLatticeSobolev
import Mettapedia.QuantumTheory.YangMills.WilsonDyadicGeometry

/-!
# Finite tent and plateau windows on the four-dimensional torus

One-dimensional windows are convolutions of cyclic interval indicators.
For `0 < R <= L`, their squared mass is at least `R^3 / 2` and their
Dirichlet energy is at most `2 R`. Tensor products give actual finite
four-dimensional windows. Two different axis shifts have correlation
at least one quarter of the window mass when `R >= 2`.

The support lies in the coordinatewise product of interval--negative-interval
unions. No periodic boundary term is discarded; the construction allows `R = L`.
These counting identities supply volume-independent cutoff geometry.

Plateau windows have an exact inner region and slope at most `1/B`.
Their rescaling keeps leading cutoff domination with coefficient one.
Tapers grow by `3/2`, so their physical widths and squared slopes are
summable; the corresponding control radii remain bounded in physical units.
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
  have h:=prod_le_prod₀ (s:=(univ : Finset (Fin 4)))
    (f:=fun μ=>tent n R (x μ)) (g:=fun _=>(R : ℝ))
    (fun _ _=>tent_nonneg _ _ _) (fun _ _=>tent_le_radius _ _ _)
  simpa only [window,prod_const,card_univ,Fintype.card_fin] using h

lemma window_difference_abs (n R : ℕ) (x : Site 4 n) (μ : Fin 4) :
    |window n R (x+step (n:=n) μ : Site 4 n)-window n R x|≤(R : ℝ)^3 := by
  let P:=∏ν∈(univ : Finset (Fin 4)).erase μ,tent n R (x ν)
  have hP : 0≤P := prod_nonneg (fun _ _=>tent_nonneg _ _ _)
  have hPr : P≤(R : ℝ)^3 := by
    have h:=prod_le_prod₀ (s:=(univ : Finset (Fin 4)).erase μ)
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
  have hprod:=prod_le_prod₀ (s:=(univ : Finset (Fin 4)))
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

namespace Mettapedia.QuantumTheory.YangMills.WilsonLatticeWindows
open StrongCouplingCrossing WilsonDyadicGeometry

def unitClamp (r : ℝ) : ℝ := min 1 (max 0 r)

lemma unitClamp_nonneg (r : ℝ) : 0≤unitClamp r := le_min (by norm_num) (le_max_left _ _)
lemma unitClamp_le_one (r : ℝ) : unitClamp r≤1 := min_le_left _ _
lemma unitClamp_mono {a b : ℝ} (hab : a≤b) : unitClamp a≤unitClamp b :=
  min_le_min_left 1 (max_le_max_left 0 hab)

lemma unitClamp_abs_le (a b : ℝ) : |unitClamp a-unitClamp b|≤|a-b| := by
  have hL : LipschitzWith 1 unitClamp := by
    exact ((LipschitzWith.id : LipschitzWith 1 (fun x : ℝ=>x)).const_max 0).const_min 1
  have h:=hL.dist_le_mul a b
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using h

lemma unitClamp_le_add {a b c : ℝ} (hc : 0≤c) (hab : a≤b+c) :
    unitClamp a≤unitClamp b+c := by
  rcases le_total a b with h|h
  · have h1:=unitClamp_mono h
    linarith only [h1,hc]
  · have h1:=unitClamp_abs_le a b
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at h1
    have h2:unitClamp a-unitClamp b≤|unitClamp a-unitClamp b| := le_abs_self _
    linarith only [h1,h2,hab]

def plateauRamp (P B r : ℝ) : ℝ := unitClamp ((P+B-r)/B)

lemma plateauRamp_nonneg (P B r : ℝ) : 0≤plateauRamp P B r := unitClamp_nonneg _
lemma plateauRamp_le_one (P B r : ℝ) : plateauRamp P B r≤1 := unitClamp_le_one _

lemma plateauRamp_antitone {P B : ℝ} (hB : 0<B) {r s : ℝ} (hrs : r≤s) :
    plateauRamp P B s≤plateauRamp P B r := by
  apply unitClamp_mono
  exact div_le_div_of_nonneg_right (by linarith only [hrs]) hB.le

lemma plateauRamp_abs_le {P B : ℝ} (hB : 0<B) (r s : ℝ) :
    |plateauRamp P B r-plateauRamp P B s|≤|r-s|/B := by
  have h:=unitClamp_abs_le ((P+B-r)/B) ((P+B-s)/B)
  have he : (P+B-r)/B-(P+B-s)/B=(s-r)/B := by ring
  rw [he,abs_div,abs_of_pos hB,abs_sub_comm s r] at h
  exact h

lemma plateauRamp_eq_one {P B r : ℝ} (hB : 0<B) (hr : r≤P) : plateauRamp P B r=1 := by
  have h : (1:ℝ)≤(P+B-r)/B := (le_div_iff₀ hB).mpr (by linarith only [hr])
  unfold plateauRamp unitClamp
  rw [max_eq_right (by linarith only [h]),min_eq_left h]

lemma plateauRamp_support {P B r : ℝ} (hB : 0<B) (hpos : 0<plateauRamp P B r) : r<P+B := by
  by_contra h
  have hr : P+B-r≤0 := by linarith only [le_of_not_gt h]
  have harg : (P+B-r)/B≤0 := div_nonpos_of_nonpos_of_nonneg hr hB.le
  have hz : plateauRamp P B r=0 := by
    unfold plateauRamp unitClamp
    rw [max_eq_left harg,min_eq_right (by norm_num : (0:ℝ)≤1)]
  rw [hz] at hpos
  exact (lt_irrefl _ hpos).elim

lemma plateauRamp_doubling_lower {P B M r s : ℝ} (hB : 0<B) (hs : s≤2*r+M) :
    plateauRamp P B r≤plateauRamp (2*P+M) (2*B) s := by
  apply unitClamp_mono
  apply (div_le_div_iff₀ hB (mul_pos (by norm_num) hB)).mpr
  have h:=mul_nonneg hB.le (sub_nonneg.mpr hs)
  nlinarith only [h]

lemma plateauRamp_doubling_upper {P B M r s : ℝ} (hB : 0<B) (hM : 0≤M) (hs : 2*r-M≤s) :
    plateauRamp (2*P+M) (2*B) s≤plateauRamp P B r+M/B := by
  apply unitClamp_le_add (div_nonneg hM hB.le)
  rw [←add_div]
  apply (div_le_div_iff₀ (mul_pos (by norm_num) hB) hB).mpr
  have h:=mul_nonneg hB.le (sub_nonneg.mpr hs)
  nlinarith only [h]

end Mettapedia.QuantumTheory.YangMills.WilsonLatticeWindows

namespace Mettapedia.QuantumTheory.YangMills.WilsonLatticeWindows
open StrongCouplingCrossing WilsonDyadicGeometry

lemma prod_le_prod_add_card {ι : Type*} (s : Finset ι) (a b : ι → ℝ) {c : ℝ} (hc : 0≤c) :
    (∀i∈s,0≤a i) → (∀i∈s,0≤b i) → (∀i∈s,a i≤1) → (∀i∈s,b i≤1) →
    (∀i∈s,a i≤b i+c) → (∏i∈s,a i)≤(∏i∈s,b i)+(s.card : ℝ)*c := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _ _ _ _ _;simp
  | @insert i s hi ih =>
    intro ha hb ha1 hb1 hab
    have hai:=ha i (mem_insert_self _ _)
    have hbi:=hb i (mem_insert_self _ _)
    have hbi1:=hb1 i (mem_insert_self _ _)
    have hrest:=ih (fun j hj=>ha j (mem_insert_of_mem hj)) (fun j hj=>hb j (mem_insert_of_mem hj))
      (fun j hj=>ha1 j (mem_insert_of_mem hj)) (fun j hj=>hb1 j (mem_insert_of_mem hj))
      (fun j hj=>hab j (mem_insert_of_mem hj))
    have hnA : 0≤∏j∈s,a j := prod_nonneg (fun j hj=>ha j (mem_insert_of_mem hj))
    have hA1 : (∏j∈s,a j)≤1 := prod_le_one₀ (fun j hj=>ha j (mem_insert_of_mem hj))
      (fun j hj=>ha1 j (mem_insert_of_mem hj))
    have hmain:=mul_le_mul_of_nonneg_right (hab i (mem_insert_self _ _)) hnA
    have hrestp:=mul_le_mul_of_nonneg_left hrest hbi
    have hcA:=mul_le_mul_of_nonneg_left hA1 hc
    have hbcount:=mul_le_mul_of_nonneg_right hbi1 (mul_nonneg (Nat.cast_nonneg s.card) hc)
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    nlinarith only [hmain,hrestp,hcA,hbcount]

def plateauWindow (n : ℕ) (P B : ℝ) (x : Site 4 n) : ℝ :=
  ∏μ : Fin 4,plateauRamp P B ‖coordinateCircle n (x μ)‖

lemma plateauWindow_nonneg (n : ℕ) (P B : ℝ) (x : Site 4 n) : 0≤plateauWindow n P B x :=
  prod_nonneg (fun _ _=>plateauRamp_nonneg _ _ _)

lemma plateauWindow_le_one (n : ℕ) (P B : ℝ) (x : Site 4 n) : plateauWindow n P B x≤1 :=
  prod_le_one₀ (fun _ _=>plateauRamp_nonneg _ _ _) (fun _ _=>plateauRamp_le_one _ _ _)

lemma norm_coordinate_double_error {n : ℕ} (x : Site 4 (doubleIndex n)) (y : Site 4 n) (μ : Fin 4) :
    |‖coordinateCircle (doubleIndex n) (x μ)‖-2*‖coordinateCircle n (y μ)‖|≤
      dist ((x,0) : Link 4 (doubleIndex n)) (doubleSite y,0) := by
  have hd : ‖coordinateCircle (doubleIndex n) (doubleSite y μ)‖=2*‖coordinateCircle n (y μ)‖ :=
    norm_doubleCoordinate (y μ)
  rw [←hd]
  have h1 : |‖coordinateCircle (doubleIndex n) (x μ)‖-‖coordinateCircle (doubleIndex n) (doubleSite y μ)‖|≤
      dist (coordinateCircle (doubleIndex n) (x μ)) (coordinateCircle (doubleIndex n) (doubleSite y μ)) := by
    simpa only [dist_eq_norm] using abs_norm_sub_norm_le (coordinateCircle (doubleIndex n) (x μ))
      (coordinateCircle (doubleIndex n) (doubleSite y μ))
  have h2:=dist_le_pi_dist (position ((x,0) : Link 4 (doubleIndex n))) (position ((doubleSite y,0) : Link 4 (doubleIndex n))) μ
  exact h1.trans h2

/-- A bounded padding preserves the cutoff through a genuine lattice doubling. -/
lemma plateauWindow_doubling_lower {n : ℕ} {P B M : ℝ} (hB : 0<B)
    (x : Site 4 (doubleIndex n)) (y : Site 4 n)
    (hnear : dist ((x,0) : Link 4 (doubleIndex n)) (doubleSite y,0)≤M) :
    plateauWindow n P B y≤plateauWindow (doubleIndex n) (2*P+M) (2*B) x := by
  apply prod_le_prod₀
  · intro μ _;exact plateauRamp_nonneg _ _ _
  · intro μ _
    have h:=(norm_coordinate_double_error x y μ).trans hnear
    have hab:=abs_le.mp h
    apply plateauRamp_doubling_lower hB
    linarith only [hab.2]

lemma plateauWindow_doubling_upper {n : ℕ} {P B M : ℝ} (hB : 0<B) (hM : 0≤M)
    (x : Site 4 (doubleIndex n)) (y : Site 4 n)
    (hnear : dist ((x,0) : Link 4 (doubleIndex n)) (doubleSite y,0)≤M) :
    plateauWindow (doubleIndex n) (2*P+M) (2*B) x≤plateauWindow n P B y+4*M/B := by
  have h:=prod_le_prod_add_card (univ : Finset (Fin 4))
    (fun μ=>plateauRamp (2*P+M) (2*B) ‖coordinateCircle (doubleIndex n) (x μ)‖)
    (fun μ=>plateauRamp P B ‖coordinateCircle n (y μ)‖) (div_nonneg hM hB.le)
    (fun _ _=>plateauRamp_nonneg _ _ _) (fun _ _=>plateauRamp_nonneg _ _ _)
    (fun _ _=>plateauRamp_le_one _ _ _) (fun _ _=>plateauRamp_le_one _ _ _)
    (fun μ _=>by
      have h:=(norm_coordinate_double_error x y μ).trans hnear
      have hab:=abs_le.mp h
      apply plateauRamp_doubling_upper hB hM
      linarith only [hab.1])
  simpa only [plateauWindow,card_univ,Fintype.card_fin,Nat.cast_ofNat,mul_div_assoc] using h

lemma unitClamp_dilate {a x : ℝ} (ha : 1≤a) :
    unitClamp x≤unitClamp (a*x) ∧ unitClamp (a*x)≤a*unitClamp x := by
  by_cases hx : x≤0
  · have hax : a*x≤0 := mul_nonpos_of_nonneg_of_nonpos (by linarith only [ha]) hx
    simp only [unitClamp,max_eq_left hx,max_eq_left hax,min_eq_right (by norm_num : (0:ℝ)≤1),mul_zero,le_refl,and_self]
  · have hx0 : 0≤x := (lt_of_not_ge hx).le
    by_cases hx1 : 1≤x
    · have hax : 1≤a*x := by nlinarith only [ha,hx1]
      have hax0 : 0≤a*x := by positivity
      simp only [unitClamp,max_eq_right hx0,max_eq_right hax0,min_eq_left hx1,min_eq_left hax,mul_one,le_refl,true_and]
      exact ha
    · have h1 : x≤1 := (lt_of_not_ge hx1).le
      have hax0 : 0≤a*x := by positivity
      have hxa : x≤a*x := by nlinarith only [ha,hx0]
      simp only [unitClamp,max_eq_right hx0,max_eq_right hax0,min_eq_right h1]
      exact ⟨le_min h1 hxa,min_le_right _ _⟩

lemma plateauRamp_narrow {P B M r : ℝ} (hB : 0<B) :
    plateauRamp (2*P+M) (2*B) r≤plateauRamp (2*P+B/2+M) ((3/2)*B) r ∧
    plateauRamp (2*P+B/2+M) ((3/2)*B) r≤(4/3)*plateauRamp (2*P+M) (2*B) r := by
  have he : (2*P+B/2+M+(3/2)*B-r)/((3/2)*B)=(4/3)*((2*P+M+2*B-r)/(2*B)) := by
    field_simp; ring
  unfold plateauRamp
  rw [he]
  exact unitClamp_dilate (by norm_num)

lemma plateauWindow_narrow {n : ℕ} {P B M : ℝ} (hB : 0<B) (x : Site 4 (doubleIndex n)) :
    plateauWindow (doubleIndex n) (2*P+M) (2*B) x≤
      plateauWindow (doubleIndex n) (2*P+B/2+M) ((3/2)*B) x ∧
    plateauWindow (doubleIndex n) (2*P+B/2+M) ((3/2)*B) x≤
      (4/3:ℝ)^4*plateauWindow (doubleIndex n) (2*P+M) (2*B) x := by
  constructor
  · exact prod_le_prod₀ (fun _ _=>plateauRamp_nonneg _ _ _) (fun μ _=>(plateauRamp_narrow hB (r:=‖coordinateCircle (doubleIndex n) (x μ)‖)).1)
  · have h:=prod_le_prod₀ (s:=(univ : Finset (Fin 4)))
      (f:=fun μ=>plateauRamp (2*P+B/2+M) ((3/2)*B) ‖coordinateCircle (doubleIndex n) (x μ)‖)
      (g:=fun μ=>(4/3)*plateauRamp (2*P+M) (2*B) ‖coordinateCircle (doubleIndex n) (x μ)‖)
      (fun _ _=>plateauRamp_nonneg _ _ _)
      (fun μ _=>(plateauRamp_narrow hB (r:=‖coordinateCircle (doubleIndex n) (x μ)‖)).2)
    simpa only [plateauWindow,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using h

lemma plateauWindow_scale_lower {n : ℕ} {P B M : ℝ} (hB : 0<B)
    (x : Site 4 (doubleIndex n)) (y : Site 4 n)
    (hnear : dist ((x,0) : Link 4 (doubleIndex n)) (doubleSite y,0)≤M) :
    plateauWindow n P B y≤plateauWindow (doubleIndex n) (2*P+B/2+M) ((3/2)*B) x :=
  (plateauWindow_doubling_lower hB x y hnear).trans (plateauWindow_narrow hB x).1

lemma plateauWindow_scale_upper {n : ℕ} {P B M : ℝ} (hB : 0<B) (hM : 0≤M)
    (x : Site 4 (doubleIndex n)) (y : Site 4 n)
    (hnear : dist ((x,0) : Link 4 (doubleIndex n)) (doubleSite y,0)≤M) :
    plateauWindow (doubleIndex n) (2*P+B/2+M) ((3/2)*B) x≤
      (4/3:ℝ)^4*(plateauWindow n P B y+4*M/B) :=
  (plateauWindow_narrow hB x).2.trans
    (mul_le_mul_of_nonneg_left (plateauWindow_doubling_upper hB hM x y hnear) (by positivity))

def localTaperWidth (B : ℝ) (j : ℕ) : ℝ := (3/2:ℝ)^j*B

def localControlRadius (P B M : ℝ) (j : ℕ) : ℝ :=
  (2:ℝ)^j*(P+4*B+M)-4*localTaperWidth B j-M

lemma localTaperWidth_zero (B : ℝ) : localTaperWidth B 0=B := by unfold localTaperWidth;ring
lemma localControlRadius_zero (P B M : ℝ) : localControlRadius P B M 0=P := by
  unfold localControlRadius localTaperWidth;ring

lemma localTaperWidth_succ (B : ℝ) (j : ℕ) :
    localTaperWidth B (j+1)=(3/2)*localTaperWidth B j := by
  unfold localTaperWidth
  rw [pow_succ]
  ring

lemma localControlRadius_succ (P B M : ℝ) (j : ℕ) :
    localControlRadius P B M (j+1)=2*localControlRadius P B M j+2*localTaperWidth B j+M := by
  unfold localControlRadius
  rw [localTaperWidth_succ,pow_succ]
  ring

lemma localTaperWidth_pos {B : ℝ} (hB : 0<B) (j : ℕ) : 0<localTaperWidth B j := by
  unfold localTaperWidth
  positivity

lemma localControlRadius_nonneg {P B M : ℝ} (hP : 0≤P) (hB : 0≤B) (hM : 0≤M) (j : ℕ) :
    0≤localControlRadius P B M j := by
  induction j with
  | zero => simpa only [localControlRadius_zero] using hP
  | succ j ih =>
    rw [localControlRadius_succ]
    have ht : 0≤localTaperWidth B j := mul_nonneg (pow_nonneg (by norm_num) _) hB
    positivity

lemma local_physical_radius_le {P B M : ℝ} (hB : 0≤B) (hM : 0≤M) (j : ℕ) :
    localControlRadius P B M j/(2:ℝ)^j≤P+4*B+M := by
  apply (div_le_iff₀ (pow_pos (by norm_num) j)).mpr
  unfold localControlRadius localTaperWidth
  have ht : 0≤(3/2:ℝ)^j*B := mul_nonneg (pow_nonneg (by norm_num) _) hB
  nlinarith only [ht,hM]

lemma local_physical_taper (B : ℝ) (j : ℕ) :
    localTaperWidth B j/(2:ℝ)^j=(3/4:ℝ)^j*B := by
  unfold localTaperWidth
  rw [mul_div_right_comm,←div_pow]
  norm_num

lemma local_squared_slope (B : ℝ) (j : ℕ) :
    (localTaperWidth B j)^(-2:ℤ)=(4/9:ℝ)^j/B^2 := by
  unfold localTaperWidth
  have hp : ((3/2:ℝ)^j)^2=(9/4:ℝ)^j := by rw [←pow_mul,pow_mul'];norm_num
  rw [zpow_neg,zpow_ofNat,mul_pow,hp,mul_inv_rev]
  have he : ((9/4:ℝ)^j)⁻¹=(4/9:ℝ)^j := by rw [←inv_pow];norm_num
  rw [he]
  simp only [div_eq_mul_inv]
  ring

lemma sum_physical_tapers_le {B : ℝ} (hB : 0≤B) (N : ℕ) :
    (∑j∈range N,localTaperWidth B j/(2:ℝ)^j)≤4*B := by
  simp_rw [local_physical_taper]
  rw [←sum_mul]
  have h:=geom_sum_mul (3/4:ℝ) N
  have hp : 0≤(3/4:ℝ)^N := by positivity
  have hs : (∑j∈range N,(3/4:ℝ)^j)≤4 := by linarith only [h,hp]
  exact mul_le_mul_of_nonneg_right hs hB

lemma sum_squared_slopes_le (B : ℝ) (N : ℕ) :
    (∑j∈range N,(localTaperWidth B j)^(-2:ℤ))≤(9/5:ℝ)/B^2 := by
  simp_rw [local_squared_slope]
  rw [←sum_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg B)
  have h:=geom_sum_mul (4/9:ℝ) N
  have hp : 0≤(4/9:ℝ)^N := by positivity
  linarith only [h,hp]

lemma plateauWindow_eq_one {n : ℕ} {P B : ℝ} (hB : 0<B) (x : Site 4 n)
    (hx : ∀μ,‖coordinateCircle n (x μ)‖≤P) : plateauWindow n P B x=1 := by
  unfold plateauWindow
  simp only [plateauRamp_eq_one hB (hx _),prod_const_one]

lemma plateauWindow_support {n : ℕ} {P B : ℝ} (hB : 0<B) (x : Site 4 n)
    (hx : 0<plateauWindow n P B x) (μ : Fin 4) : ‖coordinateCircle n (x μ)‖<P+B := by
  have hne : plateauRamp P B ‖coordinateCircle n (x μ)‖≠0 := by
    intro he
    have hz : plateauWindow n P B x=0 := by
      exact prod_eq_zero (mem_univ μ) he
    linarith only [hx,hz]
  exact plateauRamp_support hB (lt_of_le_of_ne (plateauRamp_nonneg _ _ _) (Ne.symm hne))

lemma norm_circle_step_difference (n : ℕ) (z : ZMod (n+3)) :
    |‖coordinateCircle n (z+1)‖-‖coordinateCircle n z‖|≤1 := by
  have h1:=abs_norm_sub_norm_le (coordinateCircle n (z+1)) (coordinateCircle n z)
  have h2 : ‖coordinateCircle n (z+1)-coordinateCircle n z‖≤1 := by
    rw [map_add,add_sub_cancel_left]
    exact norm_coordinateCircle_one_le n
  exact h1.trans h2

lemma plateauWindow_step_abs {n : ℕ} {P B : ℝ} (hB : 0<B) (x : Site 4 n) (μ : Fin 4) :
    |plateauWindow n P B (x+step (n:=n) μ)-plateauWindow n P B x|≤1/B := by
  let a (ν : Fin 4):=plateauRamp P B ‖coordinateCircle n (x ν)‖
  let E:=∏ν∈(univ : Finset (Fin 4)).erase μ,a ν
  have hE : 0≤E := prod_nonneg (fun _ _=>plateauRamp_nonneg _ _ _)
  have hE1 : E≤1 := prod_le_one₀ (fun _ _=>plateauRamp_nonneg _ _ _)
    (fun _ _=>plateauRamp_le_one _ _ _)
  have hnew:=mul_prod_erase (univ : Finset (Fin 4))
    (fun ν=>plateauRamp P B ‖coordinateCircle n ((x+step (n:=n) μ : Site 4 n) ν)‖) (mem_univ μ)
  have hold:=mul_prod_erase (univ : Finset (Fin 4)) a (mem_univ μ)
  have he : (∏ν∈(univ : Finset (Fin 4)).erase μ,
      plateauRamp P B ‖coordinateCircle n ((x+step (n:=n) μ : Site 4 n) ν)‖)=E := by
    apply prod_congr rfl
    intro ν hν
    have hne : ν≠μ := (mem_erase.mp hν).1
    simp only [Pi.add_apply,step,hne,ite_false,add_zero,a]
  unfold plateauWindow
  change |(∏ν : Fin 4,plateauRamp P B ‖coordinateCircle n ((x+step (n:=n) μ : Site 4 n) ν)‖)-(∏ν : Fin 4,a ν)|≤_
  rw [←hnew,←hold,he]
  have hμ : (x+step (n:=n) μ : Site 4 n) μ=x μ+1 := by simp [step]
  rw [hμ,←sub_mul,abs_mul,abs_of_nonneg hE]
  have hab : |plateauRamp P B ‖coordinateCircle n (x μ+1)‖-a μ|≤1/B :=
    (plateauRamp_abs_le hB _ _).trans (div_le_div_of_nonneg_right (norm_circle_step_difference n (x μ)) hB.le)
  have h:=mul_le_mul hab hE1 hE (div_nonneg (by norm_num) hB.le)
  simpa only [mul_one] using h

lemma plateauWindow_support_dist {n : ℕ} {P B : ℝ} (hP : 0≤P) (hB : 0<B)
    (x c : Site 4 n) (hx : 0<plateauWindow n P B (x-c)) :
    dist ((x,0) : Link 4 n) (c,0)≤P+B := by
  rw [dist_link_eq]
  apply (dist_pi_le_iff (add_nonneg hP hB.le)).mpr
  intro μ
  change dist (coordinateCircle n (x μ)) (coordinateCircle n (c μ))≤P+B
  rw [dist_eq_norm,←map_sub]
  exact (plateauWindow_support hB (x-c) hx μ).le

end Mettapedia.QuantumTheory.YangMills.WilsonLatticeWindows

namespace Mettapedia.QuantumTheory.YangMills.WilsonLatticeWindows
open StrongCouplingCrossing WilsonDyadicGeometry
lemma doubleSite_sub' {n : ℕ} (x c : Site 4 n) : doubleSite (x-c)=doubleSite x-doubleSite c := by
  funext μ
  exact map_sub (doubleCoordinate n) (x μ) (c μ)

lemma site_dist_sub {n : ℕ} (x y c : Site 4 n) :
    dist ((x-c,0) : Link 4 n) (y-c,0)=dist ((x,0) : Link 4 n) (y,0) := by
  have he (a b : Site 4 n) : position ((a-b,0) : Link 4 n)=
      position ((a,0) : Link 4 n)-position ((b,0) : Link 4 n) := by
    funext μ
    exact map_sub (coordinateCircle n) (a μ) (b μ)
  rw [dist_link_eq,dist_link_eq,he,he,dist_sub_right]

lemma plateauWindow_scale_lower_centered {n : ℕ} {P B M : ℝ} (hB : 0<B)
    (x : Site 4 (doubleIndex n)) (y c : Site 4 n)
    (hnear : dist ((x,0) : Link 4 (doubleIndex n)) (doubleSite y,0)≤M) :
    plateauWindow n P B (y-c)≤
      plateauWindow (doubleIndex n) (2*P+B/2+M) ((3/2)*B) (x-doubleSite c) := by
  apply plateauWindow_scale_lower hB (x-doubleSite c) (y-c)
  rw [doubleSite_sub',site_dist_sub]
  exact hnear

lemma plateauWindow_scale_upper_centered {n : ℕ} {P B M : ℝ} (hB : 0<B) (hM : 0≤M)
    (x : Site 4 (doubleIndex n)) (y c : Site 4 n)
    (hnear : dist ((x,0) : Link 4 (doubleIndex n)) (doubleSite y,0)≤M) :
    plateauWindow (doubleIndex n) (2*P+B/2+M) ((3/2)*B) (x-doubleSite c)≤
      (4/3:ℝ)^4*(plateauWindow n P B (y-c)+4*M/B) := by
  apply plateauWindow_scale_upper hB hM (x-doubleSite c) (y-c)
  rw [doubleSite_sub',site_dist_sub]
  exact hnear
lemma plateauRamp_mono_core {P Q B : ℝ} (hPQ : P≤Q) (hB : 0<B) (r : ℝ) :
    plateauRamp P B r≤plateauRamp Q B r := by
  apply unitClamp_mono
  exact div_le_div_of_nonneg_right (by linarith only [hPQ]) hB.le

lemma plateauWindow_mono_core {n : ℕ} {P Q B : ℝ} (hPQ : P≤Q) (hB : 0<B) (x : Site 4 n) :
    plateauWindow n P B x≤plateauWindow n Q B x := by
  exact prod_le_prod₀ (fun _ _=>plateauRamp_nonneg _ _ _) (fun _ _=>plateauRamp_mono_core hPQ hB _)

open StrongCouplingCrossing WilsonDyadicGeometry

lemma sum_sites_exp_dist_le (n : ℕ) (c : Site 4 n) :
    (∑x : Site 4 n,Real.exp (-dist ((c,0) : Link 4 n) (x,0)))≤exponentialVolumeBound 4 1 := by
  have hp (x : Site 4 n) : Real.exp (-dist ((c,0) : Link 4 n) (x,0))≤
      ∑μ : Fin 4,Real.exp (-dist ((c,0) : Link 4 n) (x,μ)) :=
    single_le_sum (s:=(univ : Finset (Fin 4))) (f:=fun μ=>Real.exp (-dist ((c,0) : Link 4 n) (x,μ)))
      (a:=0) (fun _ _=>(Real.exp_pos _).le) (mem_univ _)
  have h:=sum_le_sum (fun x (_ : x∈(univ : Finset (Site 4 n)))=>hp x)
  have he : (∑x : Site 4 n,∑μ : Fin 4,Real.exp (-dist ((c,0) : Link 4 n) (x,μ)))=
      ∑l : Link 4 n,Real.exp (-dist ((c,0) : Link 4 n) l) :=
    (Fintype.sum_prod_type (fun l : Link 4 n=>Real.exp (-dist ((c,0) : Link 4 n) l))).symm
  rw [he] at h
  have hb:=sum_exp_dist_le (n:=n) (by decide : 0<4) (a:=1) (by norm_num : (0:ℝ)<1) ((c,0) : Link 4 n)
  simp only [neg_mul,one_mul] at hb
  exact h.trans hb

lemma exponentialVolumeBound_four_pos : 0<exponentialVolumeBound 4 1 := by
  have he : Real.exp (-(1/4:ℝ))<1:=Real.exp_lt_one_iff.mpr (by norm_num)
  have hd : 0<1-Real.exp (-(1/4:ℝ)):=sub_pos.mpr he
  unfold exponentialVolumeBound
  norm_num only [Nat.cast_ofNat]
  positivity

/-- A fixed physical stencil has a volume- and depth-independent original-root overlap. -/
theorem scaled_local_weight_sum_le (n j : ℕ) (x : Link 4 (scaleIndex n j))
    (f : Site 4 n → ℝ) (hf1 : ∀c,f c≤1) {R : ℝ}
    (hsupport : ∀c,0<f c → dist x (scaleAnchor j (c,0))≤R*(2:ℝ)^j) :
    (∑c : Site 4 n,f c)≤Real.exp (2*R)*exponentialVolumeBound 4 1 := by
  by_cases hsome : ∃c : Site 4 n,0<f c
  · obtain ⟨c0,hc0⟩:=hsome
    have h0:=hsupport c0 hc0
    have hp (c : Site 4 n) : f c≤Real.exp (2*R)*Real.exp (-dist ((c0,0) : Link 4 n) (c,0)) := by
      by_cases hc : 0<f c
      · have hs:=hsupport c hc
        have hscaled : (2:ℝ)^j*dist ((c0,0) : Link 4 n) (c,0)≤(2:ℝ)^j*(2*R) := by
          rw [←dist_scaleAnchor]
          calc
            _≤dist (scaleAnchor j ((c0,0) : Link 4 n)) x+dist x (scaleAnchor j ((c,0) : Link 4 n)):=dist_triangle _ _ _
            _≤R*(2:ℝ)^j+R*(2:ℝ)^j:=add_le_add (by simpa only [dist_comm] using h0) hs
            _=(2:ℝ)^j*(2*R):=by ring
        have hnear : dist ((c0,0) : Link 4 n) (c,0)≤2*R:=
          (mul_le_mul_iff_right₀ (pow_pos (by norm_num : (0:ℝ)<2) j)).mp hscaled
        have he : 1≤Real.exp (2*R-dist ((c0,0) : Link 4 n) (c,0)):=
          Real.one_le_exp_iff.mpr (sub_nonneg.mpr hnear)
        rw [←Real.exp_add]
        exact (hf1 c).trans (by simpa only [sub_eq_add_neg] using he)
      · exact (le_of_not_gt hc).trans (by positivity)
    calc
      _≤∑c : Site 4 n,Real.exp (2*R)*Real.exp (-dist ((c0,0) : Link 4 n) (c,0)):=sum_le_sum (fun c _=>hp c)
      _=Real.exp (2*R)*(∑c : Site 4 n,Real.exp (-dist ((c0,0) : Link 4 n) (c,0))):=by rw [mul_sum]
      _≤_:=mul_le_mul_of_nonneg_left (sum_sites_exp_dist_le n c0) (Real.exp_pos _).le
  · exact (sum_nonpos (fun c _=>le_of_not_gt (fun hc=>hsome ⟨c,hc⟩))).trans
      (mul_nonneg (Real.exp_pos _).le exponentialVolumeBound_four_pos.le)

end Mettapedia.QuantumTheory.YangMills.WilsonLatticeWindows
