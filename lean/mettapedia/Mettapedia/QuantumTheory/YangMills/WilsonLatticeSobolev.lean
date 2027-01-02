import Mettapedia.QuantumTheory.YangMills.StrongCouplingCrossing
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Algebra.Order.Chebyshev

/-!
# Critical Sobolev estimate on the four-dimensional periodic lattice

For the actual torus of side `L = n + 3`, nonnegative scalar fields satisfy

`sqrt (sum f^4) <= 72 * sum (D f)^2 + 2 / L^2 * sum f^2`.

The constants precede volume and field. The mass term is retained, so
constant and harmonic modes are not removed by a zero-mean assumption.
The proof uses cyclic telescoping and Mathlib's grid-lines inequality on
the finite product counting measure, followed by the cubic chain estimate.
No continuum interpolation or numerical spectral certificate is required.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal NNReal
namespace Mettapedia.QuantumTheory.YangMills.WilsonLatticeSobolev
open StrongCouplingCrossing

lemma sum_range_zmod (n : ℕ) (f : ZMod (n+3) → ℝ) :
    (∑i∈range (n+3),f (i : ZMod (n+3)))=∑x,f x := by
  rw [←Fin.sum_univ_eq_sum_range]
  change (∑x : ZMod (n+3),f (x.val : ZMod (n+3)))=_
  simp only [ZMod.natCast_zmod_val]

lemma cycle_oscillation (n : ℕ) (f : ZMod (n+3) → ℝ) (a b : ZMod (n+3)) :
    |f b-f a|≤∑z : ZMod (n+3),|f (z+1)-f z| := by
  let k := (b-a).val
  have hk : k≤n+3 := (ZMod.val_lt (b-a)).le
  have hab : a+(k : ZMod (n+3))=b := by simp [k]
  have ht : (∑i∈range k,(f (a+((i+1 : ℕ) : ZMod (n+3)))-f (a+(i : ZMod (n+3)))))=f b-f a := by
    have h := sum_range_sub (fun i : ℕ=>f (a+(i : ZMod (n+3)))) k
    simpa only [Nat.cast_zero,add_zero,hab] using h
  calc
    _ = |∑i∈range k,(f (a+((i+1 : ℕ) : ZMod (n+3)))-f (a+(i : ZMod (n+3))))| := by rw [ht]
    _ ≤ ∑i∈range k,|f (a+((i+1 : ℕ) : ZMod (n+3)))-f (a+(i : ZMod (n+3)))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑i∈range (n+3),|f (a+((i+1 : ℕ) : ZMod (n+3)))-f (a+(i : ZMod (n+3)))| :=
      sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun _ _ _=>abs_nonneg _)
    _ = ∑z : ZMod (n+3),|f (z+1)-f z| := by
      simp only [Nat.cast_add,Nat.cast_one,←add_assoc]
      calc
        _=∑z : ZMod (n+3),|f (a+z+1)-f (a+z)| :=
          sum_range_zmod n (fun z : ZMod (n+3)=>|f (a+z+1)-f (a+z)|)
        _=_ := Equiv.sum_comp (Equiv.addLeft a) (fun z : ZMod (n+3)=>|f (z+1)-f z|)

lemma cycle_value_le_average_variation (n : ℕ) (f : ZMod (n+3) → ℝ) (a : ZMod (n+3)) :
    f a≤(∑z : ZMod (n+3),f z)/(n+3:ℝ)+∑z : ZMod (n+3),|f (z+1)-f z| := by
  let D : ℝ := ∑z : ZMod (n+3),|f (z+1)-f z|
  have h (b : ZMod (n+3)) : f a≤f b+D := by
    have hh := (le_abs_self (f a-f b)).trans (cycle_oscillation n f b a)
    dsimp only [D]
    linarith only [hh]
  have hs := sum_le_sum (fun b (_ : b∈(univ : Finset (ZMod (n+3))))=>h b)
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_add_distrib] at hs
  have hL : (0:ℝ)<n+3 := by positivity
  have hd : f a-D≤(∑z : ZMod (n+3),f z)/(n+3:ℝ) := by
    apply (le_div_iff₀ hL).mpr
    norm_num only [Nat.cast_add,Nat.cast_ofNat] at hs
    nlinarith only [hs]
  linarith only [hd]

lemma count_pi (n : ℕ) :
    Measure.pi (fun _ : Fin 4 => (Measure.count : Measure (ZMod (n+3))))=
      (Measure.count : Measure (Site 4 n)) := by
  apply Measure.ext_of_singleton
  intro x
  simp only [Measure.pi_singleton,Measure.count_singleton,prod_const_one]

theorem grid_lines_ennreal (n : ℕ) (H : Site 4 n → ℝ≥0∞) :
    (∑x : Site 4 n,∏μ : Fin 4,(∑t : ZMod (n+3),H (Function.update x μ t))^(1/3:ℝ))≤
      (∑x : Site 4 n,H x)^(4/3:ℝ) := by
  have hp : (4:ℝ).HolderConjugate (4/3) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := MeasureTheory.lintegral_prod_lintegral_pow_le
    (fun _ : Fin 4=>(Measure.count : Measure (ZMod (n+3))))
    (p:=4/3) (by simpa using hp) (measurable_of_finite H)
  norm_num only [count_pi,lintegral_count,tsum_fintype,Fintype.card_fin,Nat.cast_ofNat] at h
  norm_num at h ⊢
  exact h

theorem grid_lines_nnreal (n : ℕ) (H : Site 4 n → ℝ≥0) :
    (∑x : Site 4 n,∏μ : Fin 4,(∑t : ZMod (n+3),H (Function.update x μ t))^(1/3:ℝ))≤
      (∑x : Site 4 n,H x)^(4/3:ℝ) := by
  have h := grid_lines_ennreal n (fun x=>(H x : ℝ≥0∞))
  apply ENNReal.coe_le_coe.mp
  simpa only [ENNReal.ofNNReal_finsetSum,ENNReal.ofNNReal_finsetProd,
    ENNReal.coe_rpow_of_nonneg _ (by norm_num : (0:ℝ)≤1/3),
    ENNReal.coe_rpow_of_nonneg _ (by norm_num : (0:ℝ)≤4/3)] using h

theorem grid_lines_real (n : ℕ) (H : Site 4 n → ℝ) (hH : ∀x,0≤H x) :
    (∑x : Site 4 n,∏μ : Fin 4,(∑t : ZMod (n+3),H (Function.update x μ t))^(1/3:ℝ))≤
      (∑x : Site 4 n,H x)^(4/3:ℝ) := by
  let HH : Site 4 n → ℝ≥0 := fun x=>⟨H x,hH x⟩
  have h := grid_lines_nnreal n HH
  have hh : (∑x : Site 4 n,∏μ : Fin 4,((∑t : ZMod (n+3),HH (Function.update x μ t)):ℝ)^(1/3:ℝ))≤
      ((∑x : Site 4 n,HH x):ℝ)^(4/3:ℝ) := by exact_mod_cast h
  dsimp only [HH] at hh
  change (∑x : Site 4 n,∏μ : Fin 4,(∑t : ZMod (n+3),H (Function.update x μ t))^(1/3:ℝ))≤
      (∑x : Site 4 n,H x)^(4/3:ℝ) at hh
  exact hh

def difference {n : ℕ} (f : Site 4 n → ℝ) (μ : Fin 4) (x : Site 4 n) : ℝ :=
  f (x+step μ)-f x

def lineMajorant {n : ℕ} (f : Site 4 n → ℝ) (x : Site 4 n) : ℝ :=
  f x/(n+3:ℝ)+∑ν : Fin 4,|difference f ν x|

lemma update_add_step (n : ℕ) (x : Site 4 n) (μ : Fin 4) (t : ZMod (n+3)) :
    Function.update x μ t+step μ=Function.update x μ (t+1) := by
  funext ν
  by_cases h : ν=μ
  · subst ν;simp [step]
  · simp [step,h]

lemma value_le_line_majorant {n : ℕ} (f : Site 4 n → ℝ) (x : Site 4 n) (μ : Fin 4) :
    f x≤∑t : ZMod (n+3),lineMajorant f (Function.update x μ t) := by
  have h := cycle_value_le_average_variation n (fun t=>f (Function.update x μ t)) (x μ)
  simp only [Function.update_eq_self] at h
  have hp (t : ZMod (n+3)) :
      f (Function.update x μ t)/(n+3:ℝ)+|difference f μ (Function.update x μ t)|≤
        lineMajorant f (Function.update x μ t) := by
    unfold lineMajorant
    have hh := single_le_sum (f:=fun ν : Fin 4=>|difference f ν (Function.update x μ t)|)
      (fun _ _=>abs_nonneg _) (mem_univ μ)
    linarith only [hh]
  have hs := sum_le_sum (fun t (_ : t∈(univ : Finset (ZMod (n+3))))=>hp t)
  simp only [sum_add_distrib,←sum_div,difference,update_add_step] at hs
  exact h.trans hs

lemma lineMajorant_nonneg {n : ℕ} {f : Site 4 n → ℝ} (hf : ∀x,0≤f x) (x : Site 4 n) :
    0≤lineMajorant f x := by
  exact add_nonneg (div_nonneg (hf x) (by positivity)) (sum_nonneg (fun _ _=>abs_nonneg _))

theorem sobolev_one {n : ℕ} (f : Site 4 n → ℝ) (hf : ∀x,0≤f x) :
    (∑x : Site 4 n,(f x)^(4/3:ℝ))≤(∑x : Site 4 n,lineMajorant f x)^(4/3:ℝ) := by
  have hp (x : Site 4 n) :
      (f x)^(4/3:ℝ)≤∏μ : Fin 4,(∑t : ZMod (n+3),lineMajorant f (Function.update x μ t))^(1/3:ℝ) := by
    calc
      _=((f x)^(1/3:ℝ))^4 := by
        convert! Real.rpow_mul_natCast (hf x) (1/3) 4 using 1 <;> norm_num
      _=∏_μ : Fin 4,(f x)^(1/3:ℝ) := by simp only [prod_const,card_univ,Fintype.card_fin]
      _≤_ := by
        apply prod_le_prod₀
        · intro μ _;exact Real.rpow_nonneg (hf x) _
        · intro μ _
          exact Real.rpow_le_rpow (hf x) (value_le_line_majorant f x μ) (by norm_num : (0:ℝ)≤1/3)
  exact (sum_le_sum (fun x _=>hp x)).trans (grid_lines_real n (lineMajorant f) (lineMajorant_nonneg hf))

theorem sobolev_cube {n : ℕ} (f : Site 4 n → ℝ) (hf : ∀x,0≤f x) :
    (∑x : Site 4 n,(f x)^4)^(3/4:ℝ)≤∑x : Site 4 n,lineMajorant (fun y=>(f y)^3) x := by
  let g : Site 4 n → ℝ := fun x=>(f x)^3
  have hg : ∀x,0≤g x := fun x=>pow_nonneg (hf x) _
  have h := sobolev_one g hg
  have he (x : Site 4 n) : (g x)^(4/3:ℝ)=(f x)^4 := by
    dsimp only [g]
    rw [←Real.rpow_natCast_mul (hf x) 3 (4/3)]
    norm_num [Real.rpow_natCast]
  simp only [he] at h
  have hsum : 0≤∑x : Site 4 n,lineMajorant g x := sum_nonneg (fun x _=>lineMajorant_nonneg hg x)
  have hh := Real.rpow_le_rpow (sum_nonneg (fun x _=>by positivity : ∀x∈(univ : Finset (Site 4 n)),0≤(f x)^4))
    h (by norm_num : (0:ℝ)≤3/4)
  rw [←Real.rpow_mul hsum] at hh
  norm_num only [show (4/3:ℝ)*(3/4)=1 from by norm_num,Real.rpow_one] at hh
  exact hh

def mass {n : ℕ} (f : Site 4 n → ℝ) : ℝ := ∑x,(f x)^2
def fourth {n : ℕ} (f : Site 4 n → ℝ) : ℝ := ∑x,(f x)^4
def directionEnergy {n : ℕ} (f : Site 4 n → ℝ) (μ : Fin 4) : ℝ :=
  ∑x,(difference f μ x)^2
def gradientEnergy {n : ℕ} (f : Site 4 n → ℝ) : ℝ := ∑μ : Fin 4,directionEnergy f μ

lemma directionEnergy_nonneg {n : ℕ} (f : Site 4 n → ℝ) (μ : Fin 4) :
    0≤directionEnergy f μ := sum_nonneg (fun _ _=>sq_nonneg _)

lemma fourth_nonneg {n : ℕ} (f : Site 4 n → ℝ) : 0≤fourth f :=
  sum_nonneg (fun _ _=>by positivity)

lemma mass_nonneg {n : ℕ} (f : Site 4 n → ℝ) : 0≤mass f :=
  sum_nonneg (fun _ _=>sq_nonneg _)

lemma gradientEnergy_nonneg {n : ℕ} (f : Site 4 n → ℝ) : 0≤gradientEnergy f :=
  sum_nonneg (fun μ _=>directionEnergy_nonneg f μ)

lemma cube_sum_le {n : ℕ} (f : Site 4 n → ℝ) :
    (∑x : Site 4 n,(f x)^3)≤Real.sqrt (fourth f)*Real.sqrt (mass f) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (Site 4 n)) (fun x=>(f x)^2) f
  calc
    _=∑x : Site 4 n,(f x)^2*f x := sum_congr rfl (fun x _=>by ring)
    _≤_ := by simpa only [←pow_mul,fourth,mass] using h

lemma cube_difference_le {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    |a^3-b^3|≤(3/2:ℝ)*(a^2+b^2)*|a-b| := by
  have he : a^3-b^3=(a-b)*(a^2+a*b+b^2) := by ring
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0≤a^2+a*b+b^2)]
  have h : a^2+a*b+b^2≤(3/2:ℝ)*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
  have hh := mul_le_mul_of_nonneg_left h (abs_nonneg (a-b))
  nlinarith only [hh]

lemma sum_shift_fourth {n : ℕ} (f : Site 4 n → ℝ) (μ : Fin 4) :
    (∑x : Site 4 n,(f (x+step μ))^4)=fourth f :=
  Equiv.sum_comp (Equiv.addRight (step μ)) (fun x : Site 4 n=>(f x)^4)

lemma neighbor_square_sum_le {n : ℕ} (f : Site 4 n → ℝ) (μ : Fin 4) :
    (∑x : Site 4 n,((f (x+step μ))^2+(f x)^2)^2)≤4*fourth f := by
  have hp (a b : ℝ) : (a^2+b^2)^2≤2*a^4+2*b^4 := by nlinarith [sq_nonneg (a^2-b^2)]
  have h := sum_le_sum (fun x (_ : x∈(univ : Finset (Site 4 n)))=>hp (f (x+step μ)) (f x))
  simp only [sum_add_distrib,←mul_sum,sum_shift_fourth,fourth] at h
  unfold fourth
  linarith only [h]

lemma cube_variation_direction_le {n : ℕ} (f : Site 4 n → ℝ) (hf : ∀x,0≤f x) (μ : Fin 4) :
    (∑x : Site 4 n,|difference (fun y=>(f y)^3) μ x|)≤
      3*Real.sqrt (fourth f)*Real.sqrt (directionEnergy f μ) := by
  let w : Site 4 n → ℝ := fun x=>(f (x+step μ))^2+(f x)^2
  have hpoint (x : Site 4 n) : |difference (fun y=>(f y)^3) μ x|≤
      (3/2:ℝ)*w x*|difference f μ x| := cube_difference_le (hf _) (hf _)
  have h := sum_le_sum (fun x (_ : x∈(univ : Finset (Site 4 n)))=>hpoint x)
  have hc := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (Site 4 n)) w (fun x=>|difference f μ x|)
  simp only [sq_abs] at hc
  have hw : Real.sqrt (∑x : Site 4 n,(w x)^2)≤2*Real.sqrt (fourth f) := by
    have hh := Real.sqrt_le_sqrt (neighbor_square_sum_le f μ)
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4)] at hh
    norm_num at hh
    exact hh
  calc
    _≤(3/2:ℝ)*∑x : Site 4 n,w x*|difference f μ x| := by simpa only [←mul_sum,mul_assoc] using h
    _≤(3/2:ℝ)*(Real.sqrt (∑x : Site 4 n,(w x)^2)*Real.sqrt (directionEnergy f μ)) :=
      mul_le_mul_of_nonneg_left hc (by norm_num)
    _≤(3/2:ℝ)*((2*Real.sqrt (fourth f))*Real.sqrt (directionEnergy f μ)) := by gcongr
    _=_ := by ring

lemma sum_direction_roots_le {n : ℕ} (f : Site 4 n → ℝ) :
    (∑μ : Fin 4,Real.sqrt (directionEnergy f μ))≤2*Real.sqrt (gradientEnergy f) := by
  have h := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun μ : Fin 4=>Real.sqrt (directionEnergy f μ))
  norm_num only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at h
  simp_rw [Real.sq_sqrt (directionEnergy_nonneg f _)] at h
  apply (sq_le_sq₀ (sum_nonneg (fun _ _=>Real.sqrt_nonneg _)) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (gradientEnergy_nonneg f)]
  simpa only [gradientEnergy,show (2:ℝ)^2=4 from by norm_num] using h

lemma cube_variation_le {n : ℕ} (f : Site 4 n → ℝ) (hf : ∀x,0≤f x) :
    (∑μ : Fin 4,∑x : Site 4 n,|difference (fun y=>(f y)^3) μ x|)≤
      6*Real.sqrt (fourth f)*Real.sqrt (gradientEnergy f) := by
  have h := sum_le_sum (fun μ (_ : μ∈(univ : Finset (Fin 4)))=>cube_variation_direction_le f hf μ)
  rw [←mul_sum] at h
  have hh := mul_le_mul_of_nonneg_left (sum_direction_roots_le f) (by positivity : 0≤3*Real.sqrt (fourth f))
  nlinarith only [h,hh]

lemma sum_lineMajorant_cube_le {n : ℕ} (f : Site 4 n → ℝ) (hf : ∀x,0≤f x) :
    (∑x : Site 4 n,lineMajorant (fun y=>(f y)^3) x)≤
      Real.sqrt (fourth f)*(Real.sqrt (mass f)/(n+3:ℝ)+6*Real.sqrt (gradientEnergy f)) := by
  have h0 := div_le_div_of_nonneg_right (cube_sum_le f) (by positivity : (0:ℝ)≤n+3)
  have h1 := cube_variation_le f hf
  simp only [lineMajorant,sum_add_distrib,←sum_div]
  rw [sum_comm (s:=univ) (t:=(univ : Finset (Fin 4)))]
  calc
    _≤(Real.sqrt (fourth f)*Real.sqrt (mass f))/(n+3:ℝ)+
        6*Real.sqrt (fourth f)*Real.sqrt (gradientEnergy f) := add_le_add h0 h1
    _=_ := by ring

/-- Explicit critical four-dimensional estimate, with its periodic mass term. -/
theorem critical_sobolev {n : ℕ} (f : Site 4 n → ℝ) (hf : ∀x,0≤f x) :
    Real.sqrt (fourth f)≤72*gradientEnergy f+2*mass f/(n+3:ℝ)^2 := by
  let Q := fourth f
  let A := Real.sqrt (mass f)/(n+3:ℝ)+6*Real.sqrt (gradientEnergy f)
  have hQ : 0≤Q := fourth_nonneg f
  by_cases hzero : Q=0
  · change Real.sqrt Q≤_
    rw [hzero,Real.sqrt_zero]
    exact add_nonneg (mul_nonneg (by norm_num) (gradientEnergy_nonneg f))
      (div_nonneg (mul_nonneg (by norm_num) (mass_nonneg f)) (sq_nonneg _))
  have hpos : 0<Q := lt_of_le_of_ne hQ (Ne.symm hzero)
  have hA : 0≤A := by dsimp only [A];positivity
  have h := (sobolev_cube f hf).trans (sum_lineMajorant_cube_le f hf)
  change Q^(3/4:ℝ)≤Real.sqrt Q*A at h
  have he : Q^(3/4:ℝ)=Real.sqrt Q*Q^(1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add hpos]
    congr 1
    norm_num
  rw [he] at h
  have hquarter : Q^(1/4:ℝ)≤A := le_of_mul_le_mul_left h (Real.sqrt_pos.mpr hpos)
  have heq : (Q^(1/4:ℝ))^2=Real.sqrt Q := by
    rw [←Real.rpow_mul_natCast hQ (1/4) 2,Real.sqrt_eq_rpow]
    congr 1
    norm_num
  have hs := (sq_le_sq₀ (Real.rpow_nonneg hQ _) hA).mpr hquarter
  have hfrac : (Real.sqrt (mass f)/(n+3:ℝ))^2=mass f/(n+3:ℝ)^2 := by
    rw [div_pow,Real.sq_sqrt (mass_nonneg f)]
  have hAsq : A^2≤2*mass f/(n+3:ℝ)^2+72*gradientEnergy f := by
    calc
      _≤2*(Real.sqrt (mass f)/(n+3:ℝ))^2+72*gradientEnergy f := by
        dsimp only [A]
        nlinarith only [Real.sq_sqrt (gradientEnergy_nonneg f),
          sq_nonneg (Real.sqrt (mass f)/(n+3:ℝ)-6*Real.sqrt (gradientEnergy f))]
      _=_ := by rw [hfrac];ring
  rw [heq] at hs
  linarith only [hs,hAsq]

end Mettapedia.QuantumTheory.YangMills.WilsonLatticeSobolev
