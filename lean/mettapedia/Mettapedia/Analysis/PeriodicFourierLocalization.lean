import Mettapedia.Analysis.FiniteFourierLocalization
import Mettapedia.Analysis.PeriodicQuadrature
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Localization of continuous periodic Fourier coefficients

Uniform sampled coefficient bounds pass to the continuous torus through
Riemann sums. All integer modes, including zero, are covered with the same
analytic rate. Quotient descent and coordinate Lipschitz estimates provide
a continuous torus function from phase-invariant real-coordinate data.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Filter MeasureTheory BoxIntegral
open scoped Classical Topology ContDiff
namespace Mettapedia.Analysis.PeriodicFourierLocalization
open FiniteFourierLocalization
open UnitAddTorus
attribute [local instance high] instMeasureSpaceUnitAddCircle
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


variable {ι : Type*} [Fintype ι]

def modeEquiv (n : ℕ) : PeriodicQuadrature.Mode ι n ≃ (ι → ZMod (n+3)) where
  toFun p i:=(p.val i:ZMod (n+3))
  invFun p:=⟨fun i=>(p i).val,(PeriodicQuadrature.mem_mode_iff n _).mpr (fun i=>by
    constructor
    · exact_mod_cast (Nat.zero_le (p i).val)
    · have h:=(p i).val_lt;omega)⟩
  left_inv p:=by
    apply Subtype.ext
    funext i
    have hp:=(PeriodicQuadrature.mem_mode_iff n _).mp p.property i
    change ((p.val i:ZMod (n+3)).val:ℤ)=p.val i
    rw [ZMod.val_intCast,Int.emod_eq_of_lt hp.1 (by omega)]
  right_inv p:=by
    funext i
    simp

lemma character_int (N : ℕ) [NeZero N] (k : ℤ) (p : ZMod N) :
    complexCharacter N (k:ZMod N) p=
      Complex.exp ((2*Real.pi*(k:ℝ)*(p.val:ℝ)/(N:ℝ):ℝ)*Complex.I) := by
  change ((AddChar.zmod N (k:ZMod N)) p:ℂ)=_
  rw [show p=(p.val:ℤ) from by simp,AddChar.zmod_intCast]
  simp only [Circle.coe_exp,Int.cast_natCast,ZMod.natCast_zmod_val]
  congr 2
  push_cast
  ring

lemma fourier_grid (n : ℕ) (k : ℤ) (p : ZMod (n+3)) :
    fourier k (((p.val:ℝ)/(n+3:ℝ):ℝ):UnitAddCircle)=
      complexCharacter (n+3) (k:ZMod (n+3)) p := by
  rw [character_int,fourier_coe_apply]
  congr 1
  push_cast
  field_simp

lemma gridSum_periodic (n : ℕ) (f : C(UnitAddTorus ι,ℂ)) :
    PeriodicQuadrature.gridSum n (fun x : ι → ℝ=>f (fun i=>(x i:UnitAddCircle)))=
      ((1:ℝ)/(n+3:ℝ)^Fintype.card ι) •
        ∑ p : ι → ZMod (n+3),f (fun i=>((((p i).val:ℝ)+1)/(n+3:ℝ):UnitAddCircle)) := by
  rw [PeriodicQuadrature.gridSum_eq]
  congr 1
  rw [←(modeEquiv (ι:=ι) n).sum_comp]
  apply sum_congr rfl
  intro p _
  congr 1
  funext i
  simp only [unitPartition.tag_apply,modeEquiv,Equiv.coe_fn_mk]
  have hp:=(PeriodicQuadrature.mem_mode_iff n _).mp p.property i
  have hv : ((p.val i:ZMod (n+3)).val:ℤ)=p.val i := by
    rw [ZMod.val_intCast,Int.emod_eq_of_lt hp.1 (by omega)]
  have hr : ((p.val i:ZMod (n+3)).val:ℝ)=(p.val i:ℝ) := by exact_mod_cast hv
  push_cast
  rw [hr]


lemma circle_grid_succ (n : ℕ) (p : ZMod (n+3)) :
    ((((p.val:ℝ)+1)/(n+3:ℝ):ℝ):UnitAddCircle)=
      (((p+1).val:ℝ)/(n+3:ℝ):UnitAddCircle) := by
  have hv : (p+1).val=(p.val+1)%(n+3) := by
    rw [ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.add_mod_mod]
  have hp:=p.val_lt
  by_cases he : p.val+1=n+3
  · rw [hv,he,Nat.mod_self,Nat.cast_zero,zero_div]
    have hr : (p.val:ℝ)+1=(n+3:ℝ) := by exact_mod_cast he
    rw [hr,div_self (by positivity : (n+3:ℝ)≠0)]
    exact (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨1,by simp⟩
  · rw [hv,Nat.mod_eq_of_lt (by omega),Nat.cast_add,Nat.cast_one]

lemma gridSum_left (n : ℕ) (f : C(UnitAddTorus ι,ℂ)) :
    PeriodicQuadrature.gridSum n (fun x : ι → ℝ=>f (fun i=>(x i:UnitAddCircle)))=
      ((1:ℝ)/(n+3:ℝ)^Fintype.card ι) •
        ∑ p : ι → ZMod (n+3),f (fun i=>(((p i).val:ℝ)/(n+3:ℝ):UnitAddCircle)) := by
  rw [gridSum_periodic]
  simp_rw [circle_grid_succ]
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight (1 : ι → ZMod (n+3))) _ _ (fun _=>rfl)

def realLift (f : C(UnitAddTorus ι,ℂ)) (p : ι → ℝ) : ℂ :=
  f (fun i=>(p i/(2*Real.pi):UnitAddCircle))

def gridCoefficient (n : ℕ) (f : C(UnitAddTorus ι,ℂ)) (k : ι → ℤ) : ℂ :=
  PeriodicQuadrature.gridSum n (fun x : ι → ℝ=>mFourier (-k) (fun i=>(x i:UnitAddCircle))*
    f (fun i=>(x i:UnitAddCircle)))

lemma gridCoefficient_eq_multi (n d : ℕ) (f : C(UnitAddTorus (Fin (d+1)),ℂ))
    (k : Fin (d+1) → ℤ) :
    gridCoefficient n f k=multiCoefficient (2*Real.pi) (n+3) d
      (fun i=>(k i:ZMod (n+3))) (realLift f) 0 := by
  have h :=gridSum_left n ((mFourier (-k))*f)
  simp only [gridCoefficient,ContinuousMap.mul_apply] at *
  rw [h]
  simp only [multiCoefficient,Fintype.card_fin,Complex.real_smul]
  have hc : (((1:ℝ)/(n+3:ℝ)^(d+1):ℝ):ℂ)=((n+3:ℂ)^(d+1))⁻¹ := by
    push_cast
    simp only [one_div]
  rw [hc]
  simp only [Nat.cast_add,Nat.cast_ofNat]
  apply congrArg (fun z : ℂ => ((n+3:ℂ)^(d+1))⁻¹ * z)
  refine Finset.sum_congr (by ext x;simp) ?_
  intro p _
  have hp : realLift f (fun μ=>(0 : Fin (d+1)→ℝ) μ+mesh (2*Real.pi) (n+3)*((p μ).val:ℝ))=
      f (fun i=>(((p i).val:ℝ)/(n+3:ℝ):UnitAddCircle)) := by
    unfold realLift
    congr 1
    funext i
    congr 1
    simp only [Pi.zero_apply,zero_add,mesh]
    field_simp
    push_cast
    ring
  rw [hp,mFourier_neg]
  unfold mFourier
  simp only [ContinuousMap.coe_mk,map_prod,fourier_grid,Complex.star_def]

lemma tendsto_gridCoefficient (f : C(UnitAddTorus ι,ℂ)) (k : ι → ℤ) :
    Tendsto (fun n=>gridCoefficient n f k) atTop (𝓝 (mFourierCoeff f k)) := by
  have hq : Continuous (fun x : ι → ℝ=>fun i=>(x i:UnitAddCircle)) := by fun_prop
  have hn (x : ι → ℝ) :
      ‖mFourier (-k) (fun i=>(x i:UnitAddCircle))*f (fun i=>(x i:UnitAddCircle))‖≤‖f‖ := by
    rw [norm_mul]
    have hh := (mFourier (-k)).norm_coe_le_norm (fun i=>(x i:UnitAddCircle))
    rw [mFourier_norm] at hh
    exact (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans (by simpa using f.norm_coe_le_norm _)
  have hi := PeriodicQuadrature.tendsto_gridSum ⟨‖f‖,fun x _=>hn x⟩
    (ae_of_all _ (fun x=>(((mFourier (-k)).continuous.comp hq).mul (f.continuous.comp hq)).continuousAt))
  have he : (∫x in (PeriodicQuadrature.unitBox ι : Set (ι → ℝ)),
      mFourier (-k) (fun i=>(x i:UnitAddCircle))*f (fun i=>(x i:UnitAddCircle)))=mFourierCoeff f k := by
    rw [mFourierCoeff_eq_integral _ _ (fun _=>0)]
    have hs : (PeriodicQuadrature.unitBox ι : Set (ι → ℝ))={x | ∀i,x i∈Set.Ioc 0 (0+1)} := by
      ext x
      simp [PeriodicQuadrature.unitBox,BoxIntegral.Box.mem_def]
    rw [hs]
    rfl
  exact he ▸ hi


lemma natAbs_valMinAbs_intCast (N : ℕ) [NeZero N] (k : ℤ) (h : 2*k.natAbs<N) :
    (k:ZMod N).valMinAbs.natAbs=k.natAbs := by
  have hm : k.natAbs≤N/2 := by omega
  rcases k.natAbs_eq with he|he
  · conv_lhs=>rw [he]
    rw [Int.cast_natCast,ZMod.valMinAbs_natCast_of_le_half hm]
    rfl
  · conv_lhs=>rw [he]
    rw [Int.cast_neg,Int.cast_natCast,ZMod.natAbs_valMinAbs_neg,ZMod.valMinAbs_natCast_of_le_half hm]
    rfl

lemma eventually_natAbs_valMinAbs (k : ℤ) :
    ∀ᶠ n : ℕ in atTop,(k:ZMod (n+3)).valMinAbs.natAbs=k.natAbs := by
  filter_upwards [eventually_ge_atTop (2*k.natAbs)] with n hn
  exact natAbs_valMinAbs_intCast (n+3) k (by omega)

theorem norm_mFourierCoeff_exp_decay (d : ℕ) (f : C(UnitAddTorus (Fin (d+1)),ℂ))
    (k : Fin (d+1) → ℤ) (ν : Fin (d+1)) {R B : ℝ} (hR : 0<R)
    (hf : ∀b : Fin d → ℝ,ContDiff ℝ ∞ (fun x : ℝ=>realLift f (ν.insertNth x b)))
    (hp : ∀b : Fin d → ℝ,Function.Periodic (fun x : ℝ=>realLift f (ν.insertNth x b)) (2*Real.pi))
    (hb : ∀b : Fin d → ℝ,∀q : ℕ,∀x : ℝ,
      ‖iteratedDeriv q (fun y : ℝ=>realLift f (ν.insertNth y b)) x‖≤(q.factorial:ℝ)*B/(R/2)^q) :
    ‖mFourierCoeff f k‖≤2*B*Real.exp (-(R/(2*Real.pi))*(k ν).natAbs) := by
  apply le_of_tendsto (tendsto_gridCoefficient f k).norm
  filter_upwards [eventually_natAbs_valMinAbs (k ν)] with n hn
  rw [gridCoefficient_eq_multi n d f k]
  have hh := multiCoefficient_zmod_exp_decay (n+3) d (fun i=>(k i:ZMod (n+3)))
    (realLift f) 0 ν hR hf hp hb
  rw [hn] at hh
  exact hh

end Mettapedia.Analysis.PeriodicFourierLocalization

namespace Mettapedia.Analysis.PeriodicFourierLocalization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma norm_sub_of_coordinate_lipschitz (f : (ι → ℝ) → ℂ) {C : ℝ} (_hC : 0≤C)
    (h : ∀(p : ι → ℝ) (i : ι) (s t : ℝ),
      ‖f (Function.update p i s)-f (Function.update p i t)‖≤C*|s-t|)
    (p q : ι → ℝ) : ‖f q-f p‖≤C*∑i,|q i-p i| := by
  let mix (s : Finset ι) : ι → ℝ:=s.piecewise q p
  have hh (s : Finset ι) : ‖f (mix s)-f p‖≤C*∑i∈s,|q i-p i| := by
    induction s using Finset.induction_on with
    | empty=>simp [mix]
    | @insert i s hi ih=>
      have he : mix (insert i s)=Function.update (mix s) i (q i) := by
        funext k
        by_cases hk : k=i
        · subst k;simp [mix,hi]
        · simp [mix,hk]
      have hf : Function.update (mix s) i (p i)=mix s := by
        apply Function.update_eq_self_iff.mpr
        simp [mix,hi]
      have hc:=h (mix s) i (q i) (p i)
      rw [hf,←he] at hc
      calc
        _≤‖f (mix (insert i s))-f (mix s)‖+‖f (mix s)-f p‖:=norm_sub_le_norm_sub_add_norm_sub _ _ _
        _≤C*|q i-p i|+C*∑k∈s,|q k-p k|:=add_le_add hc ih
        _=_:=by rw [sum_insert hi];ring
  simpa only [mix,Finset.piecewise_univ] using hh univ

lemma continuous_of_coordinate_lipschitz (f : (ι → ℝ) → ℂ) {C : ℝ} (hC : 0≤C)
    (h : ∀(p : ι → ℝ) (i : ι) (s t : ℝ),
      ‖f (Function.update p i s)-f (Function.update p i t)‖≤C*|s-t|) : Continuous f := by
  have hc : 0≤C*(Fintype.card ι:ℝ) :=by positivity
  have hl : LipschitzWith (Real.toNNReal (C*(Fintype.card ι:ℝ))) f := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    have hh:=norm_sub_of_coordinate_lipschitz f hC h q p
    have hs : (∑i,|p i-q i|)≤(Fintype.card ι:ℝ)*‖p-q‖ := by
      calc
        _≤∑_ : ι,‖p-q‖ :=sum_le_sum (fun i _=>by
          simpa only [←Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (p-q) i)
        _=_:=by simp
    have hl : ‖f p-f q‖≤(C*(Fintype.card ι:ℝ))*‖p-q‖ :=
      hh.trans (by nlinarith only [mul_le_mul_of_nonneg_left hs hC])
    simpa only [dist_eq_norm,Real.coe_toNNReal _ hc] using hl
  exact hl.continuous

def torusQuotient (p : ι → ℝ) : UnitAddTorus ι :=fun i=>(p i:UnitAddCircle)

omit [Fintype ι] [DecidableEq ι] in
lemma isOpenQuotientMap_torusQuotient : IsOpenQuotientMap (torusQuotient (ι:=ι)) :=
  IsOpenQuotientMap.piMap (fun _=>QuotientAddGroup.isOpenQuotientMap_mk)

def torusDescend (F : (ι → ℝ) → ℂ) (hc : Continuous F)
    (hf : ∀p q,torusQuotient p=torusQuotient q → F p=F q) : C(UnitAddTorus ι,ℂ) where
  toFun x:=F (Function.surjInv isOpenQuotientMap_torusQuotient.surjective x)
  continuous_toFun:=by
    apply isOpenQuotientMap_torusQuotient.isQuotientMap.continuous_iff.mpr
    have he : (fun p : ι → ℝ=>F (Function.surjInv isOpenQuotientMap_torusQuotient.surjective (torusQuotient p)))=F := by
      funext p
      exact hf _ _ (Function.surjInv_eq _ _)
    change Continuous (fun p : ι → ℝ=>F (Function.surjInv isOpenQuotientMap_torusQuotient.surjective (torusQuotient p)))
    rw [he]
    exact hc

omit [Fintype ι] [DecidableEq ι] in
lemma torusDescend_coe (F : (ι → ℝ) → ℂ) (hc : Continuous F)
    (hf : ∀p q,torusQuotient p=torusQuotient q → F p=F q) (p : ι → ℝ) :
    torusDescend F hc hf (torusQuotient p)=F p :=
  hf _ _ (Function.surjInv_eq _ _)

end Mettapedia.Analysis.PeriodicFourierLocalization
