import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLaplace
import Mettapedia.QuantumTheory.YangMills.SU2WilsonQuarticModes

/-!
# Nonlinear homogeneous histories for the averaged Wilson block

The actual sixteen ordered common-endpoint path means are computed exactly
on spatially constant SU(2) fields. A shared conjugation average controls
quaternion commutator areas, including the quartic interactions invisible
to the linear Maxwell curl.

For a history of depth `J`, finest link potentials at most `4⁻ᴶ / 32`
produce an actual aligned history with zero leading soft penalty and
`(19/24) * S_finest ≤ S_coarse ≤ S_finest`. Both energy constants are
independent of volume and depth. The explicit noncommuting color family
retains coarse action at least `19 * card(Site 4 n) / 49152`.

These are classical statements for a constructed homogeneous family.
The finite-temperature kernel normalizers remain as in
`SU2WilsonAveragedLaplace.historyCost_bounds`; no lower bound for the
integrated generated density follows by integrating this submanifold.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Quaternion Classical
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHomogeneous
open SU2WilsonBlockPilot SU2WilsonCoordinates

def imDot (p q : ℍ) : ℝ := p.imI*q.imI+p.imJ*q.imJ+p.imK*q.imK

def imNormSq (p : ℍ) : ℝ := p.imI^2+p.imJ^2+p.imK^2

def triple (u p q : ℍ) : ℝ :=
  u.imI*(p.imJ*q.imK-p.imK*q.imJ)-u.imJ*(p.imI*q.imK-p.imK*q.imI)+
    u.imK*(p.imI*q.imJ-p.imJ*q.imI)

def frameAverage (U : SU2) (p : ℍ) : ℍ :=
  (1/2:ℝ) • (p+quaternion U*p*star (quaternion U))

lemma frameAverage_add (U : SU2) (p q : ℍ) :
    frameAverage U (p+q)=frameAverage U p+frameAverage U q := by
  simp only [frameAverage,mul_add,add_mul,smul_add]
  module

lemma frameAverage_pure (U : SU2) {p : ℍ} (hp : p.re=0) : (frameAverage U p).re=0 := by
  simp only [frameAverage,Quaternion.re_smul,Quaternion.re_add,Quaternion.re_mul,
    Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
    Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star,hp,smul_eq_mul]
  ring

lemma star_anticommutator (u : ℍ) {p : ℍ} (hp : p.re=0) :
    star u*p+p*star u=(2:ℝ) • (u.re • p+(imDot u p:ℍ)) := by
  apply Quaternion.ext <;> simp only [Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,
    Quaternion.imK_add,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
    Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star,
    Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul,
    Quaternion.re_coe,Quaternion.imI_coe,Quaternion.imJ_coe,Quaternion.imK_coe,hp,
    imDot,smul_eq_mul] <;> ring

lemma frameAverage_formula (U : SU2) {p : ℍ} (hp : p.re=0) :
    frameAverage U p=quaternion U*((quaternion U).re • p+(imDot (quaternion U) p:ℍ)) := by
  have he : p+quaternion U*p*star (quaternion U)=
      quaternion U*(star (quaternion U)*p+p*star (quaternion U)) := by
    rw [mul_add,←mul_assoc,Quaternion.self_mul_star,normSq_quaternion]
    simp only [Quaternion.coe_one,one_mul,mul_assoc]
  rw [frameAverage,he,star_anticommutator _ hp,mul_smul_comm,smul_smul]
  norm_num

lemma normSq_frameAverage (U : SU2) {p : ℍ} (hp : p.re=0) :
    Quaternion.normSq (frameAverage U p)=
      (quaternion U).re^2*Quaternion.normSq p+(imDot (quaternion U) p)^2 := by
  rw [frameAverage_formula U hp,map_mul,normSq_quaternion,one_mul]
  simp only [Quaternion.normSq_def',Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,
    Quaternion.imK_add,Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul,
    Quaternion.re_coe,Quaternion.imI_coe,Quaternion.imJ_coe,Quaternion.imK_coe,hp,smul_eq_mul]
  ring

lemma normSq_add_pure {p q : ℍ} (hp : p.re=0) (hq : q.re=0) :
    Quaternion.normSq (p+q)=Quaternion.normSq p+Quaternion.normSq q+2*imDot p q := by
  simp only [Quaternion.normSq_def',Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,
    Quaternion.imK_add,hp,hq,imDot]
  ring

lemma imDot_frameAverage (U : SU2) {p q : ℍ} (hp : p.re=0) (hq : q.re=0) :
    imDot (frameAverage U p) (frameAverage U q)=
      (quaternion U).re^2*imDot p q+imDot (quaternion U) p*imDot (quaternion U) q := by
  have hpq : (p+q).re=0 := by simp [hp,hq]
  have h := normSq_frameAverage U hpq
  rw [frameAverage_add,normSq_add_pure (frameAverage_pure U hp) (frameAverage_pure U hq),
    normSq_frameAverage U hp,normSq_frameAverage U hq,normSq_add_pure hp hq] at h
  have hd : imDot (quaternion U) (p+q)=imDot (quaternion U) p+imDot (quaternion U) q := by
    simp only [imDot,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add];ring
  rw [hd] at h
  nlinarith

lemma normSq_commutator_pure {p q : ℍ} (hp : p.re=0) (hq : q.re=0) :
    Quaternion.normSq (p*q-q*p)=4*(Quaternion.normSq p*Quaternion.normSq q-(imDot p q)^2) := by
  simp only [Quaternion.normSq_def',Quaternion.re_sub,Quaternion.imI_sub,Quaternion.imJ_sub,
    Quaternion.imK_sub,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
    hp,hq,imDot]
  ring

lemma gram_identity {p q : ℍ} (u : ℍ) (hp : p.re=0) (hq : q.re=0) :
    imNormSq u*(Quaternion.normSq p*Quaternion.normSq q-(imDot p q)^2)-
      (Quaternion.normSq p*(imDot u q)^2+Quaternion.normSq q*(imDot u p)^2-
        2*imDot p q*imDot u p*imDot u q)=(triple u p q)^2 := by
  simp only [imNormSq,Quaternion.normSq_def',hp,hq,imDot,triple]
  ring

/-- Averaging with one common frame contracts the entire commutator area. -/
theorem frameAverage_commutator (U : SU2) {p q : ℍ} (hp : p.re=0) (hq : q.re=0) :
    Quaternion.normSq (frameAverage U p*frameAverage U q-frameAverage U q*frameAverage U p)≤
      (quaternion U).re^2*Quaternion.normSq (p*q-q*p) := by
  rw [normSq_commutator_pure (frameAverage_pure U hp) (frameAverage_pure U hq),
    normSq_frameAverage U hp,normSq_frameAverage U hq,imDot_frameAverage U hp hq,
    normSq_commutator_pure hp hq]
  have hu : (quaternion U).re^2+imNormSq (quaternion U)=1 := by
    simpa only [Quaternion.normSq_def',imNormSq,add_assoc] using normSq_quaternion U
  have hg := gram_identity (quaternion U) hp hq
  let G := Quaternion.normSq p*Quaternion.normSq q-(imDot p q)^2
  have hmul := congrArg (fun t : ℝ => (quaternion U).re^2*G*t) hu
  have hscaled := congrArg (fun t : ℝ => (quaternion U).re^2*t) hg
  dsimp only [G] at hmul
  nlinarith [mul_nonneg (sq_nonneg (quaternion U).re) (sq_nonneg (triple (quaternion U) p q))]

lemma commutator_im (p q : ℍ) : p.im*q.im-q.im*p.im=p*q-q*p := by
  apply Quaternion.ext <;> simp only [Quaternion.re_sub,Quaternion.imI_sub,Quaternion.imJ_sub,
    Quaternion.imK_sub,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
    Quaternion.re_im,Quaternion.imI_im,Quaternion.imJ_im,Quaternion.imK_im] <;> ring

lemma frameAverage_im (U : SU2) (p : ℍ) : frameAverage U p.im=(frameAverage U p).im := by
  apply Quaternion.ext
  · exact frameAverage_pure U (by simp)
  all_goals (simp only [frameAverage,Quaternion.imI_im,Quaternion.imJ_im,Quaternion.imK_im,
    Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul,
    Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add,
    Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
    Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star,
    Quaternion.re_im,smul_eq_mul]; ring)

theorem frameAverage_commutator_general (U : SU2) (p q : ℍ) :
    Quaternion.normSq (frameAverage U p*frameAverage U q-frameAverage U q*frameAverage U p)≤
      (quaternion U).re^2*Quaternion.normSq (p*q-q*p) := by
  have h := frameAverage_commutator U (p := p.im) (q := q.im) (by simp) (by simp)
  simpa only [frameAverage_im,commutator_im] using h

lemma frameAverage_re (U : SU2) (p : ℍ) : (frameAverage U p).re=p.re := by
  have he : (quaternion U*p*star (quaternion U)).re=Quaternion.normSq (quaternion U)*p.re := by
    simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
      Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star,
      Quaternion.normSq_def']
    ring
  simp only [frameAverage,Quaternion.re_smul,Quaternion.re_add,he,normSq_quaternion,one_mul,smul_eq_mul]
  ring

def frames : List SU2 → ℍ → ℍ
  | [],p => p
  | U::Us,p => frameAverage U (frames Us p)

def scalarBudget (Us : List SU2) : ℝ := (Us.map (fun U => (quaternion U).re^2)).prod

lemma scalar_sq_le_one (U : SU2) : (quaternion U).re^2≤1 := by
  have h := normSq_quaternion U
  rw [Quaternion.normSq_def'] at h
  nlinarith [sq_nonneg (quaternion U).imI,sq_nonneg (quaternion U).imJ,sq_nonneg (quaternion U).imK]

lemma scalarBudget_bounds (Us : List SU2) : 0≤scalarBudget Us ∧ scalarBudget Us≤1 := by
  induction Us with
  | nil => norm_num [scalarBudget]
  | cons U Us ih =>
    simp only [scalarBudget,List.map_cons,List.prod_cons] at *
    exact ⟨mul_nonneg (sq_nonneg _) ih.1,(mul_le_mul (scalar_sq_le_one U) ih.2 ih.1 (by norm_num)).trans_eq (mul_one 1)⟩

lemma frames_re (Us : List SU2) (p : ℍ) : (frames Us p).re=p.re := by
  induction Us with
  | nil => rfl
  | cons U Us ih => rw [frames,frameAverage_re,ih]

lemma frames_im (Us : List SU2) (p : ℍ) : frames Us p.im=(frames Us p).im := by
  induction Us with
  | nil => rfl
  | cons U Us ih => simp only [frames,ih,frameAverage_im]

lemma frames_pure (Us : List SU2) {p : ℍ} (hp : p.re=0) : (frames Us p).re=0 := by
  rw [frames_re,hp]

lemma frames_norm_lower (Us : List SU2) {p : ℍ} (hp : p.re=0) :
    scalarBudget Us*Quaternion.normSq p≤Quaternion.normSq (frames Us p) := by
  induction Us with
  | nil => simp only [scalarBudget,List.map_nil,List.prod_nil,one_mul,frames];exact le_rfl
  | cons U Us ih =>
    rw [frames,normSq_frameAverage U (frames_pure Us hp)]
    have hi := mul_le_mul_of_nonneg_left ih (sq_nonneg (quaternion U).re)
    simp only [scalarBudget,List.map_cons,List.prod_cons] at *
    nlinarith [sq_nonneg (imDot (quaternion U) (frames Us p))]

lemma frames_commutator (Us : List SU2) (p q : ℍ) :
    Quaternion.normSq (frames Us p*frames Us q-frames Us q*frames Us p)≤
      scalarBudget Us*Quaternion.normSq (p*q-q*p) := by
  induction Us with
  | nil => simp only [scalarBudget,List.map_nil,List.prod_nil,one_mul,frames];exact le_rfl
  | cons U Us ih =>
    have h := frameAverage_commutator_general U (frames Us p) (frames Us q)
    have hi := mul_le_mul_of_nonneg_left ih (sq_nonneg (quaternion U).re)
    simpa only [frames,scalarBudget,List.map_cons,List.prod_cons,mul_assoc] using h.trans hi

lemma frames_norm_general_lower (Us : List SU2) (p : ℍ) :
    p.re^2+scalarBudget Us*imNormSq p≤Quaternion.normSq (frames Us p) := by
  have hi := frames_norm_lower Us (p := p.im) (by simp)
  rw [frames_im] at hi
  have hp (q : ℍ) : Quaternion.normSq q=q.re^2+Quaternion.normSq q.im := by
    simp only [Quaternion.normSq_def',Quaternion.re_im,Quaternion.imI_im,Quaternion.imJ_im,Quaternion.imK_im]
    ring
  have hpi : Quaternion.normSq p.im=imNormSq p := by
    simp only [Quaternion.normSq_def',Quaternion.re_im,Quaternion.imI_im,Quaternion.imJ_im,Quaternion.imK_im,imNormSq]
    ring
  rw [hp,frames_re]
  rw [hpi] at hi
  linarith

open Finset StrongCouplingCrossing WilsonDyadicGeometry

def frameList (U : Fin 4 → SU2) : List SU2 := [U 0,U 1,U 2,U 3]

def homogeneousMean (U : Fin 4 → SU2) (μ : Fin 4) : ℍ :=
  frames (frameList U) ((quaternion (U μ))^2)

lemma unit_square_re (U : SU2) : ((quaternion U)^2).re=2*(quaternion U).re^2-1 := by
  have h := normSq_quaternion U
  simp only [Quaternion.normSq_def'] at h
  simp only [pow_two,Quaternion.re_mul]
  nlinarith

lemma unit_square_imNormSq (U : SU2) :
    imNormSq ((quaternion U)^2)=4*(quaternion U).re^2*(1-(quaternion U).re^2) := by
  have h := normSq_quaternion U
  simp only [Quaternion.normSq_def'] at h
  have hi := congrArg (fun x : ℝ => 4*(quaternion U).re^2*x) h
  simp only [imNormSq,pow_two,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
  nlinarith

lemma budget_four_lower (U : Fin 4 → SU2) (hU : ∀ μ,(15/16:ℝ)≤(quaternion (U μ)).re^2) :
    (3/4:ℝ)≤scalarBudget (frameList U) := by
  have hh : (15/16:ℝ)^4≤scalarBudget (frameList U) := by
    simp only [scalarBudget,frameList,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    calc
      (15/16:ℝ)^4=(15/16)*((15/16)*((15/16)*(15/16))) := by ring
      _ ≤ _ := by gcongr <;> exact hU _
  norm_num at hh ⊢
  linarith

lemma homogeneousMean_norm_lower (U : Fin 4 → SU2)
    (hU : ∀ μ,(15/16:ℝ)≤(quaternion (U μ)).re^2) (μ : Fin 4) :
    (quaternion (U μ)).re^2≤Quaternion.normSq (homogeneousMean U μ) := by
  have h := frames_norm_general_lower (frameList U) ((quaternion (U μ))^2)
  rw [unit_square_re,unit_square_imNormSq] at h
  have hs := scalar_sq_le_one (U μ)
  have hp := (scalarBudget_bounds (frameList U)).2
  have hl := budget_four_lower U hU
  have hm : (quaternion (U μ)).re^2*(1-scalarBudget (frameList U))≤1/4 := by
    have hb := mul_le_mul hs (show 1-scalarBudget (frameList U)≤(1/4:ℝ) by linarith)
      (sub_nonneg.mpr hp) (by norm_num : (0:ℝ)≤1)
    nlinarith
  have hd := mul_nonneg (sub_nonneg.mpr hs) (show 0≤1-4*(quaternion (U μ)).re^2*(1-scalarBudget (frameList U)) by linarith)
  change _≤Quaternion.normSq (frames (frameList U) ((quaternion (U μ))^2))
  nlinarith

lemma homogeneousMean_ne_zero (U : Fin 4 → SU2)
    (hU : ∀ μ,(15/16:ℝ)≤(quaternion (U μ)).re^2) (μ : Fin 4) : homogeneousMean U μ≠0 := by
  intro h
  have hb := homogeneousMean_norm_lower U hU μ
  rw [h,map_zero] at hb
  linarith [hU μ]

lemma square_commutator_normSq (U V : SU2) :
    Quaternion.normSq ((quaternion U)^2*(quaternion V)^2-(quaternion V)^2*(quaternion U)^2)=
      16*(quaternion U).re^2*(quaternion V).re^2*
        Quaternion.normSq (quaternion U*quaternion V-quaternion V*quaternion U) := by
  rw [quaternion_square_commutator,Quaternion.normSq_smul]
  ring

lemma homogeneousMean_commutator (U : Fin 4 → SU2) (μ ν : Fin 4) :
    Quaternion.normSq (homogeneousMean U μ*homogeneousMean U ν-homogeneousMean U ν*homogeneousMean U μ)≤
      16*scalarBudget (frameList U)*(quaternion (U μ)).re^2*(quaternion (U ν)).re^2*
        Quaternion.normSq (quaternion (U μ)*quaternion (U ν)-quaternion (U ν)*quaternion (U μ)) := by
  have h := frames_commutator (frameList U) ((quaternion (U μ))^2) ((quaternion (U ν))^2)
  rw [square_commutator_normSq] at h
  simpa only [homogeneousMean,mul_assoc,mul_left_comm,mul_comm] using h

lemma aligned_commutator_scale (U V : Fin 4 → SU2)
    (hV : ∀ μ,homogeneousMean U μ=‖homogeneousMean U μ‖ • quaternion (V μ)) (μ ν : Fin 4) :
    Quaternion.normSq (homogeneousMean U μ*homogeneousMean U ν-homogeneousMean U ν*homogeneousMean U μ)=
      Quaternion.normSq (homogeneousMean U μ)*Quaternion.normSq (homogeneousMean U ν)*
        Quaternion.normSq (quaternion (V μ)*quaternion (V ν)-quaternion (V ν)*quaternion (V μ)) := by
  conv_lhs => rw [hV μ,hV ν]
  rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul,
    mul_comm ‖homogeneousMean U ν‖ ‖homogeneousMean U μ‖,←smul_sub,Quaternion.normSq_smul]
  simp only [Quaternion.normSq_eq_norm_mul_self]
  ring

lemma aligned_commutator (U V : Fin 4 → SU2)
    (hU : ∀ μ,(15/16:ℝ)≤(quaternion (U μ)).re^2)
    (hV : ∀ μ,homogeneousMean U μ=‖homogeneousMean U μ‖ • quaternion (V μ)) (μ ν : Fin 4) :
    Quaternion.normSq (quaternion (V μ)*quaternion (V ν)-quaternion (V ν)*quaternion (V μ))≤
      16*Quaternion.normSq (quaternion (U μ)*quaternion (U ν)-quaternion (U ν)*quaternion (U μ)) := by
  have hrμ := homogeneousMean_norm_lower U hU μ
  have hrν := homogeneousMean_norm_lower U hU ν
  have hc := homogeneousMean_commutator U μ ν
  rw [aligned_commutator_scale U V hV μ ν] at hc
  have hp := (scalarBudget_bounds (frameList U)).2
  have hnon : 0≤Quaternion.normSq (quaternion (U μ)*quaternion (U ν)-quaternion (U ν)*quaternion (U μ)) := Quaternion.normSq_nonneg
  have hvnon : 0≤Quaternion.normSq (quaternion (V μ)*quaternion (V ν)-quaternion (V ν)*quaternion (V μ)) := Quaternion.normSq_nonneg
  have hm := mul_le_mul hrμ hrν (sq_nonneg _) Quaternion.normSq_nonneg
  have hmV := mul_le_mul_of_nonneg_right hm hvnon
  have hpN := mul_le_mul_of_nonneg_left hp
    (show 0≤16*(quaternion (U μ)).re^2*(quaternion (U ν)).re^2*
      Quaternion.normSq (quaternion (U μ)*quaternion (U ν)-quaternion (U ν)*quaternion (U μ)) by positivity)
  have haμ : 0<(quaternion (U μ)).re^2 := lt_of_lt_of_le (by norm_num) (hU μ)
  have haν : 0<(quaternion (U ν)).re^2 := lt_of_lt_of_le (by norm_num) (hU ν)
  refine le_of_mul_le_mul_left (a := (quaternion (U μ)).re^2*(quaternion (U ν)).re^2) ?_ (mul_pos haμ haν)
  nlinarith

def bitEquiv : Fin 2 × (Fin 2 × (Fin 2 × Fin 2)) ≃ MaxwellAveragedBlock.Cell 4 where
  toFun b := ![b.1,b.2.1,b.2.2.1,b.2.2.2]
  invFun ε := (ε 0,ε 1,ε 2,ε 3)
  left_inv b := by rcases b with ⟨a,b,c,d⟩;rfl
  right_inv ε := by ext i;fin_cases i <;> rfl

lemma sum_bits {M : Type*} [AddCommMonoid M] (f : MaxwellAveragedBlock.Cell 4 → M) :
    (∑ ε,f ε)=∑ a : Fin 2,∑ b : Fin 2,∑ c : Fin 2,∑ d : Fin 2,f ![a,b,c,d] := by
  simpa only [Fintype.sum_prod_type,bitEquiv,Equiv.coe_fn_mk] using (bitEquiv.sum_comp f).symm

def bitWord {E : Type*} [Group E] (U : Fin 4 → E) (ε : MaxwellAveragedBlock.Cell 4) : E :=
  (if ε 0=1 then U 0 else 1)*(if ε 1=1 then U 1 else 1)*
    (if ε 2=1 then U 2 else 1)*(if ε 3=1 then U 3 else 1)

lemma walk_constant {E : Type*} [Group E] {n : ℕ} (U : Fin 4 → E) (x : Site 4 n) (ds : List (Fin 4)) :
    SU2WilsonAveragedPaths.walk (fun l=>U l.2) x ds=(ds.map U).prod := by
  induction ds generalizing x with
  | nil => rfl
  | cons μ ds ih => simp only [SU2WilsonAveragedPaths.walk,List.map_cons,List.prod_cons,ih]

lemma connector_constant {E : Type*} [Group E] {n : ℕ} (U : Fin 4 → E)
    (x : Site 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
    SU2WilsonAveragedPaths.connector (fun l=>U l.2) x ε=bitWord U ε := by
  simp only [SU2WilsonAveragedPaths.connector,walk_constant,SU2WilsonAveragedPaths.directions,bitWord]
  split_ifs <;> simp [mul_assoc]

lemma path_constant {E : Type*} [Group E] {n : ℕ} (U : Fin 4 → E)
    (l : Link 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
    SU2WilsonAveragedPaths.path (fun e=>U e.2) l ε=bitWord U ε*(U l.2)^2*(bitWord U ε)⁻¹ := by
  rw [SU2WilsonAveragedPaths.path,connector_constant,connector_constant,pow_two]
  group

lemma quaternion_inv_star (U : SU2) : quaternion U⁻¹=star (quaternion U) := by
  rw [quaternion_inv,Quaternion.inv_def,normSq_quaternion]
  simp

lemma frames_four_average (U : Fin 4 → SU2) (p : ℍ) :
    (1/16:ℝ) • (∑ ε : MaxwellAveragedBlock.Cell 4,
      quaternion (bitWord U ε)*p*star (quaternion (bitWord U ε)))=frames (frameList U) p := by
  rw [sum_bits]
  simp only [Fin.sum_univ_two]
  norm_num [bitWord,quaternion_mul,frameList,frames,frameAverage,mul_assoc,
    smul_add,mul_smul_comm,smul_mul_assoc,smul_smul,star_mul,mul_add,add_mul]

/-- The actual ordered common-endpoint mean on homogeneous fields. -/
theorem mean_constant {n : ℕ} (U : Fin 4 → SU2) (l : Link 4 n) :
    SU2WilsonAveragedPaths.mean (fun e=>U e.2) l=homogeneousMean U l.2 := by
  unfold SU2WilsonAveragedPaths.mean
  simp_rw [path_constant,quaternion_mul,quaternion_inv_star]
  have hs : quaternion ((U l.2)^2)=(quaternion (U l.2))^2 := by simp only [pow_two,quaternion_mul]
  simp_rw [hs]
  exact frames_four_average U _

lemma normSq_group_commutator (U V : SU2) :
    Quaternion.normSq (quaternion U*quaternion V-quaternion V*quaternion U)=
      2*SU2WilsonBlockIntegration.potential (U*V*U⁻¹*V⁻¹) := by
  rw [Quaternion.normSq_eq_norm_mul_self,←pow_two,←commutator_potential_norm]

lemma aligned_potential (U V : Fin 4 → SU2)
    (hU : ∀ μ,(15/16:ℝ)≤(quaternion (U μ)).re^2)
    (hV : ∀ μ,homogeneousMean U μ=‖homogeneousMean U μ‖ • quaternion (V μ)) (μ ν : Fin 4) :
    SU2WilsonBlockIntegration.potential (V μ*V ν*(V μ)⁻¹*(V ν)⁻¹)≤
      16*SU2WilsonBlockIntegration.potential (U μ*U ν*(U μ)⁻¹*(U ν)⁻¹) := by
  have h := aligned_commutator U V hU hV μ ν
  rw [normSq_group_commutator,normSq_group_commutator] at h
  linarith

def commutatorAction (U : Fin 4 → SU2) : ℝ :=
  ∑ p : Plane 4,SU2WilsonBlockIntegration.potential (U p.1.1*U p.1.2*(U p.1.1)⁻¹*(U p.1.2)⁻¹)

lemma action_constant (n : ℕ) (U : Fin 4 → SU2) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (fun l=>U l.2)=
      (Fintype.card (Site 4 n):ℝ)*commutatorAction U := by
  rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply,Fintype.sum_prod_type]
  change (∑ _x : Site 4 n,commutatorAction U)=_
  simp only [sum_const,card_univ,nsmul_eq_mul]

lemma card_double_site (n : ℕ) :
    Fintype.card (Site 4 (doubleIndex n))=16*Fintype.card (Site 4 n) := by
  simp only [Site,Fintype.card_fun,Fintype.card_fin,ZMod.card,doubleIndex]
  ring

/-- In the regular homogeneous sector, one actual aligned averaged step
preserves the Wilson energy bound with coefficient one in four dimensions. -/
theorem action_aligned_le (n : ℕ) (U V : Fin 4 → SU2)
    (hU : ∀ μ,(15/16:ℝ)≤(quaternion (U μ)).re^2)
    (hV : ∀ μ,homogeneousMean U μ=‖homogeneousMean U μ‖ • quaternion (V μ)) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (fun l=>V l.2)≤
      SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (fun l=>U l.2) := by
  have hp : commutatorAction V≤16*commutatorAction U := by
    unfold commutatorAction
    rw [mul_sum]
    exact sum_le_sum (fun p _ => aligned_potential U V hU hV p.1.1 p.1.2)
  rw [action_constant,action_constant,card_double_site,Nat.cast_mul,Nat.cast_ofNat]
  have h := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (Fintype.card (Site 4 n)))
  nlinarith

lemma exists_aligned_output (U : Fin 4 → SU2)
    (hU : ∀ μ,(15/16:ℝ)≤(quaternion (U μ)).re^2) :
    ∃ V : Fin 4 → SU2,∀ μ,homogeneousMean U μ=‖homogeneousMean U μ‖ • quaternion (V μ) := by
  have hnorm (μ : Fin 4) : 0<‖homogeneousMean U μ‖ := norm_pos_iff.mpr (homogeneousMean_ne_zero U hU μ)
  let v (μ : Fin 4) : Metric.sphere (0:ℍ) 1 :=
    ⟨‖homogeneousMean U μ‖⁻¹ • homogeneousMean U μ,by
      rw [Metric.mem_sphere,dist_eq_norm,sub_zero,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hnorm μ)),inv_mul_cancel₀ (hnorm μ).ne']⟩
  refine ⟨fun μ => sphereHomeomorph.symm (v μ),?_⟩
  intro μ
  have he := congrArg Subtype.val (sphereHomeomorph.apply_symm_apply (v μ))
  change quaternion (sphereHomeomorph.symm (v μ))=‖homogeneousMean U μ‖⁻¹ • homogeneousMean U μ at he
  rw [he,smul_smul,mul_inv_cancel₀ (hnorm μ).ne',one_smul]

/-- The actual regular homogeneous path mean has an aligned group-valued
output with the exact Wilson energy comparison. -/
theorem exists_actual_aligned_step (n : ℕ) (U : Fin 4 → SU2)
    (hU : ∀ μ,(15/16:ℝ)≤(quaternion (U μ)).re^2) :
    ∃ V : Fin 4 → SU2,
      (∀ l : Link 4 n,SU2WilsonAveragedPaths.mean (fun e=>U e.2) l=
        ‖SU2WilsonAveragedPaths.mean (fun e=>U e.2) l‖ • quaternion (V l.2)) ∧
      SU2WilsonAssembly.ScaleTwo.totalAction n (fun l=>V l.2)≤
        SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (fun l=>U l.2) := by
  obtain ⟨V,hV⟩ := exists_aligned_output U hU
  exact ⟨V,fun l => by simpa only [mean_constant] using hV l.2,action_aligned_le n U V hU hV⟩

/-- The coefficient one survives every finite aligned homogeneous history.
Regularity at all its intermediate fields remains explicit. -/
theorem action_aligned_history_le (n : ℕ) (U : ℕ → Fin 4 → SU2) :
    ∀ j : ℕ,
      (∀ i,i<j → ∀ μ,(15/16:ℝ)≤(quaternion (U (i+1) μ)).re^2) →
      (∀ i,i<j → ∀ μ,homogeneousMean (U (i+1)) μ=
        ‖homogeneousMean (U (i+1)) μ‖ • quaternion (U i μ)) →
      SU2WilsonAssembly.ScaleTwo.totalAction n (fun l=>U 0 l.2)≤
        SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n j) (fun l=>U j l.2) := by
  intro j
  induction j with
  | zero => intro _ _;exact le_rfl
  | succ j ih =>
    intro hreg halign
    calc
      _ ≤ SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n j) (fun l=>U j l.2) :=
        ih (fun i hi => hreg i (Nat.lt_succ_of_lt hi)) (fun i hi => halign i (Nat.lt_succ_of_lt hi))
      _ ≤ _ := action_aligned_le (scaleIndex n j) (U (j+1)) (U j)
        (hreg j (Nat.lt_succ_self j)) (halign j (Nat.lt_succ_self j))

lemma mixed_projection_norm {p q : ℍ} (u : ℍ) (hp : p.re=0) (hq : q.re=0) :
    Quaternion.normSq ((imDot u q) • p-(imDot u p) • q)=
      Quaternion.normSq p*(imDot u q)^2+Quaternion.normSq q*(imDot u p)^2-
        2*imDot p q*imDot u p*imDot u q := by
  simp only [Quaternion.normSq_def',Quaternion.re_sub,Quaternion.imI_sub,Quaternion.imJ_sub,
    Quaternion.imK_sub,Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul,
    hp,hq,imDot,smul_eq_mul]
  ring

lemma frameAverage_commutator_lower (U : SU2) {p q : ℍ} (hp : p.re=0) (hq : q.re=0) :
    (quaternion U).re^4*Quaternion.normSq (p*q-q*p)≤
      Quaternion.normSq (frameAverage U p*frameAverage U q-frameAverage U q*frameAverage U p) := by
  rw [normSq_commutator_pure (frameAverage_pure U hp) (frameAverage_pure U hq),
    normSq_frameAverage U hp,normSq_frameAverage U hq,imDot_frameAverage U hp hq,
    normSq_commutator_pure hp hq]
  have hn : 0≤Quaternion.normSq ((imDot (quaternion U) q) • p-(imDot (quaternion U) p) • q) :=
    Quaternion.normSq_nonneg
  rw [mixed_projection_norm _ hp hq] at hn
  have hs := mul_nonneg (sq_nonneg (quaternion U).re) hn
  nlinarith

lemma frameAverage_commutator_general_lower (U : SU2) (p q : ℍ) :
    (quaternion U).re^4*Quaternion.normSq (p*q-q*p)≤
      Quaternion.normSq (frameAverage U p*frameAverage U q-frameAverage U q*frameAverage U p) := by
  have h := frameAverage_commutator_lower U (p := p.im) (q := q.im) (by simp) (by simp)
  simpa only [frameAverage_im,commutator_im] using h

lemma frames_commutator_lower (Us : List SU2) (p q : ℍ) :
    (scalarBudget Us)^2*Quaternion.normSq (p*q-q*p)≤
      Quaternion.normSq (frames Us p*frames Us q-frames Us q*frames Us p) := by
  induction Us with
  | nil => simp only [scalarBudget,List.map_nil,List.prod_nil,one_pow,one_mul,frames];exact le_rfl
  | cons U Us ih =>
    have h := frameAverage_commutator_general_lower U (frames Us p) (frames Us q)
    have hi := mul_le_mul_of_nonneg_left ih (show 0≤(quaternion U).re^4 by positivity)
    calc
      (scalarBudget (U::Us))^2*Quaternion.normSq (p*q-q*p)=
          (quaternion U).re^4*((scalarBudget Us)^2*Quaternion.normSq (p*q-q*p)) := by
        simp only [scalarBudget,List.map_cons,List.prod_cons]
        ring
      _ ≤ _ := hi.trans h

lemma homogeneousMean_commutator_lower (U : Fin 4 → SU2) (μ ν : Fin 4) :
    16*(scalarBudget (frameList U))^2*(quaternion (U μ)).re^2*(quaternion (U ν)).re^2*
      Quaternion.normSq (quaternion (U μ)*quaternion (U ν)-quaternion (U ν)*quaternion (U μ))≤
      Quaternion.normSq (homogeneousMean U μ*homogeneousMean U ν-homogeneousMean U ν*homogeneousMean U μ) := by
  have h := frames_commutator_lower (frameList U) ((quaternion (U μ))^2) ((quaternion (U ν))^2)
  rw [square_commutator_normSq] at h
  simpa only [homogeneousMean,mul_assoc,mul_left_comm,mul_comm] using h

lemma homogeneousMean_norm_le (U : Fin 4 → SU2) (μ : Fin 4) : ‖homogeneousMean U μ‖≤1 := by
  simpa only [mean_constant] using SU2WilsonAveragedPaths.norm_mean_le
    (n := 0) (fun e=>U e.2) ((0 : Site 4 0),μ)

lemma homogeneousMean_normSq_le (U : Fin 4 → SU2) (μ : Fin 4) : Quaternion.normSq (homogeneousMean U μ)≤1 := by
  rw [Quaternion.normSq_eq_norm_mul_self]
  nlinarith [homogeneousMean_norm_le U μ,norm_nonneg (homogeneousMean U μ)]

lemma aligned_commutator_lower (U V : Fin 4 → SU2)
    (hV : ∀ μ,homogeneousMean U μ=‖homogeneousMean U μ‖ • quaternion (V μ)) (μ ν : Fin 4) :
    16*(scalarBudget (frameList U))^2*(quaternion (U μ)).re^2*(quaternion (U ν)).re^2*
      Quaternion.normSq (quaternion (U μ)*quaternion (U ν)-quaternion (U ν)*quaternion (U μ))≤
      Quaternion.normSq (quaternion (V μ)*quaternion (V ν)-quaternion (V ν)*quaternion (V μ)) := by
  have hp := homogeneousMean_commutator_lower U μ ν
  rw [aligned_commutator_scale U V hV μ ν] at hp
  have hm := mul_le_mul (homogeneousMean_normSq_le U μ) (homogeneousMean_normSq_le U ν)
    (show 0≤Quaternion.normSq (homogeneousMean U ν) from Quaternion.normSq_nonneg) (by norm_num : (0:ℝ)≤1)
  have hv : 0≤Quaternion.normSq (quaternion (V μ)*quaternion (V ν)-quaternion (V ν)*quaternion (V μ)) := Quaternion.normSq_nonneg
  exact hp.trans (by simpa only [mul_one,one_mul] using mul_le_mul_of_nonneg_right hm hv)

lemma aligned_potential_lower (U V : Fin 4 → SU2)
    (hV : ∀ μ,homogeneousMean U μ=‖homogeneousMean U μ‖ • quaternion (V μ)) (μ ν : Fin 4) :
    16*(scalarBudget (frameList U))^2*(quaternion (U μ)).re^2*(quaternion (U ν)).re^2*
      SU2WilsonBlockIntegration.potential (U μ*U ν*(U μ)⁻¹*(U ν)⁻¹)≤
      SU2WilsonBlockIntegration.potential (V μ*V ν*(V μ)⁻¹*(V ν)⁻¹) := by
  have h := aligned_commutator_lower U V hV μ ν
  rw [normSq_group_commutator,normSq_group_commutator] at h
  linarith

lemma potential_re (U : SU2) : SU2WilsonBlockIntegration.potential U=1-(quaternion U).re := by
  rw [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re]

lemma small_scalar_lower (U : Fin 4 → SU2) {ε : ℝ}
    (hε : ε≤1/32) (hU : ∀ μ,SU2WilsonBlockIntegration.potential (U μ)≤ε) (μ : Fin 4) :
    (15/16:ℝ)≤(quaternion (U μ)).re^2 := by
  have h := hU μ
  rw [potential_re] at h
  nlinarith [sq_nonneg (1-(quaternion (U μ)).re)]

lemma scalarBudget_defect (Us : List SU2) :
    1-(Us.map (fun U => 1-(quaternion U).re^2)).sum≤scalarBudget Us := by
  induction Us with
  | nil => norm_num [scalarBudget]
  | cons U Us ih =>
    have hp := (scalarBudget_bounds Us).2
    have hs := scalar_sq_le_one U
    have hm := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hp)
    simp only [scalarBudget,List.map_cons,List.prod_cons,List.sum_cons] at *
    nlinarith

lemma small_coefficient_lower (U : Fin 4 → SU2) {ε : ℝ}
    (hU : ∀ μ,SU2WilsonBlockIntegration.potential (U μ)≤ε) (μ ν : Fin 4) :
    1-20*ε≤(scalarBudget (frameList U))^2*(quaternion (U μ)).re^2*(quaternion (U ν)).re^2 := by
  have hs (i : Fin 4) : 1-2*ε≤(quaternion (U i)).re^2 := by
    have h := hU i
    rw [potential_re] at h
    nlinarith [sq_nonneg (1-(quaternion (U i)).re)]
  have hp := scalarBudget_defect (frameList U)
  simp only [frameList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hp
  have hP : 1-8*ε≤scalarBudget (frameList U) := by dsimp only [frameList];linarith [hs 0,hs 1,hs 2,hs 3]
  have hPbounds := scalarBudget_bounds (frameList U)
  have hP2 : 1-16*ε≤(scalarBudget (frameList U))^2 := by nlinarith [sq_nonneg (1-scalarBudget (frameList U))]
  have hP2le : (scalarBudget (frameList U))^2≤1 := by nlinarith
  have hu := scalar_sq_le_one (U μ)
  have hv := scalar_sq_le_one (U ν)
  have huv := mul_le_mul hu hv (sq_nonneg _) (by norm_num : (0:ℝ)≤1)
  have hpq := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)
  have hq : 1-4*ε≤(quaternion (U μ)).re^2*(quaternion (U ν)).re^2 := by nlinarith [hs μ,hs ν]
  have hh := mul_nonneg (sub_nonneg.mpr hP2le)
    (show 0≤1-(quaternion (U μ)).re^2*(quaternion (U ν)).re^2 by nlinarith)
  nlinarith

lemma aligned_potential_retained (U V : Fin 4 → SU2) {ε : ℝ}
    (hU : ∀ μ,SU2WilsonBlockIntegration.potential (U μ)≤ε)
    (hV : ∀ μ,homogeneousMean U μ=‖homogeneousMean U μ‖ • quaternion (V μ)) (μ ν : Fin 4) :
    16*(1-20*ε)*SU2WilsonBlockIntegration.potential (U μ*U ν*(U μ)⁻¹*(U ν)⁻¹)≤
      SU2WilsonBlockIntegration.potential (V μ*V ν*(V μ)⁻¹*(V ν)⁻¹) := by
  have h := aligned_potential_lower U V hV μ ν
  have hc := mul_le_mul_of_nonneg_right (small_coefficient_lower U hU μ ν)
    (SU2WilsonBlockIntegration.potential_bounds (U μ*U ν*(U μ)⁻¹*(U ν)⁻¹)).1
  nlinarith

lemma action_aligned_retained (n : ℕ) (U V : Fin 4 → SU2) {ε : ℝ}
    (hU : ∀ μ,SU2WilsonBlockIntegration.potential (U μ)≤ε)
    (hV : ∀ μ,homogeneousMean U μ=‖homogeneousMean U μ‖ • quaternion (V μ)) :
    (1-20*ε)*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (fun l=>U l.2)≤
      SU2WilsonAssembly.ScaleTwo.totalAction n (fun l=>V l.2) := by
  have hp : 16*(1-20*ε)*commutatorAction U≤commutatorAction V := by
    unfold commutatorAction
    rw [mul_sum]
    exact sum_le_sum (fun p _ => aligned_potential_retained U V hU hV p.1.1 p.1.2)
  rw [action_constant,action_constant,card_double_site,Nat.cast_mul,Nat.cast_ofNat]
  have h := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (Fintype.card (Site 4 n)))
  nlinarith

lemma aligned_potential_output (U V : Fin 4 → SU2)
    (hU : ∀ μ,(15/16:ℝ)≤(quaternion (U μ)).re^2)
    (hV : ∀ μ,homogeneousMean U μ=‖homogeneousMean U μ‖ • quaternion (V μ)) (μ : Fin 4) :
    SU2WilsonBlockIntegration.potential (V μ)≤4*SU2WilsonBlockIntegration.potential (U μ) := by
  have hr := homogeneousMean_norm_le U μ
  have hn := norm_nonneg (homogeneousMean U μ)
  have he := congrArg (fun q : ℍ => q.re) (hV μ)
  have hreal : (homogeneousMean U μ).re=2*(quaternion (U μ)).re^2-1 := by
    rw [homogeneousMean,frames_re,unit_square_re]
  rw [Quaternion.re_smul,smul_eq_mul,hreal] at he
  have hv : 0<(quaternion (V μ)).re := by
    by_contra h
    have hm := mul_nonpos_of_nonneg_of_nonpos hn (le_of_not_gt h)
    nlinarith [hU μ]
  have hh := mul_le_mul_of_nonneg_right hr hv.le
  rw [potential_re,potential_re]
  nlinarith [sq_nonneg (1-(quaternion (U μ)).re)]

lemma softPenalty_aligned (n : ℕ) (U V : Fin 4 → SU2)
    (hV : ∀ μ,homogeneousMean U μ=‖homogeneousMean U μ‖ • quaternion (V μ)) :
    SU2WilsonAveragedClassical.softPenalty (fun l : Link 4 n=>V l.2)
      (fun e : Link 4 (doubleIndex n)=>U e.2)=0 := by
  have hp (μ : Fin 4) : SU2WilsonAveragedKernel.pairing (V μ) (homogeneousMean U μ)=‖homogeneousMean U μ‖ := by
    calc
      _ = SU2WilsonAveragedKernel.pairing (V μ) (‖homogeneousMean U μ‖ • quaternion (V μ)) :=
        congrArg (SU2WilsonAveragedKernel.pairing (V μ)) (hV μ)
      _ = _ := by simp [SU2WilsonAveragedKernel.pairing,inner_smul_right]
  unfold SU2WilsonAveragedClassical.softPenalty
  apply sum_eq_zero
  intro l _
  rw [mean_constant,hp,sub_self]

lemma exists_small_aligned_step (n : ℕ) (U : Fin 4 → SU2) {ε : ℝ}
    (hε : ε≤1/32) (hU : ∀ μ,SU2WilsonBlockIntegration.potential (U μ)≤ε) :
    ∃ V : Fin 4 → SU2,
      (∀ μ,homogeneousMean U μ=‖homogeneousMean U μ‖ • quaternion (V μ)) ∧
      (∀ μ,SU2WilsonBlockIntegration.potential (V μ)≤4*ε) ∧
      SU2WilsonAssembly.ScaleTwo.totalAction n (fun l=>V l.2)≤
        SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (fun l=>U l.2) ∧
      (1-20*ε)*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (fun l=>U l.2)≤
        SU2WilsonAssembly.ScaleTwo.totalAction n (fun l=>V l.2) := by
  have hreg := small_scalar_lower U hε hU
  obtain ⟨V,hV⟩ := exists_aligned_output U hreg
  exact ⟨V,hV,fun μ => (aligned_potential_output U V hreg hV μ).trans
    (mul_le_mul_of_nonneg_left (hU μ) (by norm_num)),
    action_aligned_le n U V hreg hV,action_aligned_retained n U V hU hV⟩

def inputRadius (j : ℕ) : ℝ := (1/32:ℝ)*(1/4:ℝ)^j

def retainedRate (j : ℕ) : ℝ := 1-(5/24:ℝ)*(1-(1/4:ℝ)^j)

lemma inputRadius_nonneg (j : ℕ) : 0 ≤ inputRadius j := by unfold inputRadius;positivity

lemma inputRadius_le (j : ℕ) : inputRadius j≤1/32 := by
  have h : (1/4:ℝ)^j≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold inputRadius
  nlinarith

lemma inputRadius_succ (j : ℕ) : 4*inputRadius (j+1)=inputRadius j := by
  unfold inputRadius
  rw [pow_succ]
  ring

lemma retainedRate_bounds (j : ℕ) : (19/24:ℝ)≤retainedRate j ∧ retainedRate j≤1 := by
  have h : (1/4:ℝ)^j≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h0 : (0:ℝ)≤(1/4:ℝ)^j := by positivity
  unfold retainedRate
  constructor <;> nlinarith

lemma retainedRate_succ (j : ℕ) :
    retainedRate (j+1)=retainedRate j-20*inputRadius (j+1) := by
  unfold retainedRate inputRadius
  rw [pow_succ]
  ring

lemma retainedRate_product (j : ℕ) :
    retainedRate (j+1)≤retainedRate j*(1-20*inputRadius (j+1)) := by
  have h := mul_nonneg (sub_nonneg.mpr (retainedRate_bounds j).2) (inputRadius_nonneg (j+1))
  rw [retainedRate_succ]
  nlinarith

/-- A whole actual Haar-history configuration with zero leading soft penalty.
The input radius follows the physical scale; both energy constants precede
volume and depth. This family is spatially homogeneous. -/
theorem exists_aligned_history (n : ℕ) : ∀ (j : ℕ) (U : Fin 4 → SU2),
    (∀ μ,SU2WilsonBlockIntegration.potential (U μ) ≤ inputRadius (j+1)) →
    ∃ (V : Fin 4 → SU2) (h : SU2WilsonAveragedLaplace.History n j),
      (∀ μ,SU2WilsonBlockIntegration.potential (V μ) ≤ inputRadius 0) ∧
      SU2WilsonAveragedLaplace.finestField n j h=(fun l=>U l.2) ∧
      SU2WilsonAveragedLaplace.historyPenalty n j ((fun l=>V l.2),h)=0 ∧
      retainedRate (j+1)*SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (fun l=>U l.2)≤
        SU2WilsonAssembly.ScaleTwo.totalAction n (fun l=>V l.2) ∧
      SU2WilsonAssembly.ScaleTwo.totalAction n (fun l=>V l.2)≤
        SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (fun l=>U l.2) := by
  intro j
  induction j with
  | zero =>
    intro U hU
    obtain ⟨V,hV,hsmall,hupper,hlower⟩ := exists_small_aligned_step n U (inputRadius_le 1) hU
    refine ⟨V,(fun l=>U l.2),?_,rfl,?_,?_,hupper⟩
    · intro μ
      simpa only [inputRadius_succ] using hsmall μ
    · exact softPenalty_aligned n U V hV
    · norm_num [retainedRate,inputRadius,scaleIndex] at hlower ⊢
      exact hlower
  | succ j ih =>
    intro U hU
    obtain ⟨W,hW,hsmall,hupper,hlower⟩ := exists_small_aligned_step (scaleIndex n (j+1)) U
      (inputRadius_le (j+2)) hU
    have hsmallW : ∀ μ,SU2WilsonBlockIntegration.potential (W μ) ≤ inputRadius (j+1) := by
      intro μ
      simpa only [inputRadius_succ] using hsmall μ
    obtain ⟨V,h,hsmallV,hfinest,hpen,hl,hu⟩ := ih W hsmallW
    let H : SU2WilsonAveragedLaplace.History n (j+1) := ((fun l=>U l.2),h)
    refine ⟨V,H,hsmallV,rfl,?_,?_,hu.trans hupper⟩
    · change SU2WilsonAveragedClassical.softPenalty (SU2WilsonAveragedLaplace.finestField n j h)
        (fun l=>U l.2)+SU2WilsonAveragedLaplace.historyPenalty n j ((fun l=>V l.2),h)=0
      rw [hfinest,hpen,softPenalty_aligned (scaleIndex n (j+1)) U W hW,add_zero]
    · have hq : 0≤retainedRate (j+1) := (show (0:ℝ)≤19/24 by norm_num).trans (retainedRate_bounds (j+1)).1
      have hm := mul_le_mul_of_nonneg_left hlower hq
      have hg := mul_le_mul_of_nonneg_right (retainedRate_product (j+1))
        (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg (scaleIndex n (j+2)) (fun l=>U l.2))
      change (1-20*inputRadius (j+2))*
        SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+2)) (fun l=>U l.2)≤
          SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (fun l=>W l.2) at hlower
      nlinarith

/-- The uniform nonlinear retention factor is 19/24; no integration over this
homogeneous family or generated free-energy lower bound is asserted. -/
theorem exists_uniform_aligned_history (n j : ℕ) (U : Fin 4 → SU2)
    (hU : ∀ μ,SU2WilsonBlockIntegration.potential (U μ) ≤ inputRadius (j+1)) :
    ∃ (V : Fin 4 → SU2) (h : SU2WilsonAveragedLaplace.History n j),
      SU2WilsonAveragedLaplace.finestField n j h=(fun l=>U l.2) ∧
      (∀ α : ℝ,SU2WilsonAveragedLaplace.historyAction n j α ((fun l=>V l.2),h)=
        SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (fun l=>U l.2)) ∧
      (19/24:ℝ)*SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (fun l=>U l.2)≤
        SU2WilsonAssembly.ScaleTwo.totalAction n (fun l=>V l.2) ∧
      SU2WilsonAssembly.ScaleTwo.totalAction n (fun l=>V l.2)≤
        SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (fun l=>U l.2) := by
  obtain ⟨V,h,_,hfinest,hpen,hl,hu⟩ := exists_aligned_history n j U hU
  refine ⟨V,h,hfinest,?_,?_,hu⟩
  · intro α
    simp only [SU2WilsonAveragedLaplace.historyAction,ContinuousMap.coe_mk,hfinest,hpen,mul_zero,add_zero]
  · have hrate := mul_le_mul_of_nonneg_right (retainedRate_bounds (j+1)).1
      (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg (scaleIndex n (j+1)) (fun l=>U l.2))
    exact hrate.trans hl

def modeAngle (j : ℕ) : ℝ := (1/4:ℝ)*(1/2:ℝ)^j

def colorMode (t : ℝ) : Fin 4 → SU2 :=
  fun μ => expChart (SU2WilsonQuarticModes.constantLogField 0 t (0,μ))

lemma modeAngle_pos (j : ℕ) : 0<modeAngle j := by unfold modeAngle;positivity

lemma modeAngle_le (j : ℕ) : modeAngle j≤1/4 := by
  have h : (1/2:ℝ)^j≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold modeAngle
  nlinarith

lemma modeAngle_lt_pi (j : ℕ) : modeAngle j<Real.pi :=
  (modeAngle_le j).trans_lt (by linarith [Real.two_le_pi])

lemma modeAngle_square (j : ℕ) : (modeAngle j)^2/2=inputRadius j := by
  have hp : ((1/2:ℝ)^j)^2=(1/4:ℝ)^j := by
    rw [←pow_mul,Nat.mul_comm j 2,pow_mul]
    norm_num
  unfold modeAngle inputRadius
  rw [mul_pow,hp]
  ring

lemma colorMode_potential {t : ℝ} (ht : 0≤t) (μ : Fin 4) :
    SU2WilsonBlockIntegration.potential (colorMode t μ)≤t^2/2 := by
  rw [colorMode,potential_expChart]
  have hn := SU2WilsonQuarticModes.constantLogField_norm 0 ht ((0 : Site 4 0),μ)
  have hs := (sq_le_sq₀ (norm_nonneg _) ht).mpr hn
  have hc := Real.one_sub_sq_div_two_le_cos (x := ‖SU2WilsonQuarticModes.constantLogField 0 t (0,μ)‖)
  linarith

lemma colorMode_small (j : ℕ) (μ : Fin 4) :
    SU2WilsonBlockIntegration.potential (colorMode (modeAngle j) μ) ≤ inputRadius j := by
  rw [←modeAngle_square]
  exact colorMode_potential (modeAngle_pos j).le μ

lemma colorMode_action_pos (n j : ℕ) :
    0<SU2WilsonAssembly.ScaleTwo.totalAction n (fun l=>colorMode (modeAngle j) l.2) := by
  exact SU2WilsonQuarticModes.constantLogField_action_pos n (modeAngle_pos j) (modeAngle_lt_pi j)

lemma colorMode_commutatorAction {t : ℝ} (ht : 0≤t) : commutatorAction (colorMode t)=2*(Real.sin t)^4 := by
  unfold commutatorAction
  rw [WilsonMaxwellBlock.PathBlock.sum_plane_four]
  have h1 : SU2WilsonBlockIntegration.potential (1:SU2)=0 := by simp [potential_re]
  simpa [colorMode,SU2WilsonQuarticModes.constantLogField,h1] using SU2WilsonQuarticModes.quartic_commutator ht

lemma card_scale_site (n : ℕ) : ∀ j : ℕ,
    Fintype.card (Site 4 (scaleIndex n j))=16^j*Fintype.card (Site 4 n) := by
  intro j
  induction j with
  | zero => simp [scaleIndex]
  | succ j ih => rw [scaleIndex,card_double_site,ih,pow_succ];ring

lemma sin_modeAngle_lower (j : ℕ) : modeAngle j/2≤Real.sin (modeAngle j) := by
  have hs := Real.mul_le_sin (modeAngle_pos j).le
    (show modeAngle j≤Real.pi/2 by linarith [modeAngle_le j,Real.two_le_pi])
  have hc : (1/2:ℝ)≤2/Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_le_four])
  have hm := mul_le_mul_of_nonneg_right hc (modeAngle_pos j).le
  linarith

/-- A fixed positive physical-amplitude quartic mode retains a uniform
fine action under lattice refinement. -/
lemma colorMode_uniform_action_lower (n j : ℕ) :
    (Fintype.card (Site 4 n):ℝ)/2048≤
      SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n j) (fun l=>colorMode (modeAngle j) l.2) := by
  rw [action_constant,colorMode_commutatorAction (modeAngle_pos j).le]
  have hs : (modeAngle j/2)^4≤(Real.sin (modeAngle j))^4 := by
    gcongr
    · exact (div_pos (modeAngle_pos j) (by norm_num)).le
    · exact sin_modeAngle_lower j
  have hm := mul_le_mul_of_nonneg_left hs (show 0≤(Fintype.card (Site 4 (scaleIndex n j)):ℝ)*2 by positivity)
  have hp : (16:ℝ)^j*((1/2:ℝ)^j)^4=1 := by
    rw [←pow_mul,Nat.mul_comm j 4,pow_mul,←mul_pow]
    norm_num
  have he : (Fintype.card (Site 4 (scaleIndex n j)):ℝ)*2*(modeAngle j/2)^4=
      (Fintype.card (Site 4 n):ℝ)/2048 := by
    calc
      _ = (Fintype.card (Site 4 n):ℝ)/2048*((16:ℝ)^j*((1/2:ℝ)^j)^4) := by
        rw [card_scale_site,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
        unfold modeAngle
        ring
      _ = _ := by rw [hp,mul_one]
  rw [he] at hm
  nlinarith

/-- Nonzero retained curvature at every depth for an explicit Wilson family.
This is a homogeneous zero-soft-penalty benchmark, not a generated-law bound. -/
theorem exists_nonzero_uniform_history (n j : ℕ) :
    ∃ (V : Fin 4 → SU2) (h : SU2WilsonAveragedLaplace.History n j),
      SU2WilsonAveragedLaplace.finestField n j h=(fun l=>colorMode (modeAngle (j+1)) l.2) ∧
      (∀ α : ℝ,SU2WilsonAveragedLaplace.historyAction n j α ((fun l=>V l.2),h)=
        SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (fun l=>colorMode (modeAngle (j+1)) l.2)) ∧
      (19/49152:ℝ)*(Fintype.card (Site 4 n):ℝ)≤SU2WilsonAssembly.ScaleTwo.totalAction n (fun l=>V l.2) ∧
      0<SU2WilsonAssembly.ScaleTwo.totalAction n (fun l=>V l.2) := by
  obtain ⟨V,h,hfinest,hcost,hl,hu⟩ := exists_uniform_aligned_history n j (colorMode (modeAngle (j+1))) (colorMode_small (j+1))
  have hbase := colorMode_uniform_action_lower n (j+1)
  have hmul := mul_le_mul_of_nonneg_left hbase (show (0:ℝ)≤19/24 by norm_num)
  have hret : (19/49152:ℝ)*(Fintype.card (Site 4 n):ℝ)≤SU2WilsonAssembly.ScaleTwo.totalAction n (fun l=>V l.2) := by nlinarith
  refine ⟨V,h,hfinest,hcost,hret,?_⟩
  have hc : (0:ℝ)<(Fintype.card (Site 4 n):ℝ) := by exact_mod_cast Fintype.card_pos
  exact (mul_pos (by norm_num : (0:ℝ)<19/49152) hc).trans_le hret

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHomogeneous
