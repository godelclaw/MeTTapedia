import Mettapedia.QuantumTheory.YangMills.WilsonCovariantSobolev

/-!
# Ordered covariant transport estimates for Wilson curvature

Actual forward and backward link transports preserve counting energy and
fourth energy. Their commutator is the transported plaquette adjoint action;
its squared energy is bounded by `4 * Q + 4 * fourthEnergy f`, with every
noncommutative frame retained. Commuting a derivative through a finite
ordered word gives an explicit bound in the word length.

Full quaternion face chords are retained until the final imaginary
projection. Their gradient energy is at most the imaginary-curvature
energy plus `16 * Q`. Restriction to even sites and the ordered two-link
comparison connection introduce no volume factor. The latter is a
transport frame, not a change to the actual averaged integration map.

The estimates hold for every SU(2) field, without gauge fixing, local
smallness or a nonzero-center premise. Constants are chosen before volume.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open Finset
open scoped Classical Quaternion InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonCovariantEnergy
open StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonAveragedPaths
open SU2WilsonAveragedCurvature SU2WilsonAveragedDissipation SU2WilsonBlockIntegration

lemma energy_forward {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) (f : Field n) :
    energy (forward U μ f)=energy f := by
  simp only [energy,norm_forward]
  exact Equiv.sum_comp (Equiv.addRight (step μ)) (fun x : Site 4 n=>‖f x‖^2)

lemma energy_backward {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) (f : Field n) :
    energy (backward U μ f)=energy f := by
  simp only [energy,norm_backward]
  simpa only [sub_eq_add_neg,Equiv.coe_addRight] using
    Equiv.sum_comp (Equiv.addRight (-step μ)) (fun x : Site 4 n=>‖f x‖^2)

lemma energy_add_le {n : ℕ} (f g : Field n) : energy (f+g)≤2*energy f+2*energy g := by
  have hp (x : Site 4 n) : ‖f x+g x‖^2≤2*‖f x‖^2+2*‖g x‖^2 := by
    have h := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (norm_add_le (f x) (g x))
    nlinarith only [h,sq_nonneg (‖f x‖-‖g x‖)]
  simpa only [energy,Pi.add_apply,sum_add_distrib,←mul_sum] using
    sum_le_sum (fun x (_ : x∈(univ : Finset (Site 4 n)))=>hp x)

lemma norm_adjoint_error_le (q : SU2) (v : ℍ) :
    ‖quaternion q*v*star (quaternion q)-v‖≤2*‖quaternion q-1‖*‖v‖ := by
  have he : quaternion q*v*star (quaternion q)-v=
      (quaternion q-1)*v*star (quaternion q)+v*(star (quaternion q)-1) := by noncomm_ring
  rw [he]
  have h := norm_add_le ((quaternion q-1)*v*star (quaternion q)) (v*(star (quaternion q)-1))
  have hs : ‖star (quaternion q)-1‖=‖quaternion q-1‖ := by
    simpa only [star_sub,star_one] using Quaternion.norm_star (quaternion q-1)
  simp only [norm_mul,Quaternion.norm_star,norm_quaternion,mul_one,hs] at h
  nlinarith only [h]

lemma norm_adjoint_error_sq_le (q : SU2) (v : ℍ) :
    ‖quaternion q*v*star (quaternion q)-v‖^2≤
      4*potential q^2+4*‖v‖^4 := by
  have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_adjoint_error_le q v)
  rw [mul_pow,mul_pow,norm_quaternion_sub_one_sq] at h
  nlinarith only [h,sq_nonneg (potential q-‖v‖^2)]

lemma planeQuartic_le {n : ℕ} (U : Link 4 n → SU2) (μ ν : Fin 4) :
    planeQuartic U μ ν≤quarticEnergy U := by
  have hn (μ ν : Fin 4) : 0≤planeQuartic U μ ν := sum_nonneg (fun _ _=>sq_nonneg _)
  have he := quarticEnergy_eq_planes U
  have h01 : planeQuartic U 0 1≤quarticEnergy U := by
    linarith only [he,hn 0 1,hn 0 2,hn 0 3,hn 1 2,hn 1 3,hn 2 3]
  have h02 : planeQuartic U 0 2≤quarticEnergy U := by
    linarith only [he,hn 0 1,hn 0 2,hn 0 3,hn 1 2,hn 1 3,hn 2 3]
  have h03 : planeQuartic U 0 3≤quarticEnergy U := by
    linarith only [he,hn 0 1,hn 0 2,hn 0 3,hn 1 2,hn 1 3,hn 2 3]
  have h12 : planeQuartic U 1 2≤quarticEnergy U := by
    linarith only [he,hn 0 1,hn 0 2,hn 0 3,hn 1 2,hn 1 3,hn 2 3]
  have h13 : planeQuartic U 1 3≤quarticEnergy U := by
    linarith only [he,hn 0 1,hn 0 2,hn 0 3,hn 1 2,hn 1 3,hn 2 3]
  have h23 : planeQuartic U 2 3≤quarticEnergy U := by
    linarith only [he,hn 0 1,hn 0 2,hn 0 3,hn 1 2,hn 1 3,hn 2 3]
  have hp (μ ν : Fin 4) (hμν : μ<ν) : planeQuartic U μ ν≤quarticEnergy U := by
    fin_cases μ <;> fin_cases ν <;> norm_num at hμν
    · exact h01
    · exact h02
    · exact h03
    · exact h12
    · exact h13
    · exact h23
  have hswap (μ ν : Fin 4) : planeQuartic U ν μ=planeQuartic U μ ν := by
    unfold planeQuartic
    apply sum_congr rfl
    intro x _
    rw [faceAlong_swap U x ν μ,WilsonBianchi.potential_inverse]
  rcases lt_trichotomy μ ν with h|h|h
  · exact hp μ ν h
  · subst ν
    have hdiag : planeQuartic U μ μ=0 := by
      simp only [planeQuartic,faceAlong_self,SU2WilsonBlockIntegration.Thermal.potential_eq,
        scalar_eq_quaternion_re,quaternion_one,Quaternion.re_one,sub_self,zero_pow,
        ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,sum_const_zero]
    rw [hdiag]
    exact (sum_nonneg (fun _ _=>sq_nonneg _))
  · rw [←hswap]
    exact hp ν μ h

lemma backward_commutator_energy_le {n : ℕ} (U : Link 4 n → SU2) (μ ν : Fin 4) (f : Field n) :
    energy (forward U μ (backward U ν f)-backward U ν (forward U μ f))≤
      4*quarticEnergy U+4*fourthEnergy f := by
  have hp (x : Site 4 n) := norm_adjoint_error_sq_le (backwardFace U x μ ν)
    (backward U ν (forward U μ f) x)
  have h := sum_le_sum (fun x (_ : x∈(univ : Finset (Site 4 n)))=>hp x)
  simp only [←transport_commutator,potential_backwardFace,sum_add_distrib,←mul_sum] at h
  have hshift : (∑x : Site 4 n,potential (faceAlong U (x-step ν) μ ν)^2)=planeQuartic U μ ν := by
    simpa only [planeQuartic,sub_eq_add_neg,Equiv.coe_addRight] using
      Equiv.sum_comp (Equiv.addRight (-step ν)) (fun x : Site 4 n=>potential (faceAlong U x μ ν)^2)
  rw [hshift] at h
  change energy (forward U μ (backward U ν f)-backward U ν (forward U μ f))≤
    4*planeQuartic U μ ν+4*fourthEnergy (backward U ν (forward U μ f)) at h
  rw [fourthEnergy_backward,fourthEnergy_forward] at h
  have hq := planeQuartic_le U μ ν
  linarith only [h,hq]

lemma forward_commutator_energy_le {n : ℕ} (U : Link 4 n → SU2) (μ ν : Fin 4) (f : Field n) :
    energy (forward U μ (forward U ν f)-forward U ν (forward U μ f))≤
      4*quarticEnergy U+4*fourthEnergy f := by
  have he : forward U μ (forward U ν f)-forward U ν (forward U μ f)=
      -forward U ν (forward U μ (backward U ν (forward U ν f))-
        backward U ν (forward U μ (forward U ν f))) := by
    rw [backward_forward,forward_sub,forward_backward]
    abel
  rw [he,energy_neg,energy_forward]
  simpa only [fourthEnergy_forward] using backward_commutator_energy_le U μ ν (forward U ν f)

lemma energy_plus_forward_le {n : ℕ} (U : Link 4 n → SU2) (δ μ : Fin 4) (f : Field n) :
    energy (plus U δ (forward U μ f))≤2*energy (plus U δ f)+8*(quarticEnergy U+fourthEnergy f) := by
  have he : plus U δ (forward U μ f)=
      forward U μ (plus U δ f)+(forward U δ (forward U μ f)-forward U μ (forward U δ f)) := by
    simp only [plus,forward_sub]
    abel
  rw [he]
  have h := energy_add_le (forward U μ (plus U δ f))
    (forward U δ (forward U μ f)-forward U μ (forward U δ f))
  rw [energy_forward] at h
  have hc := forward_commutator_energy_le U δ μ f
  linarith only [h,hc]

def transport {n : ℕ} (U : Link 4 n → SU2) : List (Fin 4) → Field n → Field n
  | [],f => f
  | μ::ds,f => forward U μ (transport U ds f)

lemma transport_apply {n : ℕ} (U : Link 4 n → SU2) (ds : List (Fin 4)) (f : Field n) (x : Site 4 n) :
    transport U ds f x=quaternion (walk U x ds)*f (endpoint x ds)*star (quaternion (walk U x ds)) := by
  induction ds generalizing x with
  | nil => simp only [transport,walk,endpoint,quaternion_one,star_one,one_mul,mul_one]
  | cons μ ds ih =>
    simp only [transport,forward,ih,walk,endpoint,quaternion_mul,star_mul]
    noncomm_ring

lemma fourthEnergy_transport {n : ℕ} (U : Link 4 n → SU2) (ds : List (Fin 4)) (f : Field n) :
    fourthEnergy (transport U ds f)=fourthEnergy f := by
  induction ds with
  | nil => rfl
  | cons μ ds ih => rw [transport,fourthEnergy_forward,ih]

lemma energy_plus_transport_le {n : ℕ} (U : Link 4 n → SU2) (δ : Fin 4) (ds : List (Fin 4)) (f : Field n) :
    energy (plus U δ (transport U ds f))+8*(quarticEnergy U+fourthEnergy f)≤
      (2:ℝ)^ds.length*(energy (plus U δ f)+8*(quarticEnergy U+fourthEnergy f)) := by
  induction ds with
  | nil => simp only [transport,List.length_nil,pow_zero,one_mul,le_refl]
  | cons μ ds ih =>
    have h := energy_plus_forward_le U δ μ (transport U ds f)
    rw [fourthEnergy_transport] at h
    simp only [transport,List.length_cons,pow_succ]
    nlinarith only [h,ih]

lemma transport_append {n : ℕ} (U : Link 4 n → SU2) (a b : List (Fin 4)) (f : Field n) :
    transport U (a++b) f=transport U a (transport U b f) := by
  induction a with
  | nil => rfl
  | cons μ a ih => simp only [List.cons_append,transport,ih]

lemma energy_transport {n : ℕ} (U : Link 4 n → SU2) (ds : List (Fin 4)) (f : Field n) :
    energy (transport U ds f)=energy f := by
  induction ds with
  | nil => rfl
  | cons μ ds ih => rw [transport,energy_forward,ih]

lemma energy_double_forward_sub_le {n : ℕ} (U : Link 4 n → SU2) (δ : Fin 4) (f : Field n) :
    energy (forward U δ (forward U δ f)-f)≤4*energy (plus U δ f) := by
  have he : forward U δ (forward U δ f)-f=forward U δ (plus U δ f)+plus U δ f := by
    simp only [plus,forward_sub]
    abel
  rw [he]
  have h := energy_add_le (forward U δ (plus U δ f)) (plus U δ f)
  rw [energy_forward] at h
  linarith only [h]

def faceChord {n : ℕ} (U : Link 4 n → SU2) (μ ν : Fin 4) : Field n :=
  fun x=>quaternion (faceAlong U x μ ν)-1

lemma fourthEnergy_faceChord {n : ℕ} (U : Link 4 n → SU2) (μ ν : Fin 4) :
    fourthEnergy (faceChord U μ ν)=4*planeQuartic U μ ν := by
  unfold fourthEnergy faceChord planeQuartic
  simp only [show ∀q : ℍ,‖q‖^4=(‖q‖^2)^2 from fun _=>by ring,
    norm_quaternion_sub_one_sq,mul_pow]
  rw [←mul_sum]
  norm_num

lemma norm_sq_eq_real_im (q : ℍ) : ‖q‖^2=q.re^2+‖q.im‖^2 := by
  simp only [pow_two,←Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def',
    Quaternion.re_im,Quaternion.imI_im,Quaternion.imJ_im,Quaternion.imK_im,zero_pow,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_add]
  ring

lemma unit_conjugate_re (q : SU2) (v : ℍ) : (quaternion q*v*star (quaternion q)).re=v.re := by
  have hq := Quaternion.star_mul_self (quaternion q)
  rw [normSq_quaternion] at hq
  calc
    _=(quaternion q*(v*star (quaternion q))).re := by rw [mul_assoc]
    _=((v*star (quaternion q))*quaternion q).re := real_mul_cycle _ _
    _=v.re := by rw [mul_assoc,hq];simp

lemma plus_im {n : ℕ} (U : Link 4 n → SU2) (δ : Fin 4) (f : Field n) (x : Site 4 n) :
    (plus U δ f x).im=plus U δ (fun y=>(f y).im) x := by
  simp only [plus,forward,Pi.sub_apply,Quaternion.im_sub,conjugate_im]

lemma energy_plus_faceChord_le {n : ℕ} (U : Link 4 n → SU2) (δ μ ν : Fin 4) :
    energy (plus U δ (faceChord U μ ν))≤
      energy (plus U δ (fun x=>(quaternion (faceAlong U x μ ν)).im))+4*planeQuartic U μ ν := by
  have hp (x : Site 4 n) : ‖plus U δ (faceChord U μ ν) x‖^2≤
      ‖plus U δ (fun y=>(quaternion (faceAlong U y μ ν)).im) x‖^2+
        2*potential (faceAlong U (x+step δ) μ ν)^2+2*potential (faceAlong U x μ ν)^2 := by
    have hr : (plus U δ (faceChord U μ ν) x).re=
        -(potential (faceAlong U (x+step δ) μ ν)-potential (faceAlong U x μ ν)) := by
      simp only [plus,Pi.sub_apply,forward,faceChord,unit_conjugate_re,Quaternion.re_sub,
        Quaternion.re_one,Thermal.potential_eq,scalar_eq_quaternion_re]
      ring
    have hi : (plus U δ (faceChord U μ ν) x).im=
        plus U δ (fun y=>(quaternion (faceAlong U y μ ν)).im) x := by
      rw [plus_im]
      simp only [faceChord,Quaternion.im_sub,Quaternion.im_one,sub_zero]
    rw [norm_sq_eq_real_im,hr,hi]
    nlinarith only [sq_nonneg (potential (faceAlong U (x+step δ) μ ν)+potential (faceAlong U x μ ν))]
  have h := sum_le_sum (fun x (_ : x∈(univ : Finset (Site 4 n)))=>hp x)
  simp only [sum_add_distrib,←mul_sum] at h
  have ht : (∑x : Site 4 n,potential (faceAlong U (x+step δ) μ ν)^2)=planeQuartic U μ ν :=
    Equiv.sum_comp (Equiv.addRight (step δ)) (fun x : Site 4 n=>potential (faceAlong U x μ ν)^2)
  rw [ht] at h
  change energy (plus U δ (faceChord U μ ν))≤
    energy (plus U δ (fun x=>(quaternion (faceAlong U x μ ν)).im))+
      2*planeQuartic U μ ν+2*planeQuartic U μ ν at h
  linarith only [h]

lemma quaternion_conjugate_chord (q g : SU2) :
    quaternion (g*q*g⁻¹)-1=quaternion g*(quaternion q-1)*star (quaternion g) := by
  have hg := Quaternion.self_mul_star (quaternion g)
  rw [normSq_quaternion] at hg
  simp only [quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star]
  noncomm_ring [hg]

lemma norm_sum_sq_le {ι : Type*} [Fintype ι] (f : ι → ℍ) :
    ‖∑i,f i‖^2≤(Fintype.card ι:ℝ)*∑i,‖f i‖^2 := by
  have h1 := (sq_le_sq₀ (norm_nonneg _) (sum_nonneg (fun _ _=>norm_nonneg _))).mpr
    (norm_sum_le (univ : Finset ι) f)
  have h2 := sq_sum_le_card_mul_sum_sq (s:=(univ : Finset ι)) (f:=fun i=>‖f i‖)
  simpa only [card_univ] using h1.trans h2

lemma norm_sum_fourth_le {ι : Type*} [Fintype ι] (f : ι → ℍ) :
    ‖∑i,f i‖^4≤(Fintype.card ι:ℝ)^3*∑i,‖f i‖^4 := by
  have h := norm_sum_sq_le f
  have hs := (sq_le_sq₀ (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg (fun _ _=>sq_nonneg _)))).mpr h
  have h2 := sq_sum_le_card_mul_sum_sq (s:=(univ : Finset ι)) (f:=fun i=>‖f i‖^2)
  simp only [card_univ,←pow_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (Fintype.card ι:ℝ))
  nlinarith only [hs,h3]

lemma energy_sum_le {n : ℕ} {ι : Type*} [Fintype ι] (f : ι → Field n) :
    energy (∑i,f i)≤(Fintype.card ι:ℝ)*∑i,energy (f i) := by
  have h := sum_le_sum (fun x (_ : x∈(univ : Finset (Site 4 n)))=>norm_sum_sq_le (fun i=>f i x))
  simp only [energy,Finset.sum_apply]
  simp only [←mul_sum] at h
  rwa [sum_comm] at h

lemma fourthEnergy_sum_le {n : ℕ} {ι : Type*} [Fintype ι] (f : ι → Field n) :
    fourthEnergy (∑i,f i)≤(Fintype.card ι:ℝ)^3*∑i,fourthEnergy (f i) := by
  have h := sum_le_sum (fun x (_ : x∈(univ : Finset (Site 4 n)))=>norm_sum_fourth_le (fun i=>f i x))
  simp only [fourthEnergy,Finset.sum_apply]
  simp only [←mul_sum] at h
  rwa [sum_comm] at h

lemma energy_smul {n : ℕ} (r : ℝ) (f : Field n) : energy (r • f)=r^2*energy f := by
  simp only [energy,Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,←mul_sum]

lemma fourthEnergy_smul {n : ℕ} (r : ℝ) (f : Field n) : fourthEnergy (r • f)=r^4*fourthEnergy f := by
  have h : |r|^4=r^4 := by
    calc
      _=(|r|^2)^2 := by ring
      _=(r^2)^2 := by rw [sq_abs]
      _=_ := by ring
  simp only [fourthEnergy,Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,h,←mul_sum]

lemma forward_smul {n : ℕ} (U : Link 4 n → SU2) (δ : Fin 4) (r : ℝ) (f : Field n) :
    forward U δ (r • f)=r • forward U δ f := by
  funext x
  simp only [forward,Pi.smul_apply,mul_smul_comm,smul_mul_assoc]

lemma forward_sum {n : ℕ} {ι : Type*} [Fintype ι] (U : Link 4 n → SU2) (δ : Fin 4) (f : ι → Field n) :
    forward U δ (∑i,f i)=∑i,forward U δ (f i) := by
  funext x
  simp only [forward,Finset.sum_apply,mul_sum,sum_mul]

lemma sum_restrict_le {n : ℕ} (f : Site 4 (doubleIndex n) → ℝ) (hf : ∀x,0≤f x) :
    (∑x : Site 4 n,f (doubleSite x))≤∑y,f y := by
  exact sum_le_sum_of_injOn (s:=(univ : Finset (Site 4 n))) (t:=univ)
    (f:=fun x=>f (doubleSite x)) (g:=f) doubleSite
    (fun _ _ _ _ h=>doubleSite_injective h) (subset_univ _)
    (fun _ _=>le_refl _) (fun x _ _=>hf x)

def evenSiteRestriction {n : ℕ} (f : Field (doubleIndex n)) : Field n := fun x=>f (doubleSite x)

lemma energy_restrict_le {n : ℕ} (f : Field (doubleIndex n)) : energy (evenSiteRestriction f)≤energy f :=
  sum_restrict_le (fun x=>‖f x‖^2) (fun _=>sq_nonneg _)

lemma fourthEnergy_restrict_le {n : ℕ} (f : Field (doubleIndex n)) :
    fourthEnergy (evenSiteRestriction f)≤fourthEnergy f :=
  sum_restrict_le (fun x=>‖f x‖^4) (fun _=>by positivity)

lemma forward_restrict {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (δ : Fin 4) (f : Field (doubleIndex n)) :
    forward (blockField U) δ (evenSiteRestriction f)=evenSiteRestriction (forward U δ (forward U δ f)) := by
  funext x
  simp only [forward,evenSiteRestriction,blockField,blockEdge_zero,blockEdge_one,
    doubleSite_add,doubleSite_step,quaternion_mul,star_mul,←add_assoc]
  noncomm_ring

lemma energy_plus_short_word_faceChord_le {n : ℕ} (U : Link 4 n → SU2) (δ μ ν : Fin 4)
    (ds : List (Fin 4)) (hds : ds.length≤6) :
    energy (plus U δ (transport U ds (faceChord U μ ν)))≤
      64*energy (plus U δ (faceChord U μ ν))+2560*quarticEnergy U := by
  have h := energy_plus_transport_le U δ ds (faceChord U μ ν)
  have h4 : fourthEnergy (faceChord U μ ν)≤4*quarticEnergy U := by
    rw [fourthEnergy_faceChord]
    exact mul_le_mul_of_nonneg_left (planeQuartic_le U μ ν) (by norm_num)
  have hpow : (2:ℝ)^ds.length≤64 := by
    calc
      _≤(2:ℝ)^6 := by gcongr <;> norm_num
      _=64 := by norm_num
  have hnQ : 0≤quarticEnergy U := sum_nonneg (fun _ _=>sq_nonneg _)
  have hnF := fourthEnergy_nonneg (faceChord U μ ν)
  have hnE := energy_nonneg (plus U δ (faceChord U μ ν))
  have hp := mul_le_mul_of_nonneg_right hpow (by positivity :
    0≤energy (plus U δ (faceChord U μ ν))+8*(quarticEnergy U+fourthEnergy (faceChord U μ ν)))
  linarith only [h,h4,hp,hnQ,hnF]

lemma norm_adjoint_sub_le (q r : SU2) (v : ℍ) :
    ‖quaternion q*v*star (quaternion q)-quaternion r*v*star (quaternion r)‖≤
      2*‖quaternion q-quaternion r‖*‖v‖ := by
  have he : quaternion q*v*star (quaternion q)-quaternion r*v*star (quaternion r)=
      (quaternion q-quaternion r)*v*star (quaternion q)+
        quaternion r*v*(star (quaternion q)-star (quaternion r)) := by noncomm_ring
  rw [he]
  have h := norm_add_le ((quaternion q-quaternion r)*v*star (quaternion q))
    (quaternion r*v*(star (quaternion q)-star (quaternion r)))
  have hs : ‖star (quaternion q)-star (quaternion r)‖=‖quaternion q-quaternion r‖ := by
    rw [←star_sub,Quaternion.norm_star]
  simp only [norm_mul,Quaternion.norm_star,norm_quaternion,one_mul,mul_one,hs] at h
  nlinarith only [h]

lemma norm_adjoint_sub_sq_le (q r : SU2) (v : ℍ) :
    ‖quaternion q*v*star (quaternion q)-quaternion r*v*star (quaternion r)‖^2≤
      2*‖quaternion q-quaternion r‖^4+2*‖v‖^4 := by
  have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_adjoint_sub_le q r v)
  nlinarith only [h,sq_nonneg (‖quaternion q-quaternion r‖^2-‖v‖^2)]

lemma energy_plus_le {n : ℕ} (U : Link 4 n → SU2) (δ : Fin 4) (f : Field n) :
    energy (plus U δ f)≤4*energy f := by
  have he : plus U δ f=forward U δ f+(-f) := by unfold plus;abel
  rw [he]
  have h := energy_add_le (forward U δ f) (-f)
  rw [energy_forward,energy_neg] at h
  linarith only [h]

lemma energy_plus_connection_le {n : ℕ} (V W : Link 4 n → SU2) (δ : Fin 4) (f : Field n) :
    energy (plus V δ f)≤2*energy (plus W δ f)+
      4*(∑l : Link 4 n,‖quaternion (V l)-quaternion (W l)‖^4)+4*fourthEnergy f := by
  have he : plus V δ f=plus W δ f+(forward V δ f-forward W δ f) := by unfold plus;abel
  rw [he]
  have h := energy_add_le (plus W δ f) (forward V δ f-forward W δ f)
  have hc := sum_le_sum (fun x (_ : x∈(univ : Finset (Site 4 n)))=>
    norm_adjoint_sub_sq_le (V (x,δ)) (W (x,δ)) (f (x+step δ)))
  simp only [sum_add_distrib,←mul_sum] at hc
  have ht : (∑x : Site 4 n,‖f (x+step δ)‖^4)=fourthEnergy f :=
    Equiv.sum_comp (Equiv.addRight (step δ)) (fun x : Site 4 n=>‖f x‖^4)
  rw [ht] at hc
  change energy (forward V δ f-forward W δ f)≤
    2*(∑x : Site 4 n,‖quaternion (V (x,δ))-quaternion (W (x,δ))‖^4)+2*fourthEnergy f at hc
  have hdir : (∑x : Site 4 n,‖quaternion (V (x,δ))-quaternion (W (x,δ))‖^4)≤
      ∑l : Link 4 n,‖quaternion (V l)-quaternion (W l)‖^4 := by
    rw [Fintype.sum_prod_type,sum_comm]
    exact single_le_sum (s:=(univ : Finset (Fin 4)))
      (f:=fun y : Fin 4=>∑x : Site 4 n,‖quaternion (V (x,y))-quaternion (W (x,y))‖^4)
      (fun _ _=>sum_nonneg (fun _ _=>by positivity)) (mem_univ δ)
  linarith only [h,hc,hdir]

def chordGradientEnergy {n : ℕ} (U : Link 4 n → SU2) : ℝ :=
  ∑δ : Fin 4,∑a : Plane 4,energy (plus U δ (faceChord U a.1.1 a.1.2))

lemma covariantCurvatureEnergy_le_chordGradient {n : ℕ} (U : Link 4 n → SU2) :
    covariantCurvatureEnergy U≤2*chordGradientEnergy U := by
  have him (δ μ ν : Fin 4) : energy (plus U δ (fun x=>(quaternion (faceAlong U x μ ν)).im))≤
      energy (plus U δ (faceChord U μ ν)) := by
    apply sum_le_sum
    intro x _
    have hi : (plus U δ (faceChord U μ ν) x).im=
        plus U δ (fun y=>(quaternion (faceAlong U y μ ν)).im) x := by
      rw [plus_im]
      simp only [faceChord,Quaternion.im_sub,Quaternion.im_one,sub_zero]
    have he := norm_sq_eq_real_im (plus U δ (faceChord U μ ν) x)
    rw [hi] at he
    nlinarith only [he,sq_nonneg (plus U δ (faceChord U μ ν) x).re]
  have hdir (a : Plane 4) (δ : Fin 4) :
      energy (plus U δ (fun x=>(quaternion (faceAlong U x a.1.1 a.1.2)).im))≤
        ∑μ : Fin 4,energy (plus U μ (faceChord U a.1.1 a.1.2)) := by
    refine (him δ a.1.1 a.1.2).trans ?_
    exact single_le_sum (s:=(univ : Finset (Fin 4)))
      (f:=fun μ : Fin 4=>energy (plus U μ (faceChord U a.1.1 a.1.2)))
      (fun _ _=>energy_nonneg _) (mem_univ δ)
  have he : covariantCurvatureEnergy U=∑a : Plane 4,
      (energy (plus U a.1.1 (fun x=>(quaternion (faceAlong U x a.1.1 a.1.2)).im))+
        energy (plus U a.1.2 (fun x=>(quaternion (faceAlong U x a.1.1 a.1.2)).im))) := by
    unfold covariantCurvatureEnergy
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [energy,plus_face,sum_add_distrib]
  rw [he]
  have h := sum_le_sum (fun a (_ : a∈(univ : Finset (Plane 4)))=>
    add_le_add (hdir a a.1.1) (hdir a a.1.2))
  simp only [←two_mul,←mul_sum] at h
  rw [sum_comm] at h
  exact h

lemma chordGradient_le_fullGradient {n : ℕ} (U : Link 4 n → SU2) :
    chordGradientEnergy U≤gradientEnergy U (curvature U)+16*quarticEnergy U := by
  have hg : (∑δ : Fin 4,∑a : Plane 4,
      energy (plus U δ (fun x=>(quaternion (faceAlong U x a.1.1 a.1.2)).im)))=
        gradientEnergy U (curvature U) := by
    unfold gradientEnergy
    apply sum_congr rfl
    intro δ _
    rw [WilsonMaxwellBlock.PathBlock.sum_plane_four]
    rfl
  have hq : (∑a : Plane 4,planeQuartic U a.1.1 a.1.2)=quarticEnergy U := by
    rw [WilsonMaxwellBlock.PathBlock.sum_plane_four,quarticEnergy_eq_planes]
  have h := sum_le_sum (fun δ (_ : δ∈(univ : Finset (Fin 4)))=>
    sum_le_sum (fun a (_ : a∈(univ : Finset (Plane 4)))=>energy_plus_faceChord_le U δ a.1.1 a.1.2))
  simp only [sum_add_distrib,←mul_sum,hq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [hg] at h
  change chordGradientEnergy U≤gradientEnergy U (curvature U)+4*(4*quarticEnergy U) at h
  linarith only [h]

lemma wilsonForceEnergy_le_chordGradient {n : ℕ} (U : Link 4 n → SU2) :
    wilsonForceEnergy U≤6*chordGradientEnergy U := by
  have h := wilsonForceEnergy_le_covariantCurvature U
  have hc := covariantCurvatureEnergy_le_chordGradient U
  linarith only [h,hc]

end Mettapedia.QuantumTheory.YangMills.WilsonCovariantEnergy
