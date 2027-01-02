import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHessian
import Mettapedia.QuantumTheory.YangMills.SU2WilsonQuarticModes
import Mettapedia.QuantumTheory.YangMills.MaxwellAveragedSoft
import Mathlib.Analysis.Calculus.Taylor
/-!
# Leading response of the actual polar-averaged SU(2) block

The polar direction of the actual sixteen-path quaternion mean defines the
classically aligned block wherever that mean is nonzero. At zero an arbitrary
identity value makes the map total; gauge covariance is asserted only in the
regular sector. The normalized stochastic kernel remains defined at zero.

Arbitrary common vanishing scales transport through the actual ordered paths
and polar map. Wilson energy has leading coefficient one half of the complete
three-color Maxwell energy. Pure gradient first tangents have the full ordered
second tangent [phi(x),phi(y)]/2 after an exact gauge change. Their fourth-order
Wilson coefficient does not increase under any finite number of blocks. A
nonzero witness retains commutator curvature invisible to the linear curl.

For actual finite Haar-history configurations, every soft mismatch has the
exact squared-distance identity, including at zero centers. The leading
classical history cost retains alpha/(alpha+32), independently of depth and
volume, for every positive alpha. All intermediate mismatches are included.
The history predicate records actual rescaled quaternion limits, not a supplied
bound on the classical action.

Each limit is taken after fixing the finite volume, depth and fields. These
statements provide no uniform finite-field radius, summable nonlinear remainder,
large-field barrier, or estimate of the integrated Haar free energy. In
particular finitely many leading responses do not give all-order RG closure.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Finset
open scoped Classical Quaternion Topology
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedJets
open SU2WilsonBlockPilot SU2WilsonCoordinates
local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q := by simpa only [star_trivial] using Quaternion.star_smul r q

def polar (q : ℍ) : SU2 :=
  if h : q=0 then 1 else sphereHomeomorph.symm
    ⟨‖q‖⁻¹ • q,by
      rw [Metric.mem_sphere,dist_eq_norm,sub_zero,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr h)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

lemma quaternion_polar {q : ℍ} (h : q≠0) : quaternion (polar q)=‖q‖⁻¹ • q := by
  unfold polar
  rw [dite_eq_right h]
  exact congrArg Subtype.val (sphereHomeomorph.apply_symm_apply _)

lemma polar_one : polar 1=1 := by
  apply quaternion_injective
  rw [quaternion_polar one_ne_zero,quaternion_one,norm_one,inv_one,one_smul]

def scaled (r : ℝ) (q : ℍ) : ℍ := r⁻¹ • (q-1)

lemma scaled_mul (r : ℝ) (p q : ℍ) :
    scaled r (p*q)=scaled r p+scaled r q+r • (scaled r p*scaled r q) := by
  by_cases hr : r=0
  · simp [scaled,hr]
  · have he : p*q-1=(p-1)+(q-1)+(p-1)*(q-1) := by noncomm_ring
    simp only [scaled,he,smul_add,smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [show r*(r⁻¹*r⁻¹)=r⁻¹ by field_simp]

lemma scaled_star (r : ℝ) (q : ℍ) : scaled r (star q)=star (scaled r q) := by
  simp only [scaled,star_smul,star_sub,star_one,star_trivial]

lemma recover_scaled {r : ℝ} (hr : r≠0) (q : ℍ) : r • scaled r q=q-1 := by
  simp only [scaled,smul_smul,mul_inv_cancel₀ hr,one_smul]

lemma recover_scaled_add {r : ℝ} (hr : r≠0) (q : ℍ) : 1+r • scaled r q=q := by
  rw [recover_scaled hr]
  abel

lemma tendsto_curve {ι : Type*} {l : Filter ι} {r : ι → ℝ} {q : ι → ℍ} {D : ℍ}
    (hr : Tendsto r l (𝓝 0)) (hne : ∀ᶠ t in l,r t≠0)
    (hq : Tendsto (fun t => scaled (r t) (q t)) l (𝓝 D)) :
    Tendsto q l (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℍ))).add (hr.smul hq)
  simp only [zero_smul,add_zero] at h
  apply h.congr'
  filter_upwards [hne] with t ht
  exact recover_scaled_add ht (q t)

lemma tendsto_scaled_mul {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    {p q : ι → ℍ} {P Q : ℍ} (hr : Tendsto r l (𝓝 0))
    (hp : Tendsto (fun t => scaled (r t) (p t)) l (𝓝 P))
    (hq : Tendsto (fun t => scaled (r t) (q t)) l (𝓝 Q)) :
    Tendsto (fun t => scaled (r t) (p t*q t)) l (𝓝 (P+Q)) := by
  have h := (hp.add hq).add (hr.smul (hp.mul hq))
  simp only [zero_smul,add_zero] at h
  simpa only [scaled_mul] using h

lemma norm_curve_identity (q : ℍ) :
    ‖q‖^2=1+2*(q-1).re+‖q-1‖^2 := by
  have h := norm_sub_sq_real q (1:ℍ)
  rw [norm_one,one_pow,SU2WilsonAveragedHessian.inner_right_one] at h
  simp only [Quaternion.re_sub,Quaternion.re_one]
  linarith

lemma scaled_norm_identity {r : ℝ} (hr : r≠0) (q : ℍ) :
    r⁻¹*(‖q‖-1)=
      (2*(scaled r q).re+r*‖scaled r q‖^2)/(‖q‖+1) := by
  have h := norm_curve_identity q
  have hn : ‖q‖+1≠0 := by positivity
  have hrec := recover_scaled hr q
  have hre := congrArg (fun a : ℍ => a.re) hrec
  have hnorm := congrArg (fun a : ℍ => ‖a‖^2) hrec
  simp only [Quaternion.re_smul,smul_eq_mul] at hre
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hnorm
  field_simp
  nlinarith

lemma tendsto_scaled_norm {ι : Type*} {l : Filter ι} {r : ι → ℝ} {q : ι → ℍ} {D : ℍ}
    (hr : Tendsto r l (𝓝 0)) (hne : ∀ᶠ t in l,r t≠0)
    (hq : Tendsto (fun t => scaled (r t) (q t)) l (𝓝 D)) :
    Tendsto (fun t => (r t)⁻¹*(‖q t‖-1)) l (𝓝 D.re) := by
  have hc := tendsto_curve hr hne hq
  have hd := Quaternion.continuous_re.continuousAt.tendsto.comp hq
  have hnum := ((tendsto_const_nhds (x := (2:ℝ))).mul hd).add (hr.mul (hq.norm.pow 2))
  have hden := hc.norm.add (tendsto_const_nhds (x := (1:ℝ)))
  have h := hnum.div hden (show ‖(1:ℍ)‖+1≠0 by norm_num)
  simp only [zero_mul,add_zero,norm_one] at h
  have he : 2*D.re/(1+1)=D.re := by ring
  rw [he] at h
  apply h.congr'
  filter_upwards [hne] with t ht
  exact (scaled_norm_identity ht (q t)).symm

lemma scaled_polar_identity (r : ℝ) {q : ℍ} (hq : q≠0) :
    scaled r (quaternion (polar q))=
      ‖q‖⁻¹ • (scaled r q-(r⁻¹*(‖q‖-1)) • (1:ℍ)) := by
  rw [quaternion_polar hq]
  have hn := norm_ne_zero_iff.mpr hq
  unfold scaled
  simp only [smul_sub,smul_smul]
  have he : ‖q‖⁻¹*(r⁻¹*(‖q‖-1))=r⁻¹-‖q‖⁻¹*r⁻¹ := by
    field_simp
  rw [he,sub_smul]
  module

lemma tendsto_scaled_polar {ι : Type*} {l : Filter ι} {r : ι → ℝ} {q : ι → ℍ} {D : ℍ}
    (hr : Tendsto r l (𝓝 0)) (hne : ∀ᶠ t in l,r t≠0)
    (hq : Tendsto (fun t => scaled (r t) (q t)) l (𝓝 D)) (hD : D.re=0) :
    Tendsto (fun t => scaled (r t) (quaternion (polar (q t)))) l (𝓝 D) := by
  have hc := tendsto_curve hr hne hq
  have hnorm := tendsto_scaled_norm hr hne hq
  have hd := hc.norm.inv₀ (show ‖(1:ℍ)‖≠0 by norm_num)
  have h := hd.smul (hq.sub (hnorm.smul_const (1:ℍ)))
  simp only [hD,zero_smul,sub_zero,norm_one,inv_one,one_smul] at h
  have hqne : ∀ᶠ t in l,q t≠0 := hc.eventually (eventually_ne_nhds one_ne_zero)
  apply h.congr'
  filter_upwards [hne,hqne] with t ht hqt
  exact (scaled_polar_identity (r t) hqt).symm

open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonAveragedPaths SU2WilsonAveragedLinearization

lemma tendsto_scaled_walk {ι : Type*} {𝓕 : Filter ι} {r : ι → ℝ}
    {n : ℕ} (U : ι → Link 4 n → SU2) (D : Link 4 n → ℍ)
    (hr : Tendsto r 𝓕 (𝓝 0))
    (hU : ∀e,Tendsto (fun t => scaled (r t) (quaternion (U t e))) 𝓕 (𝓝 (D e)))
    (x : Site 4 n) (ds : List (Fin 4)) :
    Tendsto (fun t => scaled (r t) (quaternion (walk (U t) x ds))) 𝓕
      (𝓝 (walkSum D x ds)) := by
  induction ds generalizing x with
  | nil => simpa only [walk,walkSum,quaternion_one,scaled,sub_self,smul_zero] using
      (tendsto_const_nhds (x := (0:ℍ)))
  | cons μ ds ih =>
    simpa only [walk,walkSum,quaternion_mul] using
      tendsto_scaled_mul hr (hU (x,μ)) (ih (x+step μ))

lemma tendsto_scaled_path {ι : Type*} {𝓕 : Filter ι} {r : ι → ℝ}
    {n : ℕ} (U : ι → Link 4 (doubleIndex n) → SU2) (D : Link 4 (doubleIndex n) → ℍ)
    (hr : Tendsto r 𝓕 (𝓝 0))
    (hU : ∀e,Tendsto (fun t => scaled (r t) (quaternion (U t e))) 𝓕 (𝓝 (D e)))
    (hD : ∀e,star (D e) = -D e) (l : Link 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
    Tendsto (fun t => scaled (r t) (quaternion (path (U t) l ε))) 𝓕
      (𝓝 (pathSum D l ε)) := by
  have hc (x : Site 4 n) : Tendsto
      (fun t => scaled (r t) (quaternion (connector (U t) x ε))) 𝓕
      (𝓝 (gaugePotential D (MaxwellAveragedBlock.cellPoint x ε))) := by
    simpa only [connector,walkSum_connector] using
      tendsto_scaled_walk U D hr hU (doubleSite x) (directions ε)
  have hs0 := (starL' ℝ : ℍ ≃L[ℝ] ℍ).continuous.continuousAt.tendsto.comp (hc (l.1+step l.2))
  have hs : Tendsto
      (fun t => scaled (r t) (star (quaternion (connector (U t) (l.1+step l.2) ε)))) 𝓕
      (𝓝 (-gaugePotential D (MaxwellAveragedBlock.cellPoint (l.1+step l.2) ε))) := by
    simpa only [Function.comp_def,starL'_apply,←scaled_star,star_gaugePotential D hD] using hs0
  have h := tendsto_scaled_mul hr
    (tendsto_scaled_mul hr (tendsto_scaled_mul hr (hc l.1)
      (hU (MaxwellAveragedBlock.cellPoint l.1 ε,l.2)))
      (hU (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2))) hs
  simpa only [path,quaternion_mul,quaternion_inv_star,pathSum,walkSum_connector,sub_eq_add_neg] using h

lemma scaled_mean (r : ℝ) {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (l : Link 4 n) :
    scaled r (mean U l)=(1/16:ℝ) • ∑ ε : MaxwellAveragedBlock.Cell 4,
      scaled r (quaternion (path U l ε)) := by
  simp only [scaled,mean,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Finset.smul_sum,smul_sub,smul_smul]
  norm_num only [MaxwellAveragedBlock.Cell,Fintype.card_fun,Fintype.card_fin] at *
  simp only [←Nat.cast_smul_eq_nsmul ℝ,smul_smul,←Finset.smul_sum]
  module

lemma tendsto_scaled_mean {ι : Type*} {𝓕 : Filter ι} {r : ι → ℝ}
    {n : ℕ} (U : ι → Link 4 (doubleIndex n) → SU2) (A : Link 4 (doubleIndex n) → Vector)
    (hr : Tendsto r 𝓕 (𝓝 0))
    (hU : ∀e,Tendsto (fun t => scaled (r t) (quaternion (U t e))) 𝓕 (𝓝 (imaginary (A e))))
    (l : Link 4 n) :
    Tendsto (fun t => scaled (r t) (mean (U t) l)) 𝓕 (𝓝 (imaginary (colorBlock A l))) := by
  have h := (tendsto_finsetSum univ (fun ε _ => tendsto_scaled_path U
    (fun e => imaginary (A e)) hr hU (fun e => SU2WilsonAveragedHessian.imaginary_star (A e)) l ε)).const_smul (1/16:ℝ)
  simpa only [←scaled_mean,←tangentMean_imaginary,tangentMean] using h

def block {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) : Link 4 n → SU2 :=
  fun l => polar (mean U l)

lemma tendsto_scaled_block {ι : Type*} {𝓕 : Filter ι} {r : ι → ℝ}
    {n : ℕ} (U : ι → Link 4 (doubleIndex n) → SU2) (A : Link 4 (doubleIndex n) → Vector)
    (hr : Tendsto r 𝓕 (𝓝 0)) (hne : ∀ᶠ t in 𝓕,r t≠0)
    (hU : ∀e,Tendsto (fun t => scaled (r t) (quaternion (U t e))) 𝓕 (𝓝 (imaginary (A e))))
    (l : Link 4 n) :
    Tendsto (fun t => scaled (r t) (quaternion (block (U t) l))) 𝓕
      (𝓝 (imaginary (colorBlock A l))) :=
  tendsto_scaled_polar hr hne (tendsto_scaled_mean U A hr hU l) (imaginary_re _)

lemma tendsto_scaled_holonomy {ι : Type*} {𝓕 : Filter ι} {r : ι → ℝ}
    {n : ℕ} (U : ι → Link 4 n → SU2) (A : Link 4 n → Vector)
    (hr : Tendsto r 𝓕 (𝓝 0))
    (hU : ∀e,Tendsto (fun t => scaled (r t) (quaternion (U t e))) 𝓕 (𝓝 (imaginary (A e))))
    (p : Plaquette 4 n) :
    Tendsto (fun t => scaled (r t) (quaternion (holonomy (fun i => U t (linkAt p i))))) 𝓕
      (𝓝 (imaginary (curl A p))) := by
  have hs (i : Fin 4) : Tendsto
      (fun t => scaled (r t) (star (quaternion (U t (linkAt p i))))) 𝓕
      (𝓝 (-imaginary (A (linkAt p i)))) := by
    have h := (starL' ℝ : ℍ ≃L[ℝ] ℍ).continuous.continuousAt.tendsto.comp (hU (linkAt p i))
    simpa only [Function.comp_def,starL'_apply,←scaled_star,SU2WilsonAveragedHessian.imaginary_star] using h
  have h := tendsto_scaled_mul hr
    (tendsto_scaled_mul hr (tendsto_scaled_mul hr (hU (linkAt p 0)) (hU (linkAt p 1))) (hs 2)) (hs 3)
  have he : imaginary (A (linkAt p 0))+imaginary (A (linkAt p 1))+
      -imaginary (A (linkAt p 2))+-imaginary (A (linkAt p 3))=imaginary (curl A p) := by
    simp [curl,curlAt,linkAt,map_add,sub_eq_add_neg]
  simpa only [holonomy,quaternion_mul,quaternion_inv_star,he] using h

lemma scaled_potential {r : ℝ} (hr : r≠0) (q : SU2) :
    SU2WilsonBlockIntegration.potential q/r^2=(1/2:ℝ)*‖scaled r (quaternion q)‖^2 := by
  rw [scaled,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,norm_quaternion_sub_one_sq]
  field_simp

theorem tendsto_action_scaled {ι : Type*} {𝓕 : Filter ι} {r : ι → ℝ}
    {n : ℕ} (U : ι → Link 4 n → SU2) (A : Link 4 n → Vector)
    (hr : Tendsto r 𝓕 (𝓝 0)) (hne : ∀ᶠ t in 𝓕,r t≠0)
    (hU : ∀e,Tendsto (fun t => scaled (r t) (quaternion (U t e))) 𝓕 (𝓝 (imaginary (A e)))) :
    Tendsto (fun t => SU2WilsonAssembly.ScaleTwo.totalAction n (U t)/(r t)^2) 𝓕
      (𝓝 ((1/2:ℝ)*∑ p : Plaquette 4 n,‖curl A p‖^2)) := by
  have hp (p : Plaquette 4 n) : Tendsto
      (fun t => SU2WilsonBlockIntegration.potential (holonomy (fun i => U t (linkAt p i)))/(r t)^2) 𝓕
      (𝓝 ((1/2:ℝ)*‖curl A p‖^2)) := by
    have h := ((tendsto_scaled_holonomy U A hr hU p).norm.pow 2).const_mul (1/2:ℝ)
    rw [norm_imaginary] at h
    apply h.congr'
    filter_upwards [hne] with t ht
    exact (scaled_potential ht _).symm
  have h := tendsto_finsetSum univ (fun p _ => hp p)
  simpa only [SU2WilsonAssembly.ScaleTwo.totalAction_apply,sum_div,←mul_sum] using h

def iterate (n : ℕ) : (j : ℕ) → (Link 4 (scaleIndex n j) → SU2) → Link 4 n → SU2
  | 0,U => U
  | j+1,U => iterate n j (block U)

def iterateColor (n : ℕ) : (j : ℕ) → (Link 4 (scaleIndex n j) → Vector) → Link 4 n → Vector
  | 0,A => A
  | j+1,A => iterateColor n j (colorBlock A)

theorem tendsto_scaled_iterate {ι : Type*} {𝓕 : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r 𝓕 (𝓝 0)) (hne : ∀ᶠ t in 𝓕,r t≠0) (n : ℕ) :
    ∀ j (U : ι → Link 4 (scaleIndex n j) → SU2) (A : Link 4 (scaleIndex n j) → Vector),
      (∀e,Tendsto (fun t => scaled (r t) (quaternion (U t e))) 𝓕 (𝓝 (imaginary (A e)))) →
      ∀l,Tendsto (fun t => scaled (r t) (quaternion (iterate n j (U t) l))) 𝓕
        (𝓝 (imaginary (iterateColor n j A l))) := by
  intro j
  induction j with
  | zero => intro U A hU l;exact hU l
  | succ j ih =>
    intro U A hU l
    exact ih (fun t => block (U t)) (colorBlock A) (tendsto_scaled_block U A hr hne hU) l

theorem tendsto_iterated_action_scaled {ι : Type*} {𝓕 : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r 𝓕 (𝓝 0)) (hne : ∀ᶠ t in 𝓕,r t≠0)
    (n j : ℕ) (U : ι → Link 4 (scaleIndex n j) → SU2) (A : Link 4 (scaleIndex n j) → Vector)
    (hU : ∀e,Tendsto (fun t => scaled (r t) (quaternion (U t e))) 𝓕 (𝓝 (imaginary (A e)))) :
    Tendsto (fun t => SU2WilsonAssembly.ScaleTwo.totalAction n (iterate n j (U t))/(r t)^2) 𝓕
      (𝓝 ((1/2:ℝ)*∑p : Plaquette 4 n,‖curl (iterateColor n j A) p‖^2)) :=
  tendsto_action_scaled _ _ hr hne (tendsto_scaled_iterate hr hne n j U A hU)

lemma norm_curl_eq_color_sum {n : ℕ} (A : Link 4 n → Vector) (p : Plaquette 4 n) :
    ‖curl A p‖^2=∑c : Fin 3,(curl (fun e => A e c) p)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

lemma curl_energy_eq_color_sum {n : ℕ} (A : Link 4 n → Vector) :
    (∑p : Plaquette 4 n,‖curl A p‖^2)=
      ∑c : Fin 3,MaxwellAveragedBlock.energy (fun e => A e c) := by
  simp_rw [norm_curl_eq_color_sum]
  rw [sum_comm]
  rfl

lemma energy_anchored_block_le {n : ℕ} (A : Link 4 (doubleIndex n) → ℝ) :
    MaxwellAveragedBlock.energy (MaxwellAveragedGap.block A)≤MaxwellAveragedBlock.energy A := by
  have he : MaxwellAveragedGap.rooted A=A+gradient (-gaugePotential A) := by
    funext l
    simp only [MaxwellAveragedGap.rooted,Pi.sub_apply,Pi.add_apply,gradient,Pi.neg_apply]
    ring
  rw [MaxwellAveragedGap.block,he]
  have h := MaxwellAveragedBlock.energy_block_le (MaxwellAveragedGap.rooted A)
  rw [he,MaxwellAveragedBlock.energy_add_gradient] at h
  exact h

lemma curl_energy_colorBlock_le {n : ℕ} (A : Link 4 (doubleIndex n) → Vector) :
    (∑p : Plaquette 4 n,‖curl (colorBlock A) p‖^2)≤
      ∑p : Plaquette 4 (doubleIndex n),‖curl A p‖^2 := by
  simp_rw [curl_energy_eq_color_sum]
  apply sum_le_sum
  intro c _
  have he : (fun e => colorBlock A e c)=MaxwellAveragedGap.block (fun e => A e c) :=
    funext (fun e => colorBlock_apply A e c)
  rw [he]
  exact energy_anchored_block_le _

theorem curl_energy_iterate_le (n : ℕ) :
    ∀ j (A : Link 4 (scaleIndex n j) → Vector),
      (∑p : Plaquette 4 n,‖curl (iterateColor n j A) p‖^2)≤
        ∑p : Plaquette 4 (scaleIndex n j),‖curl A p‖^2 := by
  intro j
  induction j with
  | zero => intro A;exact le_rfl
  | succ j ih =>
    intro A
    exact (ih (colorBlock A)).trans (curl_energy_colorBlock_le A)

theorem exists_scaled_action_limit_le {ι : Type*} {𝓕 : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r 𝓕 (𝓝 0)) (hne : ∀ᶠ t in 𝓕,r t≠0)
    (n j : ℕ) (U : ι → Link 4 (scaleIndex n j) → SU2) (A : Link 4 (scaleIndex n j) → Vector)
    (hU : ∀e,Tendsto (fun t => scaled (r t) (quaternion (U t e))) 𝓕 (𝓝 (imaginary (A e)))) :
    ∃c : ℝ,c≤(1/2:ℝ)*∑p : Plaquette 4 (scaleIndex n j),‖curl A p‖^2 ∧
      Tendsto (fun t => SU2WilsonAssembly.ScaleTwo.totalAction n (iterate n j (U t))/(r t)^2) 𝓕 (𝓝 c) :=
  ⟨_,mul_le_mul_of_nonneg_left (curl_energy_iterate_le n j A) (by norm_num),
    tendsto_iterated_action_scaled hr hne n j U A hU⟩

lemma tendsto_scaled_second {f : ℝ → ℍ} (hf : ContDiff ℝ 2 f)
    (h0 : f 0=1) (h1 : deriv f 0=0) :
    Tendsto (fun t : ℝ => scaled (t^2) (f t)) (𝓝[≠] (0:ℝ))
      (𝓝 ((1/2:ℝ) • deriv (deriv f) 0)) := by
  have h := taylor_tendsto (f:=f) (n:=2) (s:=Set.univ) (x₀:=0)
    convex_univ (Set.mem_univ _) hf.contDiffOn
  simp only [nhdsWithin_univ,taylorWithinEval_succ,taylor_within_zero_eval,
    iteratedDerivWithin_univ,iteratedDeriv_succ,iteratedDeriv_zero,h0,h1,
    Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,Nat.cast_zero,
    sub_zero] at h
  norm_num at h
  have hs : 𝓝[≠] (0:ℝ)≤𝓝 (0:ℝ) := nhdsWithin_le_nhds
  have hh := (h.mono_left hs).add
    (tendsto_const_nhds (x := (1/2:ℝ) • deriv (deriv f) 0))
  simp only [zero_add] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t≠0 := ht
  have hpow : t^2≠0 := pow_ne_zero 2 ht0
  simp only [scaled,smul_sub,smul_add,smul_smul]
  have he : (t^2)⁻¹*((1/2:ℝ)*t^2)=1/2 := by field_simp
  rw [he]
  module

lemma hasDerivAt_deriv_mul (f g : ℝ → ℍ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    {a b : ℍ} (hff : HasDerivAt (deriv f) a 0) (hgg : HasDerivAt (deriv g) b 0) :
    HasDerivAt (deriv (fun t => f t*g t))
      ((a*g 0+deriv f 0*deriv g 0)+(deriv f 0*deriv g 0+f 0*b)) 0 := by
  have he : deriv (fun t => f t*g t)=(fun t => deriv f t*g t+f t*deriv g t) :=
    funext (fun t => ((hf t).hasDerivAt.mul (hg t).hasDerivAt).deriv)
  rw [he]
  exact (hff.mul (hg 0).hasDerivAt).add ((hf 0).hasDerivAt.mul hgg)

lemma hasDerivAt_deriv_exp_smul (X : ℍ) :
    HasDerivAt (deriv (fun t : ℝ => NormedSpace.exp (t • X))) (X*X) 0 := by
  have he : deriv (fun t : ℝ => NormedSpace.exp (t • X))=(fun t => NormedSpace.exp (t • X)*X) :=
    funext (fun t => (hasDerivAt_exp_smul_const X t).deriv)
  rw [he]
  simpa only [zero_smul,NormedSpace.exp_zero,one_mul] using
    (hasDerivAt_exp_smul_const X (0:ℝ)).mul_const X

def gradientGaugeCurve (a b : Vector) (t : ℝ) : SU2 :=
  expChart (t • a)*expChart (t • (b-a))*expChart (t • (-b))

lemma quaternion_gradientGaugeCurve (a b : Vector) (t : ℝ) :
    quaternion (gradientGaugeCurve a b t)=
      NormedSpace.exp (t • imaginary a)*NormedSpace.exp (t • (imaginary b-imaginary a))*
        NormedSpace.exp (t • (-imaginary b)) := by
  simp only [gradientGaugeCurve,quaternion_mul,quaternion_expChart,map_smul,map_sub,map_neg]

lemma gradientGaugeCurve_first (a b : Vector) :
    deriv (fun t => quaternion (gradientGaugeCurve a b t)) 0=0 := by
  have h := ((hasDerivAt_exp_smul_const (imaginary a) (0:ℝ)).mul
    (hasDerivAt_exp_smul_const (imaginary b-imaginary a) (0:ℝ))).mul
    (hasDerivAt_exp_smul_const (-imaginary b) (0:ℝ))
  have hd := h.deriv
  simp only [Pi.mul_apply,zero_smul,NormedSpace.exp_zero,one_mul,mul_one] at hd
  have he : imaginary a+(imaginary b-imaginary a)+-imaginary b=0 := by abel
  rw [he] at hd
  have hfun : (((fun u : ℝ => NormedSpace.exp (u • imaginary a))*
      (fun u => NormedSpace.exp (u • (imaginary b-imaginary a))))*
      (fun u => NormedSpace.exp (u • (-imaginary b))))=
      (fun t => quaternion (gradientGaugeCurve a b t)) := by
    funext t
    simp only [Pi.mul_apply,quaternion_gradientGaugeCurve]
  rw [hfun] at hd
  exact hd

lemma gradientGaugeCurve_second (a b : Vector) :
    deriv (deriv (fun t => quaternion (gradientGaugeCurve a b t))) 0=
      imaginary a*imaginary b-imaginary b*imaginary a := by
  let X := imaginary a
  let Y := imaginary b-imaginary a
  let Z := -imaginary b
  let f : ℝ → ℍ := fun t => NormedSpace.exp (t • X)
  let g : ℝ → ℍ := fun t => NormedSpace.exp (t • Y)
  let fZ : ℝ → ℍ := fun t => NormedSpace.exp (t • Z)
  have hf := differentiable_exp_smul_const ℝ X
  have hg := differentiable_exp_smul_const ℝ Y
  have hh := differentiable_exp_smul_const ℝ Z
  have hfg := hasDerivAt_deriv_mul f g hf hg (hasDerivAt_deriv_exp_smul X) (hasDerivAt_deriv_exp_smul Y)
  have hsecond := hasDerivAt_deriv_mul (fun t => f t*g t) fZ (hf.mul hg) hh hfg (hasDerivAt_deriv_exp_smul Z)
  have hd := hsecond.deriv
  have hdf : deriv f 0=X := by simpa [f] using (hasDerivAt_exp_smul_const X (0:ℝ)).deriv
  have hdg : deriv g 0=Y := by simpa [g] using (hasDerivAt_exp_smul_const Y (0:ℝ)).deriv
  have hdh : deriv fZ 0=Z := by simpa [fZ] using (hasDerivAt_exp_smul_const Z (0:ℝ)).deriv
  have hdfg : deriv (fun t => f t*g t) 0=X+Y := by
    have hfun : f*g=(fun t => f t*g t) := by funext t;rfl
    have hm := ((hf 0).hasDerivAt.mul (hg 0).hasDerivAt).deriv
    rw [hfun] at hm
    simpa only [Pi.mul_apply,hdf,hdg,f,g,zero_smul,NormedSpace.exp_zero,one_mul,mul_one] using
      hm
  simp only [hdf,hdg,hdh,hdfg,f,g,fZ,zero_smul,NormedSpace.exp_zero,one_mul,mul_one] at hd
  have he : (fun t => quaternion (gradientGaugeCurve a b t))=(fun t => f t*g t*fZ t) := by
    funext t
    exact quaternion_gradientGaugeCurve a b t
  rw [he,hd]
  dsimp only [X,Y,Z]
  noncomm_ring

def commutatorColor (a b : Vector) : Vector :=
  vectorL (imaginary a*imaginary b-imaginary b*imaginary a)

lemma imaginary_commutatorColor (a b : Vector) :
    imaginary (commutatorColor a b)=imaginary a*imaginary b-imaginary b*imaginary a := by
  rw [commutatorColor,imaginary_vectorL]
  apply Quaternion.ext
  · simp only [Quaternion.re_im,Quaternion.re_sub,Quaternion.re_mul]
    ring
  · rfl
  · rfl
  · rfl

lemma gradientGaugeCurve_scaled (a b : Vector) :
    Tendsto (fun t : ℝ => scaled (t^2) (quaternion (gradientGaugeCurve a b t))) (𝓝[≠] (0:ℝ))
      (𝓝 (imaginary ((1/2:ℝ) • commutatorColor a b))) := by
  have hc : ContDiff ℝ 2 (fun t => quaternion (gradientGaugeCurve a b t)) := by
    simpa only [gradientGaugeCurve,quaternion_mul] using
      (((SU2WilsonAveragedHessian.contDiff_expChart a).mul
        (SU2WilsonAveragedHessian.contDiff_expChart (b-a))).mul
        (SU2WilsonAveragedHessian.contDiff_expChart (-b)))
  have h0 : quaternion (gradientGaugeCurve a b 0)=1 := by
    simp only [gradientGaugeCurve,zero_smul,expChart_zero,one_mul,quaternion_one]
  have h := tendsto_scaled_second hc h0 (gradientGaugeCurve_first a b)
  simpa only [gradientGaugeCurve_second,map_smul,imaginary_commutatorColor] using h

lemma expChart_neg (a : Vector) : expChart (-a)=(expChart a)⁻¹ := by
  apply quaternion_injective
  rw [quaternion_inv_star,quaternion_expChart,quaternion_expChart,NormedSpace.star_exp,
    SU2WilsonAveragedHessian.imaginary_star,map_neg]

def gradientCurve {n : ℕ} (φ : Site 4 n → Vector) (t : ℝ) : Link 4 n → SU2 :=
  fun e => gradientGaugeCurve (φ e.1) (φ (e.1+step e.2)) t

def gradientSecond {n : ℕ} (φ : Site 4 n → Vector) : Link 4 n → Vector :=
  fun e => (1/2:ℝ) • commutatorColor (φ e.1) (φ (e.1+step e.2))

lemma gradientCurve_eq_gauge {n : ℕ} (φ : Site 4 n → Vector) (t : ℝ) :
    gradientCurve φ t=WilsonDyadicGeometry.gaugeAct (fun x => expChart (t • φ x))
      (fun e => expChart (t • gradient φ e)) := by
  funext e
  simp only [gradientCurve,gradientGaugeCurve,WilsonDyadicGeometry.gaugeAct,gradient]
  rw [show t • (-φ (e.1+step e.2))= -(t • φ (e.1+step e.2)) from smul_neg _ _]
  rw [expChart_neg]

lemma gradientCurve_action {n : ℕ} (φ : Site 4 n → Vector) (t : ℝ) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (gradientCurve φ t)=
      SU2WilsonAssembly.ScaleTwo.totalAction n (fun e => expChart (t • gradient φ e)) := by
  rw [gradientCurve_eq_gauge,SU2WilsonAssembly.ScaleTwo.totalAction_gauge]

lemma squareScale_tendsto : Tendsto (fun t : ℝ => t^2) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t) (𝓝[≠] (0:ℝ)) (𝓝 (0:ℝ)) := nhdsWithin_le_nhds
  simpa only [zero_pow (by decide : 2≠0)] using h.pow 2

lemma squareScale_ne : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ),t^2≠0 := by
  have h : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ),t≠0 := self_mem_nhdsWithin
  exact h.mono (fun _ ht => pow_ne_zero 2 ht)

theorem gradient_quartic_limit {n : ℕ} (φ : Site 4 n → Vector) :
    Tendsto (fun t : ℝ => SU2WilsonAssembly.ScaleTwo.totalAction n
      (fun e => expChart (t • gradient φ e))/t^4) (𝓝[≠] (0:ℝ))
      (𝓝 ((1/2:ℝ)*∑p : Plaquette 4 n,‖curl (gradientSecond φ) p‖^2)) := by
  have h := tendsto_action_scaled (gradientCurve φ) (gradientSecond φ)
    squareScale_tendsto squareScale_ne (fun e => gradientGaugeCurve_scaled _ _)
  simpa only [gradientCurve_action,←pow_mul] using h

theorem gradient_quartic_block_limit (n j : ℕ) (φ : Site 4 (scaleIndex n j) → Vector) :
    ∃c : ℝ,c≤(1/2:ℝ)*∑p : Plaquette 4 (scaleIndex n j),‖curl (gradientSecond φ) p‖^2 ∧
      Tendsto (fun t : ℝ => SU2WilsonAssembly.ScaleTwo.totalAction n
        (iterate n j (gradientCurve φ t))/t^4) (𝓝[≠] (0:ℝ)) (𝓝 c) := by
  obtain ⟨c,hc,hlim⟩ := exists_scaled_action_limit_le squareScale_tendsto squareScale_ne
    n j (gradientCurve φ) (gradientSecond φ) (fun e => gradientGaugeCurve_scaled _ _)
  exact ⟨c,hc,by simpa only [←pow_mul] using hlim⟩

lemma polar_frame (a b : SU2) {q : ℍ} (hq : q≠0) :
    polar (quaternion a*q*(quaternion b)⁻¹)=a*polar q*b⁻¹ := by
  have hn : ‖quaternion a*q*(quaternion b)⁻¹‖=‖q‖ := by
    rw [norm_mul,norm_mul,norm_inv,norm_quaternion,norm_quaternion]
    simp
  have hqn : quaternion a*q*(quaternion b)⁻¹≠0 := by
    apply norm_ne_zero_iff.mp
    rw [hn]
    exact norm_ne_zero_iff.mpr hq
  apply quaternion_injective
  rw [quaternion_polar hqn,hn,quaternion_mul,quaternion_mul,quaternion_inv,quaternion_polar hq]
  simp only [smul_mul_assoc,mul_smul_comm]

theorem block_gauge {n : ℕ} (g : Site 4 (doubleIndex n) → SU2)
    (U : Link 4 (doubleIndex n) → SU2) (hU : ∀l,mean U l≠0) :
    block (WilsonDyadicGeometry.gaugeAct g U)=
      WilsonDyadicGeometry.gaugeAct (fun x => g (doubleSite x)) (block U) := by
  funext l
  simp only [block,mean_gauge,WilsonDyadicGeometry.gaugeAct]
  simpa only [quaternion_inv] using
    polar_frame (g (doubleSite l.1)) (g (doubleSite (l.1+step l.2))) (hU l)

def anchor (n : ℕ) : (j : ℕ) → Site 4 n → Site 4 (scaleIndex n j)
  | 0,x => x
  | j+1,x => doubleSite (anchor n j x)

theorem iterate_gauge_eventually {ι : Type*} {𝓕 : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r 𝓕 (𝓝 0)) (hne : ∀ᶠ t in 𝓕,r t≠0) (n : ℕ) :
    ∀ j (U : ι → Link 4 (scaleIndex n j) → SU2) (A : Link 4 (scaleIndex n j) → Vector)
      (g : ι → Site 4 (scaleIndex n j) → SU2),
      (∀e,Tendsto (fun t => scaled (r t) (quaternion (U t e))) 𝓕 (𝓝 (imaginary (A e)))) →
      ∀ᶠ t in 𝓕,iterate n j (WilsonDyadicGeometry.gaugeAct (g t) (U t))=
        WilsonDyadicGeometry.gaugeAct (fun x => g t (anchor n j x)) (iterate n j (U t)) := by
  intro j
  induction j with
  | zero => intro U A g hU;exact Eventually.of_forall (fun _ => rfl)
  | succ j ih =>
    intro U A g hU
    have hm (l : Link 4 (scaleIndex n j)) : ∀ᶠ t in 𝓕,mean (U t) l≠0 :=
      (tendsto_curve hr hne (tendsto_scaled_mean U A hr hU l)).eventually_ne one_ne_zero
    have hmall : ∀ᶠ t in 𝓕,∀l : Link 4 (scaleIndex n j),mean (U t) l≠0 :=
      eventually_all.mpr hm
    have hstage := ih (fun t => block (U t)) (colorBlock A)
      (fun t x => g t (doubleSite x)) (tendsto_scaled_block U A hr hne hU)
    filter_upwards [hmall,hstage] with t ht hst
    change iterate n j (block (WilsonDyadicGeometry.gaugeAct (g t) (U t)))=_
    rw [block_gauge (g t) (U t) ht]
    exact hst

lemma expChart_scaled (a : Vector) :
    Tendsto (fun t : ℝ => scaled t (quaternion (expChart (t • a)))) (𝓝[≠] (0:ℝ))
      (𝓝 (imaginary a)) := by
  have h := (SU2WilsonAveragedHessian.hasDerivAt_expChart a).tendsto_slope_zero
  simpa only [zero_add,zero_smul,expChart_zero,quaternion_one,scaled] using h

theorem gradient_quartic_transport (n j : ℕ) (φ : Site 4 (scaleIndex n j) → Vector) :
    ∃c : ℝ,c≤(1/2:ℝ)*∑p : Plaquette 4 (scaleIndex n j),‖curl (gradientSecond φ) p‖^2 ∧
      Tendsto (fun t : ℝ => SU2WilsonAssembly.ScaleTwo.totalAction n
        (iterate n j (fun e => expChart (t • gradient φ e)))/t^4) (𝓝[≠] (0:ℝ)) (𝓝 c) := by
  obtain ⟨c,hc,hlim⟩ := gradient_quartic_block_limit n j φ
  have hr : Tendsto (fun t : ℝ => t) (𝓝[≠] (0:ℝ)) (𝓝 (0:ℝ)) := nhdsWithin_le_nhds
  have hne : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ),t≠0 := self_mem_nhdsWithin
  have hg := iterate_gauge_eventually hr hne n j
    (fun t e => expChart (t • gradient φ e)) (gradient φ)
    (fun t x => expChart (t • φ x)) (fun e => expChart_scaled _)
  refine ⟨c,hc,hlim.congr' ?_⟩
  filter_upwards [hg] with t ht
  rw [gradientCurve_eq_gauge,ht,SU2WilsonAssembly.ScaleTwo.totalAction_gauge]

def quarticWitness (x : Site 4 0) : Vector :=
  if x=0 then SU2WilsonQuarticModes.colorAxis 2 1
  else if x=step 0 then SU2WilsonQuarticModes.colorAxis 1 1 else 0

lemma quarticWitness_curl :
    curl (gradientSecond quarticWitness) ((0 : Site 4 0),⟨(0,1),by decide⟩)=
      SU2WilsonQuarticModes.colorAxis 0 1 := by
  have h0 : (step (0:Fin 4) : Site 4 0)≠0 := by
    intro h
    have hh := congrFun h (0:Fin 4)
    norm_num [StrongCouplingCrossing.step] at hh
    exact (by decide : (1:ZMod 3)≠0) hh
  have h1 : (step (1:Fin 4) : Site 4 0)≠0 := by
    intro h
    have hh := congrFun h (1:Fin 4)
    norm_num [StrongCouplingCrossing.step] at hh
    exact (by decide : (1:ZMod 3)≠0) hh
  have h10 : (step (1:Fin 4) : Site 4 0)≠step 0 := by
    intro h
    have hh := congrFun h (1:Fin 4)
    norm_num [StrongCouplingCrossing.step] at hh
    exact (by decide : (1:ZMod 3)≠0) hh
  have hsum0 : (step (0:Fin 4)+step 1 : Site 4 0)≠0 := by
    intro h
    have hh := congrFun h (0:Fin 4)
    norm_num [StrongCouplingCrossing.step] at hh
    exact (by decide : (1:ZMod 3)≠0) hh
  have hsum1 : (step (0:Fin 4)+step 1 : Site 4 0)≠step 0 := by
    intro h
    have hh := congrFun h (1:Fin 4)
    norm_num [StrongCouplingCrossing.step] at hh
    exact (by decide : (1:ZMod 3)≠0) hh
  ext c
  fin_cases c <;>
    norm_num [curl,curlAt,gradientSecond,quarticWitness,h0,h1,h10,hsum0,hsum1,
      add_comm (step (1:Fin 4)) (step (0:Fin 4)),commutatorColor,imaginary,vectorL,
      SU2WilsonQuarticModes.colorAxis]
  all_goals norm_num [Fin.ext_iff]

private lemma sum_norm_sq_pos {ι : Type*} [Fintype ι] (f : ι → Vector) (i : ι)
    (hi : 0<‖f i‖^2) : 0<∑j,‖f j‖^2 :=
  hi.trans_le (Finset.single_le_sum (s:=univ) (a:=i) (f:=fun j => ‖f j‖^2)
    (fun j _ => sq_nonneg ‖f j‖) (mem_univ i))

theorem quarticWitness_energy_pos :
    0<(1/2:ℝ)*∑p : Plaquette 4 0,‖curl (gradientSecond quarticWitness) p‖^2 := by
  let p : Plaquette 4 0 := ((0 : Site 4 0),⟨(0,1),by decide⟩)
  have hp : 0<‖curl (gradientSecond quarticWitness) p‖^2 := by
    change 0<‖curl (gradientSecond quarticWitness) ((0 : Site 4 0),⟨(0,1),by decide⟩)‖^2
    rw [quarticWitness_curl,SU2WilsonQuarticModes.norm_colorAxis]
    norm_num
  with_reducible_and_instances
    exact mul_pos (show (0 : ℝ) < 1 / 2 by norm_num)
      (sum_norm_sq_pos (fun q => curl (gradientSecond quarticWitness) q) p hp)

lemma mean_eq_norm_smul_block {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (l : Link 4 n) :
    mean U l=‖mean U l‖ • quaternion (block U l) := by
  by_cases h : mean U l=0
  · simp only [h,norm_zero,zero_smul]
  · rw [block,quaternion_polar h,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]

lemma soft_link_identity (v : SU2) (q : ℍ) :
    ‖q‖-SU2WilsonAveragedKernel.pairing v q=
      (‖q‖/2)*‖quaternion v-quaternion (polar q)‖^2 := by
  by_cases hq : q=0
  · simp [hq,SU2WilsonAveragedKernel.pairing]
  · have hrep : q=‖q‖ • quaternion (polar q) := by
      rw [quaternion_polar hq,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hq),one_smul]
    have hp : SU2WilsonAveragedKernel.pairing v q=
        ‖q‖*inner ℝ (quaternion v) (quaternion (polar q)) := by
      change inner ℝ (quaternion v) q=_
      conv_lhs => rw [hrep]
      rw [real_inner_smul_right]
    rw [hp,norm_sub_sq_real,norm_quaternion,norm_quaternion]
    ring

theorem softPenalty_block {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    SU2WilsonAveragedClassical.softPenalty (block U) U=0 := by
  unfold SU2WilsonAveragedClassical.softPenalty
  apply sum_eq_zero
  intro l _
  rw [soft_link_identity]
  simp only [block,sub_self,norm_zero,zero_pow (by decide : 2≠0),mul_zero]

lemma scaled_soft_link {r : ℝ} (hr : r≠0) (v : SU2) (q : ℍ) :
    (‖q‖-SU2WilsonAveragedKernel.pairing v q)/r^2=
      (‖q‖/2)*‖scaled r (quaternion v)-scaled r (quaternion (polar q))‖^2 := by
  have he : scaled r (quaternion v)-scaled r (quaternion (polar q))=
      r⁻¹ • (quaternion v-quaternion (polar q)) := by
    unfold scaled
    module
  rw [soft_link_identity,he,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  field_simp

theorem tendsto_softPenalty_scaled {ι : Type*} {𝓕 : Filter ι} {r : ι → ℝ}
    {n : ℕ} (U : ι → Link 4 (doubleIndex n) → SU2) (V : ι → Link 4 n → SU2)
    (A : Link 4 (doubleIndex n) → Vector) (B : Link 4 n → Vector)
    (hr : Tendsto r 𝓕 (𝓝 0)) (hne : ∀ᶠ t in 𝓕,r t≠0)
    (hU : ∀e,Tendsto (fun t => scaled (r t) (quaternion (U t e))) 𝓕 (𝓝 (imaginary (A e))))
    (hV : ∀l,Tendsto (fun t => scaled (r t) (quaternion (V t l))) 𝓕 (𝓝 (imaginary (B l)))) :
    Tendsto (fun t => SU2WilsonAveragedClassical.softPenalty (V t) (U t)/(r t)^2) 𝓕
      (𝓝 ((1/2:ℝ)*∑l : Link 4 n,‖B l-colorBlock A l‖^2)) := by
  have hp (l : Link 4 n) : Tendsto
      (fun t => (‖mean (U t) l‖-SU2WilsonAveragedKernel.pairing (V t l) (mean (U t) l))/(r t)^2) 𝓕
      (𝓝 ((1/2:ℝ)*‖B l-colorBlock A l‖^2)) := by
    have hm := tendsto_curve hr hne (tendsto_scaled_mean U A hr hU l)
    have hd := (hV l).sub (tendsto_scaled_block U A hr hne hU l)
    have h := (hm.norm.div_const 2).mul (hd.norm.pow 2)
    simp only [norm_one,←map_sub,norm_imaginary] at h
    apply h.congr'
    filter_upwards [hne] with t ht
    exact (scaled_soft_link ht (V t l) (mean (U t) l)).symm
  have h := tendsto_finsetSum univ (fun l _ => hp l)
  simpa only [SU2WilsonAveragedClassical.softPenalty,sum_div,←mul_sum] using h

def finestColor (n j : ℕ) (A : Fin 3 → MaxwellAveragedSoft.History n j)
    (e : Link 4 (scaleIndex n j)) : Vector :=
  WithLp.toLp 2 (fun c => MaxwellAveragedSoft.finest n j (A c) e)

def coarseColor (n j : ℕ) (A : Fin 3 → MaxwellAveragedSoft.History n j)
    (e : Link 4 n) : Vector :=
  WithLp.toLp 2 (fun c => MaxwellAveragedSoft.coarse n j (A c) e)

def HistoryTangent {ι : Type*} (𝓕 : Filter ι) (r : ι → ℝ) (n : ℕ) :
    (j : ℕ) → (ι → SU2WilsonAveragedBlock.Field n × SU2WilsonAveragedLaplace.History n j) →
      (Fin 3 → MaxwellAveragedSoft.History n (j+1)) → Prop
  | 0,U,A =>
    (∀e,Tendsto (fun t => scaled (r t) (quaternion ((U t).1 e))) 𝓕 (𝓝 (imaginary (coarseColor n 1 A e)))) ∧
    (∀e,Tendsto (fun t => scaled (r t) (quaternion ((U t).2 e))) 𝓕 (𝓝 (imaginary (finestColor n 1 A e))))
  | j+1,U,A =>
    (∀e,Tendsto (fun t => scaled (r t) (quaternion ((U t).2.1 e))) 𝓕 (𝓝 (imaginary (finestColor n (j+2) A e)))) ∧
    HistoryTangent 𝓕 r n j (fun t => ((U t).1,(U t).2.2)) (fun c => (A c).2)

lemma HistoryTangent.finest {ι : Type*} {𝓕 : Filter ι} {r : ι → ℝ} (n : ℕ) :
    ∀ j (U : ι → SU2WilsonAveragedBlock.Field n × SU2WilsonAveragedLaplace.History n j)
      (A : Fin 3 → MaxwellAveragedSoft.History n (j+1)),HistoryTangent 𝓕 r n j U A →
      ∀e,Tendsto (fun t => scaled (r t) (quaternion (SU2WilsonAveragedLaplace.finestField n j (U t).2 e))) 𝓕
        (𝓝 (imaginary (finestColor n (j+1) A e))) := by
  intro j
  cases j with
  | zero => intro U A h;exact h.2
  | succ j => intro U A h;exact h.1

lemma HistoryTangent.coarse {ι : Type*} {𝓕 : Filter ι} {r : ι → ℝ} (n : ℕ) :
    ∀ j (U : ι → SU2WilsonAveragedBlock.Field n × SU2WilsonAveragedLaplace.History n j)
      (A : Fin 3 → MaxwellAveragedSoft.History n (j+1)),HistoryTangent 𝓕 r n j U A →
      ∀e,Tendsto (fun t => scaled (r t) (quaternion ((U t).1 e))) 𝓕
        (𝓝 (imaginary (coarseColor n (j+1) A e))) := by
  intro j
  induction j with
  | zero => intro U A h;exact h.1
  | succ j ih => intro U A h;exact ih _ _ h.2

lemma energy_finestColor (n j : ℕ) (A : Fin 3 → MaxwellAveragedSoft.History n j) :
    (∑p : Plaquette 4 (scaleIndex n j),‖curl (finestColor n j A) p‖^2)=
      ∑c : Fin 3,MaxwellAveragedBlock.energy (MaxwellAveragedSoft.finest n j (A c)) := by
  rw [curl_energy_eq_color_sum]
  rfl

lemma energy_coarseColor (n j : ℕ) (A : Fin 3 → MaxwellAveragedSoft.History n j) :
    (∑p : Plaquette 4 n,‖curl (coarseColor n j A) p‖^2)=
      ∑c : Fin 3,MaxwellAveragedBlock.energy (MaxwellAveragedSoft.coarse n j (A c)) := by
  rw [curl_energy_eq_color_sum]
  rfl

lemma mass_color_mismatch (n j : ℕ) (A : Fin 3 → MaxwellAveragedSoft.History n (j+1)) :
    (∑l : Link 4 (scaleIndex n j),
      ‖finestColor n j (fun c => (A c).2) l-colorBlock (finestColor n (j+1) A) l‖^2)=
      ∑c : Fin 3,MaxwellAveragedGap.mass
        (MaxwellAveragedSoft.mismatch (fun _ B => MaxwellAveragedGap.block B) n j (A c)) := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  simp only [PiLp.sub_apply,colorBlock_apply]
  rfl

theorem historyPenalty_scaled_limit {ι : Type*} {𝓕 : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r 𝓕 (𝓝 0)) (hne : ∀ᶠ t in 𝓕,r t≠0) (n : ℕ) :
    ∀ j (U : ι → SU2WilsonAveragedBlock.Field n × SU2WilsonAveragedLaplace.History n j)
      (A : Fin 3 → MaxwellAveragedSoft.History n (j+1)),HistoryTangent 𝓕 r n j U A →
      Tendsto (fun t => SU2WilsonAveragedLaplace.historyPenalty n j (U t)/(r t)^2) 𝓕
        (𝓝 ((1/2:ℝ)*∑c : Fin 3,MaxwellAveragedSoft.penalty
          (fun _ B => MaxwellAveragedGap.block B) n (j+1) (A c))) := by
  intro j
  induction j with
  | zero =>
    intro U A h
    have ht := tendsto_softPenalty_scaled (n:=n) (fun t => (U t).2) (fun t => (U t).1)
      (finestColor n 1 A) (finestColor n 0 (fun c => (A c).2)) hr hne h.2 h.1
    have he := mass_color_mismatch n 0 A
    change (∑l : Link 4 n,
      ‖finestColor n 0 (fun c => (A c).2) l-colorBlock (finestColor n 1 A) l‖^2)=_ at he
    rw [he] at ht
    simpa only [SU2WilsonAveragedLaplace.historyPenalty,ContinuousMap.coe_mk,
      MaxwellAveragedSoft.penalty,zero_add] using ht
  | succ j ih =>
    intro U A h
    have hrest := ih (fun t => ((U t).1,(U t).2.2)) (fun c => (A c).2) h.2
    have hj : HistoryTangent 𝓕 r n j (fun t => ((U t).1,(U t).2.2)) (fun c => (A c).2) := h.2
    have hmid := HistoryTangent.finest n j
      (fun t => ((U t).1,(U t).2.2)) (fun c => (A c).2) hj
    have ht := tendsto_softPenalty_scaled (n:=scaleIndex n (j+1)) (fun t => (U t).2.1)
      (fun t => SU2WilsonAveragedLaplace.finestField n j (U t).2.2)
      (finestColor n (j+2) A) (finestColor n (j+1) (fun c => (A c).2)) hr hne h.1
      hmid
    have he0 := mass_color_mismatch n (j+1) A
    change (∑l : Link 4 (scaleIndex n (j+1)),
      ‖finestColor n (j+1) (fun c => (A c).2) l-colorBlock (finestColor n (j+2) A) l‖^2)=_ at he0
    rw [he0] at ht
    have hs := ht.add hrest
    have he :
        (1/2:ℝ)*(∑c : Fin 3,MaxwellAveragedGap.mass
          (MaxwellAveragedSoft.mismatch (fun _ B => MaxwellAveragedGap.block B) n (j+1) (A c)))+
        (1/2:ℝ)*(∑c : Fin 3,MaxwellAveragedSoft.penalty
          (fun _ B => MaxwellAveragedGap.block B) n (j+1) ((A c).2))=
        (1/2:ℝ)*∑c : Fin 3,MaxwellAveragedSoft.penalty
          (fun _ B => MaxwellAveragedGap.block B) n (j+2) (A c) := by
      simp only [MaxwellAveragedSoft.penalty,sum_add_distrib]
      ring
    rw [he] at hs
    simpa only [SU2WilsonAveragedLaplace.historyPenalty,ContinuousMap.coe_mk,add_div] using hs

theorem historyAction_scaled_limit {ι : Type*} {𝓕 : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r 𝓕 (𝓝 0)) (hne : ∀ᶠ t in 𝓕,r t≠0)
    (n j : ℕ) (α : ℝ)
    (U : ι → SU2WilsonAveragedBlock.Field n × SU2WilsonAveragedLaplace.History n j)
    (A : Fin 3 → MaxwellAveragedSoft.History n (j+1)) (h : HistoryTangent 𝓕 r n j U A) :
    Tendsto (fun t => SU2WilsonAveragedLaplace.historyAction n j α (U t)/(r t)^2) 𝓕
      (𝓝 ((1/2:ℝ)*((∑c : Fin 3,MaxwellAveragedBlock.energy (MaxwellAveragedSoft.finest n (j+1) (A c)))+
        α*∑c : Fin 3,MaxwellAveragedSoft.penalty (fun _ B => MaxwellAveragedGap.block B) n (j+1) (A c)))) := by
  have hf := tendsto_action_scaled (n:=scaleIndex n (j+1))
    (fun t => SU2WilsonAveragedLaplace.finestField n j (U t).2)
    (finestColor n (j+1) A) hr hne (HistoryTangent.finest n j U A h)
  rw [energy_finestColor] at hf
  have hp := historyPenalty_scaled_limit hr hne n j U A h
  have hs := hf.add (hp.const_mul α)
  have he :
      (1/2:ℝ)*(∑c : Fin 3,MaxwellAveragedBlock.energy (MaxwellAveragedSoft.finest n (j+1) (A c)))+
      α*((1/2:ℝ)*∑c : Fin 3,MaxwellAveragedSoft.penalty (fun _ B => MaxwellAveragedGap.block B) n (j+1) (A c))=
      (1/2:ℝ)*((∑c : Fin 3,MaxwellAveragedBlock.energy (MaxwellAveragedSoft.finest n (j+1) (A c)))+
        α*∑c : Fin 3,MaxwellAveragedSoft.penalty (fun _ B => MaxwellAveragedGap.block B) n (j+1) (A c)) := by ring
  rw [he] at hs
  simpa only [SU2WilsonAveragedLaplace.historyAction,ContinuousMap.coe_mk,add_div,mul_div_assoc] using hs

/-- The leading classical cost of every actual finite history retains the
same rate, at any common vanishing scale, including a quadratic link scale. -/
theorem history_scaled_coercivity {ι : Type*} {𝓕 : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r 𝓕 (𝓝 0)) (hne : ∀ᶠ t in 𝓕,r t≠0)
    {α : ℝ} (hα : 0<α) (n j : ℕ)
    (U : ι → SU2WilsonAveragedBlock.Field n × SU2WilsonAveragedLaplace.History n j)
    (A : Fin 3 → MaxwellAveragedSoft.History n (j+1)) (h : HistoryTangent 𝓕 r n j U A) :
    MaxwellAveragedSoft.softRate α*
      ((1/2:ℝ)*∑c : Fin 3,MaxwellAveragedBlock.energy (MaxwellAveragedSoft.coarse n (j+1) (A c)))≤
      (1/2:ℝ)*((∑c : Fin 3,MaxwellAveragedBlock.energy (MaxwellAveragedSoft.finest n (j+1) (A c)))+
        α*∑c : Fin 3,MaxwellAveragedSoft.penalty (fun _ B => MaxwellAveragedGap.block B) n (j+1) (A c)) ∧
      Tendsto (fun t => SU2WilsonAveragedLaplace.historyAction n j α (U t)/(r t)^2) 𝓕
        (𝓝 ((1/2:ℝ)*((∑c : Fin 3,MaxwellAveragedBlock.energy (MaxwellAveragedSoft.finest n (j+1) (A c)))+
          α*∑c : Fin 3,MaxwellAveragedSoft.penalty (fun _ B => MaxwellAveragedGap.block B) n (j+1) (A c)))) ∧
      Tendsto (fun t => SU2WilsonAssembly.ScaleTwo.totalAction n (U t).1/(r t)^2) 𝓕
        (𝓝 ((1/2:ℝ)*∑c : Fin 3,MaxwellAveragedBlock.energy (MaxwellAveragedSoft.coarse n (j+1) (A c)))) := by
  refine ⟨?_,historyAction_scaled_limit hr hne n j α U A h,?_⟩
  · have hb := MaxwellAveragedSoft.actual_color_history_coercivity hα n (j+1) A
    nlinarith
  · have hc := tendsto_action_scaled (fun t => (U t).1) (coarseColor n (j+1) A)
      hr hne (HistoryTangent.coarse n j U A h)
    simpa only [energy_coarseColor] using hc

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedJets
