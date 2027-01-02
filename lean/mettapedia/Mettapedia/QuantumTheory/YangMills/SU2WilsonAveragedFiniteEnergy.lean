import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSmallFieldHessian
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSpatialWeights
import Mettapedia.ProbabilityTheory.FiniteWitnesses

/-!
# Finite energy, kernel noise and local coherence of averaged Wilson fields

The full normalized SU(2) kernel, including its field-dependent Haar
normalizer, is retained at every scale. For alpha,beta>=0, the true history
cost in independent rooted Haar variables has the volume- and depth-uniform
L1 sensitivity coefficient `6*beta+18*alpha*beta`. One free coordinate can
change the cost by at most `D=(12+36*alpha)*beta`, for every retained field
and every configuration, including zero path means.

Consequently every exact one-coordinate conditional density is bounded
below by `exp(-D)` relative to Haar. Exact weighted transport bounds the
posterior mass of the cap `scalar(u_i)>=1/2` at any N selected coordinates by
`(1-exp(-D)/2)^N`. The cap contains the exponential chart of radius one.
At each fixed finite beta the global small-field chart therefore has
vanishing mass as volume grows, even for varying finite depths and
arbitrary retained backgrounds.

Forward normalized kernels also satisfy explicit factorial mismatch moments
at every center, including zero. Selected mismatch patterns have exponential
cost under every positive current fine prior. The original full Wilson law
pays the path-mean defect through at most 256 local physical plaquettes.
This gives volume-uniform thermal eighth moments for genuine relative-link
fluctuations under the actual stochastic joint law. The reference path is
not substituted for the full-cell implementing block. Bounded witness
overlap also pays simultaneous incoherent-center and relative-noise patterns,
with a cost per selected link under the original Wilson law. These sources
are not propagated to generated priors here, and the forward estimates do
not condition on a fixed retained field.

This rules out transferring the local Hessian theorem to the full law by
assuming that all coordinates lie in that chart. It neither rejects the
averaged kernel nor proves the curvature-relative entropy estimate or a
full-law spatial covariance bound. Local control of the bad regions and
the signed relative free-energy comparison remain separate obligations.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
noncomputable section
open Finset Filter Set MeasureTheory
open scoped Quaternion InnerProductSpace Topology Classical
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedFiniteEnergy
open StrongCouplingCrossing WilsonDyadicGeometry MaxwellAveragedBlock
open CompactTransferGap SU2WilsonAveragedHessian
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonAveragedKernel
open SU2WilsonAveragedPaths SU2WilsonAveragedLinearization
open SU2WilsonAveragedNormalizerHessian SU2WilsonAveragedSmallFieldHessian

lemma Z_shift_upper {s : ℝ} (hs : 0≤s) (q r : ℍ) :
    Z s q≤Real.exp (s*‖q-r‖)*Z s r := by
  have hp (v : SU2) : weight s q v≤Real.exp (s*‖q-r‖)*weight s r v := by
    have h:= (le_abs_self (pairing v (q-r))).trans (abs_pairing_le v (q-r))
    simp only [pairing,inner_sub_right] at h
    change Real.exp (s*pairing v q)≤Real.exp (s*‖q-r‖)*Real.exp (s*pairing v r)
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh:=mul_le_mul_of_nonneg_left h hs
    dsimp only [pairing]
    nlinarith only [hh]
  have h:=integral_mono
    (IntegralKernel.integrable_continuous_fun volume (weight s q).continuous)
    ((IntegralKernel.integrable_continuous_fun volume (weight s r).continuous).const_mul
      (Real.exp (s*‖q-r‖))) hp
  simpa only [Z,integral_const_mul] using h

lemma logZ_sub_upper {s : ℝ} (hs : 0≤s) (q r : ℍ) :
    Real.log (Z s q)-Real.log (Z s r)≤s*‖q-r‖ := by
  have h:=Real.log_le_log (Z_pos s q) (Z_shift_upper hs q r)
  rw [Real.log_mul (Real.exp_pos _).ne' (Z_pos s r).ne',Real.log_exp] at h
  linarith only [h]

theorem logZ_lipschitz {s : ℝ} (hs : 0≤s) (q r : ℍ) :
    |Real.log (Z s q)-Real.log (Z s r)|≤s*‖q-r‖ := by
  have h:=logZ_sub_upper hs q r
  have h':=logZ_sub_upper hs r q
  rw [norm_sub_rev] at h'
  exact abs_le.mpr ⟨by linarith only [h'],h⟩

lemma pairing_difference_le (v w : SU2) (q r : ℍ) (hr : ‖r‖≤1) :
    |pairing v q-pairing w r|≤‖q-r‖+‖quaternion v-quaternion w‖ := by
  have he : pairing v q-pairing w r=
      ⟪quaternion v,q-r⟫_ℝ+⟪quaternion v-quaternion w,r⟫_ℝ:=by
    simp only [pairing,inner_sub_left,inner_sub_right]
    ring
  rw [he]
  calc
    _≤|⟪quaternion v,q-r⟫_ℝ|+|⟪quaternion v-quaternion w,r⟫_ℝ|:=abs_add_le _ _
    _≤‖quaternion v‖*‖q-r‖+‖quaternion v-quaternion w‖*‖r‖:=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _≤_:=by
      rw [norm_quaternion,one_mul]
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hr (norm_nonneg (quaternion v-quaternion w))).trans_eq (mul_one _))

theorem logRho_difference_le {s : ℝ} (hs : 0≤s) (q r : ℍ) (v w : SU2) (hr : ‖r‖≤1) :
    |Real.log (rho s q v)-Real.log (rho s r w)|≤
      2*s*‖q-r‖+s*‖quaternion v-quaternion w‖ := by
  have he : Real.log (rho s q v)-Real.log (rho s r w)=
      s*(pairing v q-pairing w r)-(Real.log (Z s q)-Real.log (Z s r)):=by
    have h:=SU2WilsonAveragedHessian.negLogRho_eq s v q
    have h':=SU2WilsonAveragedHessian.negLogRho_eq s w r
    change -Real.log (rho s q v)=-s*pairing v q+Real.log (Z s q) at h
    change -Real.log (rho s r w)=-s*pairing w r+Real.log (Z s r) at h'
    linarith only [h,h']
  rw [he]
  calc
    _≤|s*(pairing v q-pairing w r)|+|Real.log (Z s q)-Real.log (Z s r)|:=abs_sub _ _
    _≤s*(‖q-r‖+‖quaternion v-quaternion w‖)+s*‖q-r‖:=by
      rw [abs_mul,abs_of_nonneg hs]
      exact add_le_add (mul_le_mul_of_nonneg_left (pairing_difference_le v w q r hr) hs) (logZ_lipschitz hs q r)
    _=_:=by ring

lemma norm_quaternion_mul_difference_le (a b c d : SU2) :
    ‖quaternion (a*b)-quaternion (c*d)‖≤‖quaternion a-quaternion c‖+‖quaternion b-quaternion d‖ := by
  rw [quaternion_mul,quaternion_mul]
  exact (norm_product_difference _ _ _ _).trans_eq
    (by rw [norm_quaternion,norm_quaternion,mul_one,one_mul])

lemma norm_quaternion_inv_difference (a b : SU2) :
    ‖quaternion a⁻¹-quaternion b⁻¹‖=‖quaternion a-quaternion b‖ := by
  rw [quaternion_inv_star,quaternion_inv_star,←star_sub,norm_star]

def fieldChord {n : ℕ} (U V : Link 4 n → SU2) (e : Link 4 n) : ℝ:=‖quaternion (U e)-quaternion (V e)‖

lemma fieldChord_nonneg {n : ℕ} (U V : Link 4 n → SU2) (e : Link 4 n) : 0≤fieldChord U V e:=norm_nonneg _

def fieldChordDistance {n : ℕ} (U V : Link 4 n → SU2) : ℝ:=∑e : Link 4 n,fieldChord U V e

lemma norm_walk_difference_le {n : ℕ} (U V : Link 4 n → SU2) (z : Site 4 n) (ds : List (Fin 4)) :
    ‖quaternion (walk U z ds)-quaternion (walk V z ds)‖≤walkSum (fieldChord U V) z ds := by
  induction ds generalizing z with
  | nil=>simp only [walk,walkSum,sub_self,norm_zero,le_refl]
  | cons μ ds ih=>
    simp only [walk,walkSum]
    have h:=norm_quaternion_mul_difference_le (U (z,μ)) (walk U (z+step μ) ds)
      (V (z,μ)) (walk V (z+step μ) ds)
    exact h.trans (add_le_add le_rfl (ih (z+step μ)))

lemma norm_path_difference_le {n : ℕ} (U V : Link 4 (doubleIndex n) → SU2)
    (l : Link 4 n) (ε : PathIndex) :
    ‖quaternion (path U l ε)-quaternion (path V l ε)‖≤pathBudget (fieldChord U V) l ε := by
  have h1:=norm_quaternion_mul_difference_le (connector U l.1 ε) (U (cellPoint l.1 ε,l.2))
    (connector V l.1 ε) (V (cellPoint l.1 ε,l.2))
  have h2:=norm_quaternion_mul_difference_le
    (connector U l.1 ε*U (cellPoint l.1 ε,l.2)) (U (cellPoint l.1 ε+step l.2,l.2))
    (connector V l.1 ε*V (cellPoint l.1 ε,l.2)) (V (cellPoint l.1 ε+step l.2,l.2))
  have h3:=norm_quaternion_mul_difference_le
    (connector U l.1 ε*U (cellPoint l.1 ε,l.2)*U (cellPoint l.1 ε+step l.2,l.2))
    (connector U (l.1+step l.2) ε)⁻¹
    (connector V l.1 ε*V (cellPoint l.1 ε,l.2)*V (cellPoint l.1 ε+step l.2,l.2))
    (connector V (l.1+step l.2) ε)⁻¹
  rw [norm_quaternion_inv_difference] at h3
  have hc:=norm_walk_difference_le U V (doubleSite l.1) (directions ε)
  have hc':=norm_walk_difference_le U V (doubleSite (l.1+step l.2)) (directions ε)
  change ‖quaternion (path U l ε)-quaternion (path V l ε)‖≤_ at h3
  change ‖quaternion (connector U l.1 ε)-quaternion (connector V l.1 ε)‖≤_ at hc
  change ‖quaternion (connector U (l.1+step l.2) ε)-quaternion (connector V (l.1+step l.2) ε)‖≤_ at hc'
  dsimp only [pathBudget,fieldChord]
  linarith only [h1,h2,h3,hc,hc']

def cellLinearMass {n : ℕ} (a : Link 4 (doubleIndex n) → ℝ) (x : Site 4 n) : ℝ:=
  ∑ε : PathIndex,∑μ : Fin 4,a (cellPoint x ε,μ)

lemma connectorBudget_le_cellLinearMass {n : ℕ} (a : Link 4 (doubleIndex n) → ℝ)
    (ha : ∀e,0≤a e) (x : Site 4 n) (ε : PathIndex) :
    walkSum a (doubleSite x) (directions ε)≤cellLinearMass a x := by
  rw [connectorBudget_eq]
  calc
    _≤∑μ : Fin 4,∑η : PathIndex,a (cellPoint x η,μ):=by
      apply Finset.sum_le_sum
      intro μ _
      split_ifs
      · exact Finset.single_le_sum (f:=fun η : PathIndex=>a (cellPoint x η,μ))
          (fun η _=>ha _) (Finset.mem_univ _)
      · exact Finset.sum_nonneg (fun η _=>ha _)
    _=cellLinearMass a x:=by rw [Finset.sum_comm];rfl

lemma sum_cells_linear {n : ℕ} (a : Link 4 (doubleIndex n) → ℝ) :
    (∑l : Link 4 n,∑ε : PathIndex,a (cellPoint l.1 ε,l.2))=∑e : Link 4 (doubleIndex n),a e := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ) (t:=(Finset.univ : Finset (Fin 4)))]
  apply Finset.sum_congr rfl
  intro μ _
  exact MaxwellAveragedBlock.sum_cells (fun z=>a (z,μ))

lemma sum_cells_shift_linear {n : ℕ} (a : Link 4 (doubleIndex n) → ℝ) :
    (∑l : Link 4 n,∑ε : PathIndex,a (cellPoint l.1 ε+step l.2,l.2))=∑e : Link 4 (doubleIndex n),a e := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ) (t:=(Finset.univ : Finset (Fin 4)))]
  apply Finset.sum_congr rfl
  intro μ _
  exact MaxwellAveragedBlock.sum_cells_shift (fun z=>a (z,μ)) (step μ)

lemma sum_cellLinearMass {n : ℕ} (a : Link 4 (doubleIndex n) → ℝ) :
    (∑x : Site 4 n,cellLinearMass a x)=∑e : Link 4 (doubleIndex n),a e := by
  have h:=sum_cells_linear a
  rw [Fintype.sum_prod_type] at h
  calc
    _=∑x : Site 4 n,∑μ : Fin 4,∑ε : PathIndex,a (cellPoint x ε,μ):=by
      exact Finset.sum_congr rfl (fun x _=>Finset.sum_comm)
    _=_:=h

lemma sum_connectorBudget_le {n : ℕ} (a : Link 4 (doubleIndex n) → ℝ) (ha : ∀e,0≤a e) :
    (∑l : Link 4 n,∑ε : PathIndex,walkSum a (doubleSite l.1) (directions ε))≤
      64*∑e : Link 4 (doubleIndex n),a e := by
  have h:=Finset.sum_le_sum (fun l (_ : l∈(Finset.univ : Finset (Link 4 n)))=>
    Finset.sum_le_sum (fun ε (_ : ε∈(Finset.univ : Finset PathIndex))=>
      connectorBudget_le_cellLinearMass a ha l.1 ε))
  apply h.trans_eq
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin]
  norm_num [PathIndex,MaxwellAveragedBlock.Cell] at *
  simp only [←Finset.mul_sum]
  rw [sum_cellLinearMass]
  ring

lemma sum_endpoint_connectorBudget_le {n : ℕ} (a : Link 4 (doubleIndex n) → ℝ) (ha : ∀e,0≤a e) :
    (∑l : Link 4 n,∑ε : PathIndex,walkSum a (doubleSite (l.1+step l.2)) (directions ε))≤
      64*∑e : Link 4 (doubleIndex n),a e := by
  have h:=Finset.sum_le_sum (fun l (_ : l∈(Finset.univ : Finset (Link 4 n)))=>
    Finset.sum_le_sum (fun ε (_ : ε∈(Finset.univ : Finset PathIndex))=>
      connectorBudget_le_cellLinearMass a ha (l.1+step l.2) ε))
  apply h.trans_eq
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have he (μ : Fin 4) : (∑x : Site 4 n,16*cellLinearMass a (x+step μ))=
      ∑x : Site 4 n,16*cellLinearMass a x:=
    Equiv.sum_comp (Equiv.addRight (step μ)) (fun x=>16*cellLinearMass a x)
  norm_num only [PathIndex,MaxwellAveragedBlock.Cell,Fintype.card_fun,Fintype.card_fin,
    Nat.pow_succ,Nat.pow_zero,one_mul] at *
  simp_rw [he]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [←Finset.mul_sum]
  rw [sum_cellLinearMass]
  ring

theorem sum_pathBudget_le {n : ℕ} (a : Link 4 (doubleIndex n) → ℝ) (ha : ∀e,0≤a e) :
    (∑l : Link 4 n,∑ε : PathIndex,pathBudget a l ε)≤130*∑e : Link 4 (doubleIndex n),a e := by
  have h1:=sum_connectorBudget_le a ha
  have h2:=sum_endpoint_connectorBudget_le a ha
  simp only [pathBudget,Finset.sum_add_distrib]
  rw [sum_cells_linear,sum_cells_shift_linear]
  linarith only [h1,h2]

theorem sum_mean_difference_le {n : ℕ} (U V : Link 4 (doubleIndex n) → SU2) :
    (∑l : Link 4 n,‖mean U l-mean V l‖)≤(65/8:ℝ)*fieldChordDistance U V := by
  have hm (l : Link 4 n) : ‖mean U l-mean V l‖≤(1/16:ℝ)*∑ε : PathIndex,pathBudget (fieldChord U V) l ε := by
    rw [mean,mean,←smul_sub,←Finset.sum_sub_distrib,norm_smul]
    norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/16)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ε _=>norm_path_difference_le U V l ε))
  have h:=Finset.sum_le_sum (fun l (_ : l∈(Finset.univ : Finset (Link 4 n)))=>hm l)
  rw [←Finset.mul_sum] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (sum_pathBudget_le (fieldChord U V) (fieldChord_nonneg U V))
    (by norm_num : (0:ℝ)≤1/16)).trans_eq (by dsimp only [fieldChordDistance];ring))

lemma norm_holonomy_difference_le (u v : Fin 4 → SU2) :
    ‖quaternion (holonomy u)-quaternion (holonomy v)‖≤∑i : Fin 4,‖quaternion (u i)-quaternion (v i)‖ := by
  have h1:=norm_quaternion_mul_difference_le (u 0) (u 1) (v 0) (v 1)
  have h2:=norm_quaternion_mul_difference_le (u 0*u 1) (u 2)⁻¹ (v 0*v 1) (v 2)⁻¹
  have h3:=norm_quaternion_mul_difference_le (u 0*u 1*(u 2)⁻¹) (u 3)⁻¹ (v 0*v 1*(v 2)⁻¹) (v 3)⁻¹
  rw [norm_quaternion_inv_difference] at h2 h3
  change ‖quaternion (holonomy u)-quaternion (holonomy v)‖≤_ at h3
  rw [Fin.sum_univ_four]
  linarith only [h1,h2,h3]

lemma potential_difference_le (u v : SU2) :
    |SU2WilsonBlockIntegration.potential u-SU2WilsonBlockIntegration.potential v|≤‖quaternion u-quaternion v‖ := by
  have h:=abs_real_inner_le_norm (1:ℍ) (quaternion u-quaternion v)
  simp only [norm_one,one_mul,inner_sub_right,SU2WilsonAveragedHessian.inner_one] at h
  simp_rw [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re]
  have he : (1-(quaternion u).re)-(1-(quaternion v).re)=-((quaternion u).re-(quaternion v).re):=by ring
  rw [he,abs_neg]
  exact h

theorem totalAction_difference_le {n : ℕ} (U V : Link 4 n → SU2) :
    |SU2WilsonAssembly.ScaleTwo.totalAction n U-SU2WilsonAssembly.ScaleTwo.totalAction n V|≤
      6*fieldChordDistance U V := by
  rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply,SU2WilsonAssembly.ScaleTwo.totalAction_apply,←Finset.sum_sub_distrib]
  calc
    _≤∑p : Plaquette 4 n,|SU2WilsonBlockIntegration.potential (holonomy (fun i=>U (linkAt p i)))-
        SU2WilsonBlockIntegration.potential (holonomy (fun i=>V (linkAt p i)))|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑p : Plaquette 4 n,∑i : Fin 4,fieldChord U V (linkAt p i):=
      Finset.sum_le_sum (fun p _=>(potential_difference_le _ _).trans
        (norm_holonomy_difference_le (fun i=>U (linkAt p i)) (fun i=>V (linkAt p i))))
    _=_:=SU2WilsonAveragedCurvature.sum_linkAt_total (fieldChord U V)

open SU2WilsonAveragedBlock

lemma log_density_eq_sum {n : ℕ} (s : ℝ) (P : Field n) (U : Field (doubleIndex n)) :
    Real.log (density n s (P,U))=∑l : Link 4 n,Real.log (rho s (mean U l) (P l)) := by
  exact Real.log_prod (fun l (_ : l∈(Finset.univ : Finset (Link 4 n)))=>(rho_pos s _ _).ne')

theorem log_density_difference_le {n : ℕ} {s : ℝ} (hs : 0≤s)
    (P Q : Field n) (U V : Field (doubleIndex n)) :
    |Real.log (density n s (P,U))-Real.log (density n s (Q,V))|≤
      (65/4:ℝ)*s*fieldChordDistance U V+s*fieldChordDistance P Q := by
  rw [log_density_eq_sum,log_density_eq_sum,←Finset.sum_sub_distrib]
  calc
    _≤∑l : Link 4 n,|Real.log (rho s (mean U l) (P l))-Real.log (rho s (mean V l) (Q l))|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑l : Link 4 n,(2*s*‖mean U l-mean V l‖+s*‖quaternion (P l)-quaternion (Q l)‖):=
      Finset.sum_le_sum (fun l _=>logRho_difference_le hs (mean U l) (mean V l) (P l) (Q l) (norm_mean_le V l))
    _=2*s*(∑l : Link 4 n,‖mean U l-mean V l‖)+s*fieldChordDistance P Q:=by
      simp only [Finset.sum_add_distrib,←Finset.mul_sum,fieldChordDistance,fieldChord]
    _≤2*s*((65/8:ℝ)*fieldChordDistance U V)+s*fieldChordDistance P Q:=by
      exact add_le_add (mul_le_mul_of_nonneg_left (sum_mean_difference_le U V) (by positivity)) le_rfl
    _=_:=by ring

open SU2WilsonAveragedLaplace

lemma fieldChordDistance_nonneg {n : ℕ} (U V : Field n) : 0≤fieldChordDistance U V:=
  Finset.sum_nonneg (fun e _=>fieldChord_nonneg U V e)

lemma fieldChordDistance_self {n : ℕ} (U : Field n) : fieldChordDistance U U=0:=by
  simp only [fieldChordDistance,fieldChord,sub_self,norm_zero,Finset.sum_const_zero]

def historyChordDistance (n : ℕ) : (j : ℕ) → History n j → History n j → ℝ
  | 0,h,k=>fieldChordDistance h k
  | j+1,h,k=>fieldChordDistance h.1 k.1+historyChordDistance n j h.2 k.2

lemma historyChordDistance_nonneg (n : ℕ) : ∀j (h k : History n j),0≤historyChordDistance n j h k := by
  intro j
  induction j with
  | zero=>intro h k;exact fieldChordDistance_nonneg h k
  | succ j ih=>intro h k;exact add_nonneg (fieldChordDistance_nonneg h.1 k.1) (ih h.2 k.2)

lemma finestChordDistance_le (n : ℕ) (j : ℕ) (h k : History n j) :
    fieldChordDistance (finestField n j h) (finestField n j k)≤historyChordDistance n j h k := by
  cases j with
  | zero=>exact le_rfl
  | succ j=>exact le_add_of_nonneg_right (historyChordDistance_nonneg n j h.2 k.2)

lemma log_historyKernel_succ (n j : ℕ) (s : ℝ) (P : Field n) (h : History n (j+1)) :
    Real.log (historyKernel n s (j+1) (P,h))=
      Real.log (density (scaleIndex n (j+1)) s (finestField n j h.2,h.1))+
        Real.log (historyKernel n s j (P,h.2)) := by
  exact Real.log_mul (density_pos _ _ _).ne' (historyKernel_pos _ _ _ _).ne'

theorem log_historyKernel_difference_le (n : ℕ) {s : ℝ} (hs : 0≤s) : ∀j
    (P Q : Field n) (h k : History n j),
    |Real.log (historyKernel n s j (P,h))-Real.log (historyKernel n s j (Q,k))|≤
      s*((69/4:ℝ)*historyChordDistance n j h k-
        fieldChordDistance (finestField n j h) (finestField n j k)+fieldChordDistance P Q) := by
  intro j
  induction j with
  | zero=>
    intro P Q h k
    have hh:=log_density_difference_le hs P Q h k
    convert! hh using 1
    dsimp only [historyChordDistance,finestField]
    ring
  | succ j ih=>
    intro P Q h k
    have hn:=log_density_difference_le hs (finestField n j h.2) (finestField n j k.2) h.1 k.1
    have hp:=ih P Q h.2 k.2
    rw [log_historyKernel_succ,log_historyKernel_succ]
    have he (a b c d : ℝ) : (a+b)-(c+d)=(a-c)+(b-d):=by ring
    rw [he]
    exact (abs_add_le _ _).trans ((add_le_add hn hp).trans_eq (by
      dsimp only [historyChordDistance,finestField]
      ring))

theorem historyCost_difference_le (n j : ℕ) {α β : ℝ} (hβ : 0≤β) (hs : 0≤α*β)
    (P Q : Field n) (h k : History n j) :
    |historyCost n j β α (P,h)-historyCost n j β α (Q,k)|≤
      (6*β+18*(α*β))*historyChordDistance n j h k+(α*β)*fieldChordDistance P Q := by
  have hk:=log_historyKernel_difference_le n hs j P Q h k
  have hk' : |Real.log (historyKernel n (α*β) j (P,h))-Real.log (historyKernel n (α*β) j (Q,k))|≤
      18*(α*β)*historyChordDistance n j h k+(α*β)*fieldChordDistance P Q:=by
    apply hk.trans
    have hM:=mul_nonneg hs (historyChordDistance_nonneg n j h k)
    have hf:=mul_nonneg hs (fieldChordDistance_nonneg (finestField n j h) (finestField n j k))
    nlinarith only [hM,hf]
  have hS:=totalAction_difference_le (finestField n j h) (finestField n j k)
  have hS' : |SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j h)-
      SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j k)|≤
        6*historyChordDistance n j h k:=
    hS.trans (mul_le_mul_of_nonneg_left (finestChordDistance_le n j h k) (by norm_num))
  have he : historyCost n j β α (P,h)-historyCost n j β α (Q,k)=
      β*(SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j h)-
        SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j k))-
      (Real.log (historyKernel n (α*β) j (P,h))-Real.log (historyKernel n (α*β) j (Q,k))):=by
    simp only [historyCost,ContinuousMap.coe_mk]
    ring
  rw [he]
  calc
    _≤|β*(SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j h)-
        SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j k))|+
      |Real.log (historyKernel n (α*β) j (P,h))-Real.log (historyKernel n (α*β) j (Q,k))|:=abs_sub _ _
    _≤β*(6*historyChordDistance n j h k)+
        (18*(α*β)*historyChordDistance n j h k+(α*β)*fieldChordDistance P Q):=by
      rw [abs_mul,abs_of_nonneg hβ]
      exact add_le_add (mul_le_mul_of_nonneg_left hS' hβ) hk'
    _=_:=by ring

open WilsonBlockGauge SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory SU2WilsonAveragedFixedRoot

lemma norm_quaternion_mul_const_difference (u v r : SU2) :
    ‖quaternion (u*r)-quaternion (v*r)‖=‖quaternion u-quaternion v‖ := by
  rw [quaternion_mul,quaternion_mul,←sub_mul,norm_mul,norm_quaternion,mul_one]

lemma fieldChord_rootedSection (n : ℕ) (R : Field n) (u v : RootConfig n) (e : Link 4 (doubleIndex n)) :
    fieldChord (rootedSection n R u) (rootedSection n R v) e=
      rootedAmplitude n (fun i=>‖quaternion (u i)-quaternion (v i)‖) e := by
  obtain ⟨s,rfl⟩:=(blockIndexEquiv 4 n).surjective e
  dsimp only [rootedAmplitude]
  rw [Equiv.symm_apply_apply]
  rcases s with (i|i)|j
  · simp only [fieldChord,rootedSection,blockIndexEquiv_first,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_first,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first,Pi.one_apply,sub_self,norm_zero]
  · simp only [fieldChord,rootedSection,blockIndexEquiv_second,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_second,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first,Pi.one_apply,inv_one,one_mul,Pi.mul_apply]
    exact norm_quaternion_mul_const_difference _ _ _
  · by_cases hj : IsTree j.val
    · simp only [fieldChord,rootedSection,blockIndexEquiv_unused,
        SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_unused,
        SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_tree n (1,1) _ j hj,Pi.one_apply,
        dite_eq_left hj,sub_self,norm_zero]
    · simp only [fieldChord,rootedSection,blockIndexEquiv_unused,
        SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_unused,
        SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_cotree n (1,1) _ j hj,Pi.mul_apply,dite_eq_right hj]
      exact norm_quaternion_mul_const_difference _ _ _

lemma rootedAmplitude_sum (n : ℕ) (a : RootIndex n → ℝ) :
    (∑e : Link 4 (doubleIndex n),rootedAmplitude n a e)=∑i : RootIndex n,a i := by
  rw [←(blockIndexEquiv 4 n).sum_comp (rootedAmplitude n a)]
  simp only [rootedAmplitude,Equiv.symm_apply_apply,Fintype.sum_sum_type,Finset.sum_const_zero,zero_add]
  rw [←Fintype.sum_subtype_add_sum_subtype (fun j : UnusedLink 4 n=>IsTree j.val)
    (fun j=>if hj : IsTree j.val then (0:ℝ) else a (.inr ⟨j,hj⟩))]
  have ht (j : SU2WilsonAssembly.ScaleTwo.TreeGauge.TreeUnusedLink n) :
      (if hj : IsTree j.val.val then (0:ℝ) else a (.inr ⟨j.val,hj⟩))=0:=dite_eq_left j.property
  have hc (j : SU2WilsonAssembly.ScaleTwo.TreeGauge.CoTreeLink n) :
      (if hj : IsTree j.val.val then (0:ℝ) else a (.inr ⟨j.val,hj⟩))=a (.inr j):=dite_eq_right j.property
  simp only [ht,hc,Finset.sum_const_zero,zero_add]

lemma fieldChordDistance_rootedSection (n : ℕ) (R : Field n) (u v : RootConfig n) :
    fieldChordDistance (rootedSection n R u) (rootedSection n R v)=
      ∑i : RootIndex n,‖quaternion (u i)-quaternion (v i)‖ := by
  simp_rw [fieldChordDistance,fieldChord_rootedSection]
  exact rootedAmplitude_sum n _

theorem historyChordDistance_fixedRootMap (n : ℕ) : ∀j (V : Field n) (u v : NoiseConfig n j),
    historyChordDistance n j (fixedRootMap n j V u) (fixedRootMap n j V v)=
      ∑i : NoiseIndex n j,‖quaternion (u i)-quaternion (v i)‖ := by
  intro j
  induction j with
  | zero=>intro V u v;exact fieldChordDistance_rootedSection n V u v
  | succ j ih=>
    intro V u v
    change fieldChordDistance
      (rootedSection (scaleIndex n (j+1)) (referenceFamily n V (j+1)) (fun i=>u (.inr i)))
      (rootedSection (scaleIndex n (j+1)) (referenceFamily n V (j+1)) (fun i=>v (.inr i)))+
      historyChordDistance n j (fixedRootMap n j V (fun i=>u (.inl i)))
        (fixedRootMap n j V (fun i=>v (.inl i)))=
      ∑i : NoiseIndex n j ⊕ RootIndex (scaleIndex n (j+1)),‖quaternion (u i)-quaternion (v i)‖
    rw [fieldChordDistance_rootedSection,ih]
    exact (add_comm _ _).trans (Fintype.sum_sum_type
      (fun i : NoiseIndex n j ⊕ RootIndex (scaleIndex n (j+1))=>‖quaternion (u i)-quaternion (v i)‖)).symm

theorem fixedCost_l1_bound (n j : ℕ) {α β : ℝ} (hβ : 0≤β) (hs : 0≤α*β)
    (V : Field n) (u v : NoiseConfig n j) :
    |fixedCost n j β α V u-fixedCost n j β α V v|≤
      (6*β+18*(α*β))*(∑i : NoiseIndex n j,‖quaternion (u i)-quaternion (v i)‖) := by
  have h:=historyCost_difference_le n j hβ hs V V (fixedRootMap n j V u) (fixedRootMap n j V v)
  rw [historyChordDistance_fixedRootMap,fieldChordDistance_self,mul_zero,add_zero] at h
  exact h

def finiteEnergyConstant (β α : ℝ) : ℝ:=(12+36*α)*β

theorem fixedCost_update_bound (n j : ℕ) {α β : ℝ} (hα : 0≤α) (hβ : 0≤β)
    (V : Field n) (u : NoiseConfig n j) (i : NoiseIndex n j) (x y : SU2) :
    |fixedCost n j β α V (Function.update u i x)-fixedCost n j β α V (Function.update u i y)|≤
      finiteEnergyConstant β α := by
  have h:=fixedCost_l1_bound n j hβ (mul_nonneg hα hβ) V (Function.update u i x) (Function.update u i y)
  have he : (∑k : NoiseIndex n j,‖quaternion (Function.update u i x k)-quaternion (Function.update u i y k)‖)=
      ‖quaternion x-quaternion y‖:=by
    rw [Finset.sum_eq_single i]
    · simp only [Function.update_self]
    · intro k _ hki
      simp only [Function.update_of_ne hki,sub_self,norm_zero]
    · simp
  rw [he] at h
  have hq : ‖quaternion x-quaternion y‖≤2:=
    (norm_sub_le _ _).trans_eq (by rw [norm_quaternion,norm_quaternion];norm_num)
  apply h.trans
  have hm:=mul_le_mul_of_nonneg_left hq (by positivity : 0≤6*β+18*(α*β))
  exact hm.trans_eq (by unfold finiteEnergyConstant;ring)


open WilsonPinnedIntegral WilsonLocalResponse WilsonBlockElimination

section ProductProbability
variable {X E : Type*} [Fintype X] [DecidableEq X] [TopologicalSpace E] [CompactSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [TopologicalSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
lemma pin_compl_singleton (i : X) (b u : X → E) :
    pin ({i}ᶜ : Finset X) b u=Function.update b i (u i) := by
  funext k
  by_cases hk : k=i
  · subst k;simp [pin]
  · simp [pin,hk]

/-- Local density comparison for the exact generated conditional law. -/
theorem coordinate_density_minorization (ν : Measure E) [IsProbabilityMeasure ν]
    (W : C(X → E,ℝ)) {D : ℝ}
    (hratio : ∀ (b : X → E) (i : X) (x y : E),
      W (Function.update b i x)≤Real.exp D*W (Function.update b i y))
    (i : X) (b u : X → E) :
    Real.exp (-D)*average ν ({i}ᶜ : Finset X) W b≤W (pin ({i}ᶜ : Finset X) b u) := by
  let μ:=Measure.pi (fun _ : X=>ν)
  have h : average ν ({i}ᶜ : Finset X) W b≤Real.exp D*W (pin ({i}ᶜ : Finset X) b u):=by
    change (∫v,W (pin ({i}ᶜ : Finset X) b v) ∂μ)≤_
    calc
      _≤∫_v : X → E,Real.exp D*W (pin ({i}ᶜ : Finset X) b u) ∂μ:=by
        apply integral_mono
          (IntegralKernel.integrable_continuous_fun μ ((W.comp (pinMap ({i}ᶜ : Finset X))).curry b).continuous)
          (integrable_const _)
        intro v
        change W (pin ({i}ᶜ : Finset X) b v)≤Real.exp D*W (pin ({i}ᶜ : Finset X) b u)
        simpa only [pin_compl_singleton] using hratio b i (v i) (u i)
      _=_:=by simp [μ]
  calc
    _≤Real.exp (-D)*(Real.exp D*W (pin ({i}ᶜ : Finset X) b u)):=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _=_:=by rw [←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

def coordinateMark (χ : C(E,ℝ)) (i : X) : C(X → E,ℝ):=
  ⟨fun u=>χ (u i),χ.continuous.comp (continuous_apply i)⟩

omit [DecidableEq X] [CompactSpace E] [SecondCountableTopology E] in
lemma integral_coordinateMark (ν : Measure E) [IsProbabilityMeasure ν]
    (χ : C(E,ℝ)) (i : X) :
    (∫u : X → E,coordinateMark χ i u ∂Measure.pi (fun _ : X=>ν))=∫x,χ x ∂ν := by
  have hp:=measurePreserving_eval (fun _ : X=>ν) i
  have h:=integral_map_of_stronglyMeasurable (μ:=Measure.pi (fun _ : X=>ν)) hp.measurable χ.continuous.stronglyMeasurable
  rw [hp.map_eq] at h
  exact h.symm

/-- Every one-coordinate mark misses a fixed amount of its Haar deficit,
even after conditioning on all other coordinates. -/
theorem coordinate_project_le (ν : Measure E) [IsProbabilityMeasure ν]
    (W : C(X → E,ℝ)) (hW : ∀u,0<W u) {D : ℝ}
    (hratio : ∀ (b : X → E) (i : X) (x y : E),
      W (Function.update b i x)≤Real.exp D*W (Function.update b i y))
    (χ : C(E,ℝ)) (hχ : ∀x,χ x≤1) (i : X) (b : X → E) :
    weightedProject ν W hW ({i}ᶜ : Finset X) (coordinateMark χ i) b≤
      1-Real.exp (-D)*(1-∫x,χ x ∂ν) := by
  let μ:=Measure.pi (fun _ : X=>ν)
  let held : Finset X:={i}ᶜ
  have hwi : Integrable (fun u : X → E=>W (pin held b u)) μ:=
    IntegralKernel.integrable_continuous_fun μ ((W.comp (pinMap held)).curry b).continuous
  have hci : Integrable (fun u : X → E=>χ (u i)) μ:=
    IntegralKernel.integrable_continuous_fun μ (coordinateMark χ i).continuous
  have hwci : Integrable (fun u : X → E=>W (pin held b u)*χ (u i)) μ:=by
    have h:=IntegralKernel.integrable_continuous_fun μ
      ((((W*(coordinateMark χ i)).comp (pinMap held)).curry b).continuous)
    change Integrable (fun u : X → E=>W (pin held b u)*χ (pin held b u i)) μ at h
    simpa only [held,pin,Finset.mem_compl,Finset.mem_singleton,not_true_eq_false,↓reduceIte] using h
  have hlow : Real.exp (-D)*average ν held W b*(1-∫x,χ x ∂ν)≤
      average ν held W b-average ν held (W*coordinateMark χ i) b:=by
    have h:=integral_mono (((integrable_const (1:ℝ)).sub hci).const_mul (Real.exp (-D)*average ν held W b))
      (hwi.sub hwci)
      (fun u : X → E=>
        (mul_le_mul_of_nonneg_right (coordinate_density_minorization ν W hratio i b u)
          (sub_nonneg.mpr (hχ (u i)))).trans_eq (by dsimp only [held,Pi.sub_apply];ring))
    rw [integral_const_mul] at h
    simp only [Pi.sub_apply] at h
    rw [integral_sub (integrable_const 1) hci,integral_sub hwi hwci] at h
    have hm : (∫u : X → E,χ (u i) ∂μ)=∫x,χ x ∂ν:=integral_coordinateMark ν χ i
    rw [hm] at h
    simpa only [integral_const,μ,probReal_univ,smul_eq_mul,one_mul,ContinuousMap.mul_apply,
      average_apply,coordinateMark,ContinuousMap.coe_mk,pin,Finset.mem_compl,Finset.mem_singleton,
      not_true_eq_false,↓reduceIte,held] using h
  change average ν held (W*coordinateMark χ i) b/average ν held W b≤_
  apply (div_le_iff₀ (average_pos ν held W hW b)).mpr
  nlinarith only [hlow]

lemma weightedProject_mul_local (ν : Measure E) [IsProbabilityMeasure ν]
    (W : C(X → E,ℝ)) (hW : ∀u,0<W u) (held : Finset X)
    (F G : C(X → E,ℝ)) (hF : DependsOn held F) :
    weightedProject ν W hW held (F*G)=F*weightedProject ν W hW held G := by
  ext b
  change average ν held (W*(F*G)) b/average ν held W b=
    F b*(average ν held (W*G) b/average ν held W b)
  rw [show W*(F*G)=(W*G)*F by ring,average_mul_of_local ν held (W*G) F hF]
  simp only [ContinuousMap.mul_apply]
  ring

lemma weightedProject_of_local (ν : Measure E) [IsProbabilityMeasure ν]
    (W : C(X → E,ℝ)) (hW : ∀u,0<W u) (held : Finset X)
    (F : C(X → E,ℝ)) (hF : DependsOn held F) :
    weightedProject ν W hW held F=F := by
  ext b
  change average ν held (W*F) b/average ν held W b=F b
  rw [average_mul_of_local ν held W F hF]
  exact mul_div_cancel_left₀ _ (average_pos ν held W hW b).ne'

lemma expectation_mul_coordinate_le (ν : Measure E) [IsProbabilityMeasure ν]
    (W : C(X → E,ℝ)) (hW : ∀u,0<W u) (i : X)
    (F G : C(X → E,ℝ)) (hF : DependsOn ({i}ᶜ : Finset X) F) (hF0 : ∀u,0≤F u)
    {q : ℝ} (hq : ∀b,weightedProject ν W hW ({i}ᶜ : Finset X) G b≤q) :
    expectation (Measure.pi (fun _ : X=>ν)) W (F*G)≤
      q*expectation (Measure.pi (fun _ : X=>ν)) W F := by
  let μ:=Measure.pi (fun _ : X=>ν)
  let held : Finset X:={i}ᶜ
  calc
    _=expectation μ (average ν held W) (weightedProject ν W hW held (F*G)):=
      (expectation_weightedProject ν W hW held (F*G)).symm
    _=expectation μ (average ν held W) (F*weightedProject ν W hW held G):=by
      rw [weightedProject_mul_local ν W hW held F G hF]
    _≤expectation μ (average ν held W) (ContinuousMap.const _ q*F):=by
      apply expectation_mono μ _ _ _ (average_pos ν held W hW)
      intro b
      change F b*weightedProject ν W hW held G b≤q*F b
      exact (mul_le_mul_of_nonneg_left (hq b) (hF0 b)).trans_eq (mul_comm _ _)
    _=q*expectation μ (average ν held W) F:=expectation_const_mul μ _ _ _
    _=q*expectation μ W F:=by
      have h:=expectation_weightedProject ν W hW held F
      rw [weightedProject_of_local ν W hW held F hF] at h
      rw [h]

def productMark (χ : C(E,ℝ)) (s : Finset X) : C(X → E,ℝ):=∏i∈s,coordinateMark χ i

omit [Fintype X] [DecidableEq X] [CompactSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] in
lemma productMark_nonneg (χ : C(E,ℝ)) (hχ : ∀x,0≤χ x) (s : Finset X) (u : X → E) :
    0≤productMark χ s u := by
  simp only [productMark,ContinuousMap.coe_prod,Finset.prod_apply]
  exact Finset.prod_nonneg (fun i _=>hχ _)

omit [CompactSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma productMark_local (χ : C(E,ℝ)) (s : Finset X) (i : X) (hi : i∉s) :
    DependsOn ({i}ᶜ : Finset X) (productMark χ s) := by
  intro u v huv
  simp only [productMark,ContinuousMap.coe_prod,Finset.prod_apply]
  apply Finset.prod_congr rfl
  intro k hk
  change χ (u k)=χ (v k)
  apply congrArg χ
  apply huv k
  simp only [Finset.mem_compl,Finset.mem_singleton]
  intro he
  exact hi (he ▸ hk)

/-- Iterated conditional transport retains the actual generated density at
each elimination; no independence of the interacting coordinates is used. -/
theorem expectation_productMark_le (ν : Measure E) [IsProbabilityMeasure ν]
    (W : C(X → E,ℝ)) (hW : ∀u,0<W u) (χ : C(E,ℝ)) (hχ : ∀x,0≤χ x)
    {q : ℝ} (hq0 : 0≤q)
    (hq : ∀i b,weightedProject ν W hW ({i}ᶜ : Finset X) (coordinateMark χ i) b≤q)
    (s : Finset X) :
    expectation (Measure.pi (fun _ : X=>ν)) W (productMark χ s)≤q^s.card := by
  induction s using Finset.induction_on with
  | empty=>
    simp only [productMark,Finset.prod_empty,Finset.card_empty,pow_zero]
    exact (expectation_one _ W hW).le
  | @insert i s hi ih=>
    have he : productMark χ (insert i s)=productMark χ s*coordinateMark χ i:=by
      unfold productMark
      rw [Finset.prod_insert hi,mul_comm]
    rw [he,Finset.card_insert_of_notMem hi,pow_succ]
    calc
      _≤q*expectation (Measure.pi (fun _ : X=>ν)) W (productMark χ s):=
        expectation_mul_coordinate_le ν W hW i _ _ (productMark_local χ s i hi)
          (productMark_nonneg χ hχ s) (hq i)
      _≤q*q^s.card:=mul_le_mul_of_nonneg_left ih hq0
      _=_:=mul_comm _ _

end ProductProbability

lemma fixedWeight_pos (n j : ℕ) (β α : ℝ) (V : Field n) (u : NoiseConfig n j) :
    0<fixedWeight n j β α V u:=Real.exp_pos _

theorem fixedWeight_update_ratio (n j : ℕ) {α β : ℝ} (hα : 0≤α) (hβ : 0≤β)
    (V : Field n) (u : NoiseConfig n j) (i : NoiseIndex n j) (x y : SU2) :
    fixedWeight n j β α V (Function.update u i x)≤
      Real.exp (finiteEnergyConstant β α)*fixedWeight n j β α V (Function.update u i y) := by
  have h:= (abs_le.mp (fixedCost_update_bound n j hα hβ V u i x y)).1
  change Real.exp (-fixedCost n j β α V (Function.update u i x))≤
    Real.exp (finiteEnergyConstant β α)*Real.exp (-fixedCost n j β α V (Function.update u i y))
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [h]

theorem fixedWeight_coordinate_minorization (n j : ℕ) {α β : ℝ} (hα : 0≤α) (hβ : 0≤β)
    (V : Field n) (i : NoiseIndex n j) (b u : NoiseConfig n j) :
    Real.exp (-finiteEnergyConstant β α)*average volume ({i}ᶜ : Finset (NoiseIndex n j))
      (fixedWeight n j β α V) b≤fixedWeight n j β α V (pin ({i}ᶜ : Finset (NoiseIndex n j)) b u) :=
  coordinate_density_minorization volume _ (fixedWeight_update_ratio n j hα hβ V) i b u


open SU2WilsonBlockIntegration.Thermal

/-- A continuous cutoff equal to one on the positive scalar cap. -/
def smallFieldCutoff : C(SU2,ℝ):=⟨fun u=>min 1 (max 0 (2*scalar u)),by fun_prop⟩

lemma smallFieldCutoff_bounds (u : SU2) : 0≤smallFieldCutoff u ∧ smallFieldCutoff u≤1:=by
  change 0 ≤ min 1 (max 0 (2 * scalar u)) ∧ min 1 (max 0 (2 * scalar u)) ≤ (1 : ℝ)
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma smallFieldCutoff_eq_one (u : SU2) (hu : (1:ℝ)/2≤scalar u) : smallFieldCutoff u=1:=by
  change min 1 (max 0 (2 * scalar u)) = (1:ℝ)
  apply min_eq_left
  apply le_max_of_le_right
  linarith only [hu]

lemma smallFieldCutoff_expChart {A : SU2WilsonCoordinates.Vector} (hA : ‖A‖≤1) :
    smallFieldCutoff (expChart A)=1 := by
  apply smallFieldCutoff_eq_one
  rw [scalar_expChart]
  have hs : ‖A‖^2≤1:=by nlinarith [norm_nonneg A]
  nlinarith only [hs,Real.one_sub_sq_div_two_le_cos (x:=‖A‖)]

lemma smallFieldCutoff_antipodal (u : SU2) :
    smallFieldCutoff u+smallFieldCutoff (axis 0 Real.pi*u)≤1 := by
  have he : scalar (axis 0 Real.pi*u)= -scalar u:=by
    simp only [scalar_axis,Real.cos_pi,Real.sin_pi,neg_one_mul,zero_mul,add_zero]
  by_cases hu : 0≤scalar u
  · have hz : smallFieldCutoff (axis 0 Real.pi*u)=0:=by
      change min 1 (max 0 (2*scalar (axis 0 Real.pi*u)))=0
      rw [he,max_eq_left (by linarith only [hu] : 2*(-scalar u)≤0),min_eq_right (by norm_num : (0:ℝ)≤1)]
    rw [hz,add_zero]
    exact (smallFieldCutoff_bounds u).2
  · have hz : smallFieldCutoff u=0:=by
      change min 1 (max 0 (2*scalar u))=0
      rw [max_eq_left (by linarith only [hu] : 2*scalar u≤0),min_eq_right (by norm_num : (0:ℝ)≤1)]
    rw [hz,zero_add]
    exact (smallFieldCutoff_bounds _).2

lemma smallFieldCutoff_haar_mean_le_half :
    (∫u : SU2,smallFieldCutoff u)≤(1:ℝ)/2 := by
  have hi0 : Integrable (fun u : SU2=>smallFieldCutoff u) volume:=
    IntegralKernel.integrable_continuous_fun volume smallFieldCutoff.continuous
  have hi1 : Integrable (fun u : SU2=>smallFieldCutoff (axis 0 Real.pi*u)) volume:=
    IntegralKernel.integrable_continuous_fun volume (by fun_prop)
  have h:=integral_mono (hi0.add hi1) (integrable_const (1:ℝ)) smallFieldCutoff_antipodal
  simp only [Pi.add_apply] at h
  rw [integral_add hi0 hi1,
    integral_mul_left_eq_self (μ:=(volume : Measure SU2)) (fun u=>smallFieldCutoff u) (axis 0 Real.pi)] at h
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul] at h
  linarith only [h]

/-- Fixed before volume, finite depth, and every retained background. -/
def chartFactor (β α : ℝ) : ℝ:=1-Real.exp (-finiteEnergyConstant β α)/2

lemma chartFactor_bounds {α β : ℝ} (hα : 0≤α) (hβ : 0≤β) :
    0≤chartFactor β α ∧ chartFactor β α<1 := by
  have hD : 0≤finiteEnergyConstant β α:=by unfold finiteEnergyConstant;positivity
  have he : Real.exp (-finiteEnergyConstant β α)≤1:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr hD)
  have hp:=Real.exp_pos (-finiteEnergyConstant β α)
  unfold chartFactor
  constructor <;> linarith only [he,hp]

theorem fixedWeight_coordinate_cutoff_le (n j : ℕ) {α β : ℝ} (hα : 0≤α) (hβ : 0≤β)
    (V : Field n) (i : NoiseIndex n j) (b : NoiseConfig n j) :
    weightedProject volume (fixedWeight n j β α V) (fixedWeight_pos n j β α V)
      ({i}ᶜ : Finset (NoiseIndex n j)) (coordinateMark smallFieldCutoff i) b≤chartFactor β α := by
  have h:=coordinate_project_le volume (fixedWeight n j β α V) (fixedWeight_pos n j β α V)
    (fixedWeight_update_ratio n j hα hβ V) smallFieldCutoff (fun u=>(smallFieldCutoff_bounds u).2) i b
  apply h.trans
  have he:=mul_le_mul_of_nonneg_left smallFieldCutoff_haar_mean_le_half
    (Real.exp_pos (-finiteEnergyConstant β α)).le
  unfold chartFactor
  nlinarith only [he]

theorem fixedWeight_product_cutoff_le (n j : ℕ) {α β : ℝ} (hα : 0≤α) (hβ : 0≤β)
    (V : Field n) (s : Finset (NoiseIndex n j)) :
    expectation (volume : Measure (NoiseConfig n j)) (fixedWeight n j β α V)
      (productMark smallFieldCutoff s)≤chartFactor β α^s.card :=
  expectation_productMark_le volume _ (fixedWeight_pos n j β α V) smallFieldCutoff
    (fun u=>(smallFieldCutoff_bounds u).1) (chartFactor_bounds hα hβ).1
    (fixedWeight_coordinate_cutoff_le n j hα hβ V) s

/-- The actual posterior under independent rooted Haar coordinates. -/
def fixedLaw (n j : ℕ) (β α : ℝ) (V : Field n) : Measure (NoiseConfig n j):=
  normalizedLaw volume (fixedWeight n j β α V)

instance fixedLaw_probability (n j : ℕ) (β α : ℝ) (V : Field n) :
    IsProbabilityMeasure (fixedLaw n j β α V):=
  isProbabilityMeasure_normalizedLaw volume _ (fixedWeight_pos n j β α V)

/-- The set whose every selected coordinate lies in a fixed scalar cap. -/
def coordinateCap (n j : ℕ) (s : Finset (NoiseIndex n j)) : Set (NoiseConfig n j):=
  {u | ∀i∈s,(1:ℝ)/2≤scalar (u i)}

theorem fixedLaw_coordinateCap_le (n j : ℕ) {α β : ℝ} (hα : 0≤α) (hβ : 0≤β)
    (V : Field n) (s : Finset (NoiseIndex n j)) :
    (fixedLaw n j β α V).real (coordinateCap n j s)≤chartFactor β α^s.card := by
  let μ:=fixedLaw n j β α V
  let F:=productMark smallFieldCutoff s
  have hF0 : ∀u : NoiseConfig n j,0≤F u:=productMark_nonneg smallFieldCutoff
    (fun u=>(smallFieldCutoff_bounds u).1) s
  have hFI:=IntegralKernel.integrable_continuous_fun μ F.continuous
  have h:=hFI.measure_le_integral (Eventually.of_forall hF0)
    (s:=coordinateCap n j s) (by
      intro u hu
      change 1≤(productMark smallFieldCutoff s) u
      simp only [productMark,ContinuousMap.coe_prod,Finset.prod_apply]
      have he : (∏i∈s,coordinateMark smallFieldCutoff i u)=1:=by
        apply Finset.prod_eq_one
        intro i hi
        exact smallFieldCutoff_eq_one (u i) (hu i hi)
      exact he.ge)
  have hr:=ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (integral_nonneg hF0)] at hr
  have he : (∫u,F u ∂μ)=expectation volume (fixedWeight n j β α V) F:=
    integral_normalizedLaw volume _ (fixedWeight_pos n j β α V) F
  rw [he] at hr
  exact hr.trans (fixedWeight_product_cutoff_le n j hα hβ V s)

lemma volume_le_noiseCard (n : ℕ) : ∀j,n+3≤Fintype.card (NoiseIndex n j) := by
  have hl : n+3≤Fintype.card (Link 4 n):=by
    have hi : Function.Injective (fun z : ZMod (n+3)=>(fun _ : Fin 4=>z,(0 : Fin 4))):=by
      intro x y h
      exact congrFun (congrArg Prod.fst h) 0
    simpa only [ZMod.card] using Fintype.card_le_of_injective _ hi
  intro j
  induction j with
  | zero=>
    change n+3≤Fintype.card (Link 4 n ⊕ SU2WilsonAssembly.ScaleTwo.TreeGauge.CoTreeLink n)
    rw [Fintype.card_sum]
    omega
  | succ j ih=>
    change n+3≤Fintype.card (NoiseIndex n j ⊕ RootIndex (scaleIndex n (j+1)))
    rw [Fintype.card_sum]
    omega

/-- At every fixed finite coupling, the full all-small-coordinate chart has
vanishing posterior mass as the spatial volume grows, even at varying depth. -/
theorem tendsto_fixedLaw_all_coordinates_small {α β : ℝ} (hα : 0≤α) (hβ : 0≤β)
    (depth : ℕ → ℕ) (V : (n : ℕ) → Field n) :
    Tendsto (fun n=>(fixedLaw n (depth n) β α (V n)).real (coordinateCap n (depth n) Finset.univ))
      atTop (nhds 0) := by
  have hq:=chartFactor_bounds hα hβ
  apply squeeze_zero (fun n=>ENNReal.toReal_nonneg) (fun n=>?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1 hq.2)
  have h:=fixedLaw_coordinateCap_le n (depth n) hα hβ (V n) Finset.univ
  simp only [Finset.card_univ] at h
  apply h.trans
  exact pow_le_pow_of_le_one hq.1 hq.2.le (by have hn:=volume_le_noiseCard n (depth n);omega)


lemma chartBall_subset_scalar_cap {r : ℝ} (hr : r≤1) :
    chartBall r⊆{u : SU2 | (1:ℝ)/2≤scalar u} := by
  rintro u ⟨A,hA,rfl⟩
  have hnorm : ‖A‖≤1:=(by simpa only [Metric.mem_ball,dist_zero_right] using hA : ‖A‖<r).le.trans hr
  change (1:ℝ)/2≤scalar (expChart A)
  rw [scalar_expChart]
  have hs : ‖A‖^2≤1:=by nlinarith [norm_nonneg A]
  nlinarith only [hs,Real.one_sub_sq_div_two_le_cos (x:=‖A‖)]

/-- The actual global small logarithmic chart, uniformly over arbitrary
retained backgrounds and arbitrary finite depth choices, cannot concentrate
at fixed finite beta as the volume grows. -/
theorem tendsto_fixedLaw_global_chart {α β : ℝ} (hα : 0≤α) (hβ : 0≤β)
    (depth : ℕ → ℕ) (V : (n : ℕ) → Field n) (r : ℕ → ℝ) (hr : ∀n,r n≤1) :
    Tendsto (fun n=>(fixedLaw n (depth n) β α (V n)).real
      (Set.univ.pi (fun _ : NoiseIndex n (depth n)=>chartBall (r n)))) atTop (nhds 0) := by
  apply squeeze_zero (fun n=>ENNReal.toReal_nonneg) (fun n=>?_)
    (tendsto_fixedLaw_all_coordinates_small hα hβ depth V)
  refine measureReal_mono (μ:=fixedLaw n (depth n) β α (V n)) ?_ (by finiteness)
  intro u hu i _hi
  exact chartBall_subset_scalar_cap (hr n) (hu i (Set.mem_univ i))


/-- Normalized, exact one-coordinate density under the actual history. -/
theorem fixedWeight_conditional_density_lower (n j : ℕ) {α β : ℝ}
    (hα : 0≤α) (hβ : 0≤β) (V : Field n) (i : NoiseIndex n j) (b u : NoiseConfig n j) :
    Real.exp (-finiteEnergyConstant β α)≤
      fixedWeight n j β α V (pin ({i}ᶜ : Finset (NoiseIndex n j)) b u)/
        average volume ({i}ᶜ : Finset (NoiseIndex n j)) (fixedWeight n j β α V) b := by
  apply (le_div_iff₀ (average_pos volume _ _ (fixedWeight_pos n j β α V) b)).mpr
  exact fixedWeight_coordinate_minorization n j hα hβ V i b u

/-- The product chart of the proved local Hessian theorem is covered by the
global chart mass obstruction, at every fixed finite coupling. -/
theorem tendsto_fixedLaw_localHessian_chart {α β : ℝ} (hα : 0<α) (hβ : 0≤β)
    (depth : ℕ → ℕ) (V : (n : ℕ) → Field n) :
    Tendsto (fun n=>(fixedLaw n (depth n) β α (V n)).real
      (Set.univ.pi (fun _ : NoiseIndex n (depth n)=>chartBall (fixedSmallFieldRadius α (depth n)))))
      atTop (nhds 0) := by
  apply tendsto_fixedLaw_global_chart hα.le hβ depth V _
  intro n
  exact (min_le_left _ _).trans (by norm_num : (1:ℝ)/128≤1)

/-! ## Forward kernel noise and local coherence under the actual law

Every forward conditional kernel has uniform factorial mismatch moments,
including at zero centers. Products pay arbitrary selected mismatch patterns
under any actual positive generated fine prior. Zero centers have zero
weighted mismatch, so their loss of stiffness is kept separately.

For the original Wilson starting family, a local physical plaquette source
pays the path-mean defect and gives unrestricted thermal eighth moments of
both the quaternion-mean mismatch and a genuine group-valued reference-path
mismatch. All field-dependent kernel normalizers remain in the joint law.
The reference path is not a replacement implementing block. Propagation of
these sources through generated priors, reverse fixed-retained fluctuations,
nonquiet interfaces and the signed susceptibility reserve are not proved.
-/

section ForwardKernelNoise
open SU2WilsonAveragedNormalizer SU2WilsonAveragedClassical SU2WilsonAveragedBlock
open SU2WilsonAveragedCurvature WilsonBlockElimination

/-- An exact Laplace bound for actual normalized Haar noise, at every center
including zero. No Gaussian approximation or center-length premise is used. -/
theorem kernel_mismatch_exp_moment_le {s t : ℝ} (hs : 0≤s)
    (ht : 0≤t) (ht1 : t≤1/2) (q : ℍ) :
    (∫v : SU2, Real.exp (t*s*(‖q‖-pairing v q))*rho s q v)≤Real.exp (16*t) := by
  have hscale (a b : ℝ) : radialZ a b=radialZ (a*b) 1 := by
    simp only [radialZ_eq,mul_one]
  have hz : Z ((1-t)*s) q=radialZ (s*‖q‖) (1-t) := by
    rw [Z_eq_radial]
    change radialZ ((1-t)*s) ‖q‖=radialZ (s*‖q‖) (1-t)
    rw [hscale ((1-t)*s) ‖q‖,hscale (s*‖q‖) (1-t)]
    congr 1
    ring
  have hz0 : Z s q=radialZ (s*‖q‖) 1 := by
    rw [Z_eq_radial]
    exact hscale s ‖q‖
  have he : (∫v : SU2, Real.exp (t*s*(‖q‖-pairing v q))*rho s q v)=
      Real.exp (t*s*‖q‖)*Z ((1-t)*s) q/Z s q := by
    simp only [rho]
    simp_rw [←mul_div_assoc]
    rw [integral_div]
    have hp (v : SU2) : Real.exp (t*s*(‖q‖-pairing v q))*weight s q v=
        Real.exp (t*s*‖q‖)*weight ((1-t)*s) q v := by
      simp only [weight,ContinuousMap.coe_mk,←Real.exp_add]
      congr 1
      ring
    simp_rw [hp]
    rw [integral_const_mul]
    rfl
  rw [he]
  have hp : 0<Real.exp (t*s*‖q‖)*Z ((1-t)*s) q/Z s q :=
    div_pos (mul_pos (Real.exp_pos _) (Z_pos _ _)) (Z_pos _ _)
  have hl : Real.log (Real.exp (t*s*‖q‖)*Z ((1-t)*s) q/Z s q)=
      radialRemainder (s*‖q‖) (1-t) := by
    rw [Real.log_div (mul_pos (Real.exp_pos _) (Z_pos _ _)).ne' (Z_pos _ _).ne',
      Real.log_mul (Real.exp_pos _).ne' (Z_pos _ _).ne',Real.log_exp,hz,hz0]
    unfold radialRemainder
    ring
  rw [←Real.exp_log hp]
  apply Real.exp_le_exp.mpr
  rw [hl]
  have h:=radialRemainder_le (mul_nonneg hs (norm_nonneg q))
    (show (1/2:ℝ)≤1-t by linarith) (show 1-t≤1 by linarith)
  nlinarith only [h]

/-- All polynomial orders have explicit factorial bounds under the same
actual kernel. The normalized mismatch is `s*(norm(q)-pairing(v,q))`. -/
theorem kernel_mismatch_moment_le {s : ℝ} (hs : 0≤s) (q : ℍ) (k : ℕ) :
    (∫v : SU2, (s*(‖q‖-pairing v q))^k*rho s q v)≤
      (k.factorial:ℝ)*Real.exp 8/(1/2:ℝ)^k := by
  let H : C(SU2,ℝ):=⟨fun v=>s*(‖q‖-pairing v q),by fun_prop⟩
  have hH (v : SU2) : 0≤H v :=
    mul_nonneg hs (sub_nonneg.mpr (abs_le.mp (abs_pairing_le v q)).2)
  have he (F : C(SU2,ℝ)) : expectation volume (weight s q) F=
      ∫v : SU2,F v*rho s q v := by
    unfold expectation
    simp only [rho,←mul_div_assoc,integral_div]
    congr 1
    exact integral_congr_ae (ae_of_all _ (fun _=>mul_comm _ _))
  have hsource : expectation volume (weight s q)
      ⟨fun v=>Real.exp ((1/2:ℝ)*H v),by fun_prop⟩≤Real.exp 8 := by
    rw [he]
    have h:=kernel_mismatch_exp_moment_le (t:=(1/2:ℝ)) hs (by norm_num) (by norm_num) q
    norm_num only [show (16:ℝ)*(1/2)=8 by norm_num] at h
    simpa only [H,ContinuousMap.coe_mk,mul_assoc] using h
  have h:=expectation_pow_le_of_exp volume (weight s q) H (weight_pos s q) hH
    (by norm_num : (0:ℝ)<1/2) hsource k
  rwa [he] at h

/-- Conditional on any fine field, arbitrary link weights in `[0,1/2]`
have a volume-independent exponential cost per unit weight. -/
theorem kernel_field_mismatch_exp_moment_le (n : ℕ) {s : ℝ} (hs : 0≤s)
    (t : Link 4 n → ℝ) (ht : ∀l,0≤t l) (ht1 : ∀l,t l≤1/2)
    (U : Field (doubleIndex n)) :
    (∫V : Field n, Real.exp (s*∑l,t l*softGap V U l)*density n s (V,U))≤
      Real.exp (16*∑l,t l) := by
  have he (V : Field n) : Real.exp (s*∑l,t l*softGap V U l)*density n s (V,U)=
      ∏l : Link 4 n,Real.exp (t l*s*(‖mean U l‖-pairing (V l) (mean U l)))*
        rho s (mean U l) (V l) := by
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [←Real.exp_sum]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro l _
    unfold softGap
    ring
  simp_rw [he]
  rw [volume_pi,integral_fintype_prod_eq_prod
    (μ:=fun _ : Link 4 n=>(volume : Measure SU2))
    (f:=fun l v=>Real.exp (t l*s*(‖mean U l‖-pairing v (mean U l)))*rho s (mean U l) v)]
  calc
    _ ≤ ∏l : Link 4 n,Real.exp (16*t l) := Finset.prod_le_prod₀
      (fun l _=>integral_nonneg (fun v=>mul_nonneg (Real.exp_pos _).le (rho_pos _ _ _).le))
      (fun l _=>kernel_mismatch_exp_moment_le hs (ht l) (ht1 l) (mean U l))
    _ = _ := by rw [←Real.exp_sum,mul_sum]

/-- The exact forward noise source remains bounded after every nonnegative
    continuous fine-field insertion. All prior and kernel normalizers remain. -/
theorem jointLaw_weighted_mismatch_source_le (n : ℕ) {s : ℝ} (hs : 0≤s)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀U,0<W U)
    (G : C(Field (doubleIndex n),ℝ)) (hG : ∀U,0≤G U)
    (t : Link 4 n→ℝ) (ht : ∀l,0≤t l) (ht1 : ∀l,t l≤1/2) :
    (∫p,Real.exp (s*∑l,t l*softGap p.1 p.2 l)*G p.2 ∂jointLaw n s W)≤
      Real.exp (16*∑l,t l)*(∫U,G U ∂fineLaw n W) := by
  let F : C(Field n × Field (doubleIndex n),ℝ):=
    ⟨fun p=>Real.exp (s*∑l,t l*softGap p.1 p.2 l)*G p.2,by unfold softGap;fun_prop⟩
  change (∫p,F p ∂jointLaw n s W)≤_
  rw [jointLaw,integral_normalizedLaw _ _ (WilsonKernelTransport.joint_pos volume (kernel n s) W hW),
    fineLaw,integral_normalizedLaw _ _ hW]
  unfold expectation
  rw [WilsonKernelTransport.partition_joint,←mul_div_assoc]
  apply (div_le_div_iff_of_pos_right (partition_pos volume W hW)).mpr
  have hi : Integrable
      (fun p : Field n × Field (doubleIndex n)=>
        WilsonKernelTransport.joint volume (kernel n s) W p*F p) (volume.prod volume) :=
    IntegralKernel.integrable_continuous_fun _
      ((WilsonKernelTransport.joint volume (kernel n s) W).continuous.mul F.continuous)
  rw [integral_prod_symm _ hi]
  have hfun (U : Field (doubleIndex n)) :
      (∫V : Field n,WilsonKernelTransport.joint volume (kernel n s) W (V,U)*F (V,U))=
        (W U*G U)*(∫V : Field n,Real.exp (s*∑l,t l*softGap V U l)*density n s (V,U)) := by
    simp only [WilsonKernelTransport.joint,WilsonKernelTransport.fineMark,
      ContinuousMap.mul_apply,ContinuousMap.coe_mk,kernel,F]
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (fun _=>by ring)
  simp_rw [hfun]
  rw [show Real.exp (16*∑l,t l)*(∫U,W U*G U)=
      ∫U,(W U*G U)*Real.exp (16*∑l,t l) by rw [integral_mul_const];ring]
  apply integral_mono
  · have hh:=hi.integral_prod_right
    simpa only [hfun] using hh
  · exact IntegralKernel.integrable_continuous_fun _ ((W.continuous.mul G.continuous).mul continuous_const)
  · intro U
    exact mul_le_mul_of_nonneg_left (kernel_field_mismatch_exp_moment_le n hs t ht ht1 U)
      (mul_nonneg (hW U).le (hG U))

/-- The forward-kernel bound survives every actual positive current prior.
The retained field is integrated with its generated law; this is not a
reverse conditional estimate at a fixed retained field. -/
theorem jointLaw_mismatch_exp_moment_le (n : ℕ) {s : ℝ} (hs : 0≤s)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀U,0<W U)
    (t : Link 4 n → ℝ) (ht : ∀l,0≤t l) (ht1 : ∀l,t l≤1/2) :
    (∫p,Real.exp (s*∑l,t l*softGap p.1 p.2 l) ∂jointLaw n s W)≤
      Real.exp (16*∑l,t l) := by
  let : IsProbabilityMeasure (fineLaw n W):=isProbabilityMeasure_normalizedLaw volume W hW
  have h:=jointLaw_weighted_mismatch_source_le n hs W hW 1 (fun _=>by simp) t ht ht1
  simpa using h

theorem jointLaw_selected_mismatch_exp_moment_le (n : ℕ) {s t : ℝ} (hs : 0≤s)
    (ht : 0≤t) (ht1 : t≤1/2)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀U,0<W U) (S : Finset (Link 4 n)) :
    (∫p,Real.exp (t*s*(∑l∈S,softGap p.1 p.2 l)) ∂jointLaw n s W)≤
      Real.exp (16*t*S.card) := by
  have h:=jointLaw_mismatch_exp_moment_le n hs W hW
    (fun l=>if l∈S then t else 0)
    (fun l=>by split_ifs <;> first | exact ht | rfl)
    (fun l=>by split_ifs <;> first | exact ht1 | norm_num)
  have he (p : Field n × Field (doubleIndex n)) :
      s*(∑l : Link 4 n,(if l∈S then t else 0)*softGap p.1 p.2 l)=
        t*s*(∑l∈S,softGap p.1 p.2 l) := by
    simp only [ite_mul,zero_mul,Finset.sum_ite_mem_eq]
    rw [←mul_sum]
    ring
  simp_rw [he] at h
  have he0 : (∑l : Link 4 n,if l∈S then t else 0)=t*S.card := by
    simp only [Finset.sum_ite_mem_eq,Finset.sum_const,nsmul_eq_mul]
    ring
  rw [he0] at h
  simpa only [mul_assoc] using h

/-- Selected local mismatch patterns cost an exponential factor per link,
without restrictions on the fine field or its generated interactions. -/
theorem jointLaw_bad_mismatch_pattern_le (n : ℕ) {s : ℝ} (hs : 0≤s)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀U,0<W U)
    (S : Finset (Link 4 n)) (δ : ℝ) :
    (jointLaw n s W).real {p | ∀l∈S,δ≤softGap p.1 p.2 l}≤
      Real.exp ((8-s*δ/2)*S.card) := by
  let μ:=jointLaw n s W
  let : IsProbabilityMeasure μ:=jointLaw_probability n s W hW
  let F : Field n × Field (doubleIndex n)→ℝ:=
    fun p=>Real.exp ((1/2:ℝ)*s*(∑l∈S,softGap p.1 p.2 l))
  have hi : Integrable F μ:=IntegralKernel.integrable_continuous_fun _ (by unfold F softGap;fun_prop)
  have hm:=jointLaw_selected_mismatch_exp_moment_le n hs (t:=(1/2:ℝ))
    (by norm_num) (by norm_num) W hW S
  norm_num only [show (16:ℝ)*(1/2)=8 by norm_num] at hm
  have hb:=mul_meas_ge_le_integral_of_nonneg (μ:=μ) (f:=F)
    (ae_of_all _ (fun _=>(Real.exp_pos _).le)) hi (Real.exp (s*δ*S.card/2))
  have hsub : {p | ∀l∈S,δ≤softGap p.1 p.2 l}⊆{p | Real.exp (s*δ*S.card/2)≤F p} := by
    intro p hp
    apply Real.exp_le_exp.mpr
    have ht:=Finset.sum_le_sum (fun l hl=>hp l hl)
    simp only [Finset.sum_const,nsmul_eq_mul] at ht
    change s*δ*S.card/2≤(1/2:ℝ)*s*(∑l∈S,softGap p.1 p.2 l)
    nlinarith only [mul_le_mul_of_nonneg_left ht hs]
  apply (measureReal_mono (μ:=μ) hsub).trans
  have hh : μ.real {p | Real.exp (s*δ*S.card/2)≤F p}≤
      Real.exp (8*S.card)/Real.exp (s*δ*S.card/2) := by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    have hb' : μ.real {p | Real.exp (s*δ*S.card/2)≤F p}*Real.exp (s*δ*S.card/2)≤∫p,F p ∂μ := by
      simpa only [mul_comm] using hb
    exact hb'.trans hm
  apply hh.trans_eq
  rw [←Real.exp_sub]
  congr 1
  ring

theorem jointLaw_mismatch_moment_le (n : ℕ) {s : ℝ} (hs : 0≤s)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀U,0<W U) (l : Link 4 n) (k : ℕ) :
    (∫p,(s*softGap p.1 p.2 l)^k ∂jointLaw n s W)≤
      (k.factorial:ℝ)*Real.exp 8/(1/2:ℝ)^k := by
  let H : C(Field n × Field (doubleIndex n),ℝ):=
    ⟨fun p=>s*softGap p.1 p.2 l,by unfold softGap;fun_prop⟩
  let J:=WilsonKernelTransport.joint volume (kernel n s) W
  have hJ:=WilsonKernelTransport.joint_pos volume (kernel n s) W hW
  have hm:=jointLaw_selected_mismatch_exp_moment_le n hs (t:=(1/2:ℝ))
    (by norm_num) (by norm_num) W hW {l}
  simp only [Finset.sum_singleton,Finset.card_singleton,Nat.cast_one,mul_one] at hm
  norm_num only [show (16:ℝ)*(1/2)=8 by norm_num] at hm
  have he (F : C(Field n × Field (doubleIndex n),ℝ)) :
      expectation (volume.prod volume) J F=(∫p,F p ∂jointLaw n s W) :=
    (integral_normalizedLaw _ _ hJ F).symm
  have hsour : expectation (volume.prod volume) J
      ⟨fun p=>Real.exp ((1/2:ℝ)*H p),by fun_prop⟩≤Real.exp 8 := by
    rw [he]
    simpa only [H,ContinuousMap.coe_mk,mul_assoc] using hm
  have h:=expectation_pow_le_of_exp (volume.prod volume) J H hJ
    (fun p=>mul_nonneg hs (softGap_nonneg _ _ _)) (by norm_num : (0:ℝ)<1/2) hsour k
  rwa [he] at h

theorem kernel_mismatch_eq_polar_chord (q : ℍ) (v R : SU2)
    (hR : q=‖q‖ • quaternion R) :
    ‖q‖-pairing v q=(‖q‖/2)*‖quaternion v-quaternion R‖^2 := by
  have hp:=congrArg (fun z : ℍ=>⟪quaternion v,z⟫_ℝ) hR
  simp only [inner_smul_right] at hp
  change ‖q‖-⟪quaternion v,q⟫_ℝ=_
  rw [hp,norm_sub_sq_real,norm_quaternion,norm_quaternion]
  norm_num only [one_pow]
  ring

/-- With kernel width `4*beta`, a center of norm at least one half pays
the thermal eighth chord moment about its unit direction. The center
condition is pointwise in this single forward kernel. -/
theorem kernel_thermal_chord_eighth_moment_le {β : ℝ} (hβ : 0≤β)
    (q : ℍ) (hq : (1/2:ℝ)≤‖q‖) (R : SU2) (hR : q=‖q‖ • quaternion R) :
    (∫v : SU2,(β*‖quaternion v-quaternion R‖^2)^4*rho (4*β) q v)≤
      384*Real.exp 8 := by
  have hh : ∀v : SU2,(β*‖quaternion v-quaternion R‖^2)^4≤
      (4*β*(‖q‖-pairing v q))^4 := by
    intro v
    apply pow_le_pow_left₀ (by positivity)
    rw [kernel_mismatch_eq_polar_chord q v R hR]
    nlinarith only [mul_le_mul_of_nonneg_right hq
      (mul_nonneg hβ (sq_nonneg ‖quaternion v-quaternion R‖))]
  have hc : Continuous (fun v : SU2 => rho (4*β) q v) := by
    have hc := continuous_rho.comp (show Continuous (fun v : SU2 => ((4*β, q), v)) from
      (continuous_const.prodMk continuous_const).prodMk continuous_id)
    exact hc
  have hf : Continuous (fun v : SU2 => (β*‖quaternion v-quaternion R‖^2)^4) := by fun_prop
  have hg : Continuous (fun v : SU2 => (4*β*(‖q‖-pairing v q))^4) := by fun_prop
  have h:=integral_mono
    (f:=fun v : SU2=>(β*‖quaternion v-quaternion R‖^2)^4*rho (4*β) q v)
    (g:=fun v : SU2=>(4*β*(‖q‖-pairing v q))^4*rho (4*β) q v)
    (IntegralKernel.integrable_continuous_fun volume (hf.mul hc))
    (IntegralKernel.integrable_continuous_fun volume (hg.mul hc))
    (fun v=>mul_le_mul_of_nonneg_right (hh v) (rho_pos _ _ _).le)
  have hm:=kernel_mismatch_moment_le (s:=4*β) (by positivity) q 4
  have heC : ((4:ℕ).factorial:ℝ)*Real.exp 8/(1/2:ℝ)^4=384*Real.exp 8 := by norm_num;ring
  rw [heC] at hm
  exact h.trans hm

theorem kernel_mean_chord_sq (q : ℍ) (v : SU2) :
    ‖quaternion v-q‖^2=(1-‖q‖)^2+2*(‖q‖-pairing v q) := by
  rw [norm_sub_sq_real,norm_quaternion]
  unfold pairing
  ring

private lemma add_fourth_le_eight (a b : ℝ) : (a+b)^4≤8*(a^4+b^4) := by
  have h2 : (a+b)^2≤2*(a^2+b^2):=by nlinarith only [sq_nonneg (a-b)]
  have h4:=pow_le_pow_left₀ (sq_nonneg (a+b)) h2 2
  nlinarith only [h4,sq_nonneg (a^2-b^2)]

/-- At every actual positive prior, the thermal mean-relative eighth
moment is paid by a universal noise term and the explicit fine-law
center-incoherence moment. No smallness of the latter is assumed. -/
theorem jointLaw_mean_chord_eighth_moment_le (n : ℕ) {β : ℝ} (hβ : 0≤β)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀U,0<W U) (l : Link 4 n) :
    (∫p,(β*‖quaternion (p.1 l)-mean p.2 l‖^2)^4 ∂jointLaw n (4*β) W)≤
      192*Real.exp 8+8*(∫U,(β*(1-‖mean U l‖)^2)^4 ∂fineLaw n W) := by
  let μ:=jointLaw n (4*β) W
  let : IsProbabilityMeasure μ:=jointLaw_probability n (4*β) W hW
  let F : C(Field (doubleIndex n),ℝ):=⟨fun U=>(β*(1-‖mean U l‖)^2)^4,by fun_prop⟩
  have hp (p : Field n × Field (doubleIndex n)) :
      (β*‖quaternion (p.1 l)-mean p.2 l‖^2)^4≤
        8*F p.2+(1/2:ℝ)*(4*β*softGap p.1 p.2 l)^4 := by
    rw [kernel_mean_chord_sq]
    have h:=add_fourth_le_eight (β*(1-‖mean p.2 l‖)^2)
      (2*β*softGap p.1 p.2 l)
    convert h using 1 <;> dsimp only [F,ContinuousMap.coe_mk,softGap] <;> ring
  have hi:=integral_mono
    (f:=fun p : Field n × Field (doubleIndex n)=>
      (β*‖quaternion (p.1 l)-mean p.2 l‖^2)^4)
    (g:=fun p : Field n × Field (doubleIndex n)=>
      8*F p.2+(1/2:ℝ)*(4*β*softGap p.1 p.2 l)^4)
    (μ:=μ)
    (IntegralKernel.integrable_continuous_fun _ (by fun_prop))
    (IntegralKernel.integrable_continuous_fun _ (by unfold softGap;fun_prop)) hp
  rw [integral_add (IntegralKernel.integrable_continuous_fun _ (by fun_prop))
      (IntegralKernel.integrable_continuous_fun _ (by unfold softGap;fun_prop)),
    integral_const_mul,integral_const_mul] at hi
  have he : (∫p,F p.2 ∂μ)=∫U,F U ∂fineLaw n W:=integral_joint_fine n (4*β) W hW F
  rw [he] at hi
  have hm:=jointLaw_mismatch_moment_le n (s:=4*β) (by positivity) W hW l 4
  norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.cast_ofNat,
    Nat.cast_mul,Nat.cast_one,one_mul] at hm
  exact hi.trans (by dsimp only [μ,F,ContinuousMap.coe_mk] at *;nlinarith only [hm])

open WilsonBlockGauge SU2WilsonBlockIntegration MaxwellAveragedBlock

/-- A local physical plaquette set controlling one full-cell path mean.
Repeated plaquettes at short periodic seams are counted only once. -/
def meanCurvatureNeighborhood {n : ℕ} (l : Link 4 n) : Finset (Plaquette 4 (doubleIndex n)) :=
  univ.biUnion (fun b : Cell 4=>linkNeighborhood (cellPoint l.1 b,l.2) ∪
    linkNeighborhood (cellPoint l.1 b+step l.2,l.2))

lemma card_meanCurvatureNeighborhood_le {n : ℕ} (l : Link 4 n) :
    (meanCurvatureNeighborhood l).card≤256 := by
  apply (Finset.card_biUnion_le).trans
  calc
    _ ≤ ∑_b : Cell 4,16 := sum_le_sum (fun b _=>
      (Finset.card_union_le _ _).trans (Nat.add_le_add (card_linkNeighborhood_le _) (card_linkNeighborhood_le _)))
    _ = _ := by norm_num [Cell]

lemma relativeLink_local_curvature_le {n : ℕ} (U : Field (doubleIndex n))
    (e : Link 4 (doubleIndex n)) :
    relativeLink U e≤64*∑p∈linkNeighborhood e,potential (holonomy (fun i=>U (linkAt p i))) := by
  have h:=gaugeFix_relative_local_le length length_conjugate U e
  simp_rw [length_sq_potential] at h
  rw [←mul_sum] at h
  change 4*relativeLink U e≤_ at h
  linarith only [h]

/-- The actual path-mean defect is paid by at most 256 nearby physical
plaquettes, with no small-field premise. -/
theorem meanDefect_local_curvature_le {n : ℕ} (U : Field (doubleIndex n)) (l : Link 4 n) :
    meanDefect U l≤256*∑p∈meanCurvatureNeighborhood l,potential (holonomy (fun i=>U (linkAt p i))) := by
  let A:=∑p∈meanCurvatureNeighborhood l,potential (holonomy (fun i=>U (linkAt p i)))
  have hpath (b : Cell 4) : potential (path U l b*(blockField U l)⁻¹)≤256*A := by
    have hs0 : linkNeighborhood (cellPoint l.1 b,l.2)⊆meanCurvatureNeighborhood l:=by
      intro p hp
      exact Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ b,Finset.mem_union_left _ hp⟩
    have hs1 : linkNeighborhood (cellPoint l.1 b+step l.2,l.2)⊆meanCurvatureNeighborhood l:=by
      intro p hp
      exact Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ b,Finset.mem_union_right _ hp⟩
    have h0:=Finset.sum_le_sum_of_subset_of_nonneg hs0
      (fun p _ _=>(potential_bounds (holonomy (fun i=>U (linkAt p i)))).1)
    have h1:=Finset.sum_le_sum_of_subset_of_nonneg hs1
      (fun p _ _=>(potential_bounds (holonomy (fun i=>U (linkAt p i)))).1)
    have hr0:=relativeLink_local_curvature_le U (cellPoint l.1 b,l.2)
    have hr1:=relativeLink_local_curvature_le U (cellPoint l.1 b+step l.2,l.2)
    have hp:=path_potential_le U l b
    dsimp only [A]
    nlinarith only [h0,h1,hr0,hr1,hp]
  rw [meanDefect_eq]
  calc
    _ ≤ (1/16:ℝ)*∑_b : Cell 4,256*A :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun b _=>hpath b)) (by norm_num)
    _ = _ := by norm_num [Cell];ring

/-- A fixed positive fraction of the original Wilson local source rate. -/
def coherenceSourceScale : ℝ:=SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale/256

lemma coherenceSourceScale_pos : 0<coherenceSourceScale:=
  div_pos SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale_pos (by norm_num)

/-- Explicit order dependence for the original Wilson mean defect.
The constant is independent of coupling and spatial volume. -/
def coherenceMomentBudget (k : ℕ) : ℝ:=
  (k.factorial:ℝ)*Real.exp (256*SU2WilsonAssembly.Periodic.partitionCost)/coherenceSourceScale^k

/-- The original full Wilson measure pays the path-mean defect through
a local physical source. The law is unrestricted; no quiet collar or
reflection positivity of a generated measure is presumed. -/
theorem wilson_meanDefect_exp_moment_le (n : ℕ) {β : ℝ} (hβ : 0<β) (l : Link 4 n) :
    (∫U,Real.exp (coherenceSourceScale*β*meanDefect U l) ∂fineLaw n (wilsonDensity n β))≤
      Real.exp (256*SU2WilsonAssembly.Periodic.partitionCost) := by
  let μ:=fineLaw n (wilsonDensity n β)
  let : IsProbabilityMeasure μ:=isProbabilityMeasure_normalizedLaw volume _ (wilsonDensity_pos n β)
  let T:=meanCurvatureNeighborhood l
  have hp (U : Field (doubleIndex n)) :
      coherenceSourceScale*β*meanDefect U l≤
        SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale*β*
          (∑p∈T,SU2WilsonAssembly.ScaleTwo.plaquetteAction p U) := by
    have h:=meanDefect_local_curvature_le U l
    have hh:=mul_le_mul_of_nonneg_left h (mul_nonneg coherenceSourceScale_pos.le hβ.le)
    simp only [T,SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
    calc
      _ ≤ coherenceSourceScale*β*(256*∑p∈meanCurvatureNeighborhood l,
        potential (holonomy (fun i=>U (linkAt p i)))) := hh
      _ = _ := by unfold coherenceSourceScale;ring
  have hi:=integral_mono
    (f:=fun U : Field (doubleIndex n)=>Real.exp (coherenceSourceScale*β*meanDefect U l))
    (g:=fun U : Field (doubleIndex n)=>Real.exp
      (SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale*β*
        (∑p∈T,SU2WilsonAssembly.ScaleTwo.plaquetteAction p U)))
    (μ:=μ)
    (IntegralKernel.integrable_continuous_fun _ (by unfold meanDefect blockField;fun_prop))
    (IntegralKernel.integrable_continuous_fun _ (by fun_prop))
    (fun U=>Real.exp_le_exp.mpr (hp U))
  have hs:=SU2WilsonAssembly.ScaleTwo.FullSource.plaquette_set_source_le n hβ T
  have he : (∫U,Real.exp
      (SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale*β*
        (∑p∈T,SU2WilsonAssembly.ScaleTwo.plaquetteAction p U)) ∂μ)≤
        Real.exp ((T.card:ℝ)*SU2WilsonAssembly.Periodic.partitionCost) := hs
  apply hi.trans (he.trans ?_)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_meanCurvatureNeighborhood_le l)
    SU2WilsonAssembly.Periodic.partitionCost_pos.le

theorem wilson_meanDefect_moment_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (l : Link 4 n) (k : ℕ) :
    (∫U,(β*meanDefect U l)^k ∂fineLaw n (wilsonDensity n β))≤coherenceMomentBudget k := by
  let H : C(Field (doubleIndex n),ℝ):=⟨fun U=>β*meanDefect U l,by unfold meanDefect blockField;fun_prop⟩
  have he (F : C(Field (doubleIndex n),ℝ)) :
      expectation volume (wilsonDensity n β) F=(∫U,F U ∂fineLaw n (wilsonDensity n β)) :=
    (integral_normalizedLaw _ _ (wilsonDensity_pos n β) F).symm
  have hsource : expectation volume (wilsonDensity n β)
      ⟨fun U=>Real.exp (coherenceSourceScale*H U),by fun_prop⟩≤
        Real.exp (256*SU2WilsonAssembly.Periodic.partitionCost) := by
    rw [he]
    simpa only [H,ContinuousMap.coe_mk,mul_assoc] using wilson_meanDefect_exp_moment_le n hβ l
  have h:=expectation_pow_le_of_exp volume (wilsonDensity n β) H (wilsonDensity_pos n β)
    (fun U=>mul_nonneg hβ.le (meanDefect_nonneg U l)) coherenceSourceScale_pos hsource k
  rwa [he] at h

theorem wilson_mean_coherence_moment_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (l : Link 4 n) (k : ℕ) :
    (∫U,(β*(1-‖mean U l‖))^k ∂fineLaw n (wilsonDensity n β))≤coherenceMomentBudget k := by
  let μ:=fineLaw n (wilsonDensity n β)
  let : IsProbabilityMeasure μ:=isProbabilityMeasure_normalizedLaw volume _ (wilsonDensity_pos n β)
  apply (integral_mono
    (f:=fun U : Field (doubleIndex n)=>(β*(1-‖mean U l‖))^k)
    (g:=fun U : Field (doubleIndex n)=>(β*meanDefect U l)^k)
    (μ:=μ)
    (IntegralKernel.integrable_continuous_fun _ (by fun_prop))
    (IntegralKernel.integrable_continuous_fun _ (by unfold meanDefect blockField;fun_prop))
    (fun U=>pow_le_pow_left₀ (mul_nonneg hβ.le (sub_nonneg.mpr (norm_mean_le U l)))
      (mul_le_mul_of_nonneg_left (norm_defect_le_meanDefect U l) hβ.le) k)).trans
    (wilson_meanDefect_moment_le n hβ l k)

theorem wilson_joint_mean_chord_eighth_moment_le (n : ℕ) {β : ℝ} (hβ : 0<β) (l : Link 4 n) :
    (∫p,(β*‖quaternion (p.1 l)-mean p.2 l‖^2)^4
      ∂jointLaw n (4*β) (wilsonDensity n β))≤
        192*Real.exp 8+8*coherenceMomentBudget 8/β^4 := by
  have h:=jointLaw_mean_chord_eighth_moment_le n hβ.le (wilsonDensity n β) (wilsonDensity_pos n β) l
  have he (U : Field (doubleIndex n)) :
      (β*(1-‖mean U l‖)^2)^4=(β*(1-‖mean U l‖))^8/β^4 := by
    field_simp [hβ.ne']
  simp_rw [he] at h
  rw [integral_div] at h
  have hm:=wilson_mean_coherence_moment_le n hβ l 8
  have hh:=div_le_div_of_nonneg_right hm (pow_nonneg hβ.le 4)
  calc
    _ ≤ 192*Real.exp 8+8*((∫U,(β*(1-‖mean U l‖))^8 ∂fineLaw n (wilsonDensity n β))/β^4) := h
    _ ≤ 192*Real.exp 8+8*(coherenceMomentBudget 8/β^4) := by gcongr
    _ = _ := by ring

/-- A concrete volume-uniform thermal eighth moment for the original
Wilson starting family, under the actual stochastic joint law. -/
theorem wilson_joint_mean_chord_eighth_uniform (n : ℕ) {β : ℝ} (hβ : 1≤β) (l : Link 4 n) :
    (∫p,(β*‖quaternion (p.1 l)-mean p.2 l‖^2)^4
      ∂jointLaw n (4*β) (wilsonDensity n β))≤
        192*Real.exp 8+8*coherenceMomentBudget 8 := by
  apply (wilson_joint_mean_chord_eighth_moment_le n (lt_of_lt_of_le (by norm_num) hβ) l).trans
  have hpos : 0≤coherenceMomentBudget 8:=by unfold coherenceMomentBudget;positivity
  have hb : 1≤β^4:=one_le_pow₀ hβ
  have hd : coherenceMomentBudget 8/β^4≤coherenceMomentBudget 8 :=
    (div_le_self hpos hb)
  calc
    _ = 192*Real.exp 8+8*(coherenceMomentBudget 8/β^4) := by ring
    _ ≤ _ := by gcongr

theorem path_chord_sq_le_mismatch_defect {n : ℕ} (V : Field n) (U : Field (doubleIndex n))
    (l : Link 4 n) :
    ‖quaternion (V l)-quaternion (blockField U l)‖^2≤4*(softGap V U l+meanDefect U l) := by
  let q:=mean U l
  let v:=quaternion (V l)
  let r:=quaternion (blockField U l)
  have ht : ‖v-r‖≤‖v-q‖+‖q-r‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (v-q) (q-r)
  have hs:=(sq_le_sq₀ (norm_nonneg (v-r)) (add_nonneg (norm_nonneg (v-q)) (norm_nonneg (q-r)))).mpr ht
  have he : (‖v-q‖+‖q-r‖)^2≤2*(‖v-q‖^2+‖q-r‖^2) := by
    nlinarith only [sq_nonneg (‖v-q‖-‖q-r‖)]
  have hh:=hs.trans he
  dsimp only [v,r,q] at hh
  simp only [norm_sub_sq_real,norm_quaternion,one_pow] at hh
  rw [real_inner_comm (mean U l)] at hh
  have hn:=mul_nonneg (norm_nonneg (mean U l)) (sub_nonneg.mpr (norm_mean_le U l))
  simp only [norm_sub_sq_real,norm_quaternion,one_pow]
  unfold softGap meanDefect pairing
  rw [show ⟪quaternion (V l),mean U l⟫_ℝ=⟪mean U l,quaternion (V l)⟫_ℝ from real_inner_comm _ _,
    show ⟪quaternion (blockField U l),mean U l⟫_ℝ=⟪mean U l,quaternion (blockField U l)⟫_ℝ from real_inner_comm _ _]
  nlinarith only [hh,hn]

/-- A genuine group-valued fluctuation about the actual fine two-link
reference path has a thermal eighth moment at every positive coupling.
The implementing block remains the full-cell normalized stochastic kernel;
the reference path is not substituted for that block. This does not
propagate the source estimate to generated priors. -/
theorem wilson_joint_path_chord_eighth_moment_le (n : ℕ) {β : ℝ} (hβ : 0<β) (l : Link 4 n) :
    (∫p,(β*‖quaternion (p.1 l)-quaternion (blockField p.2 l)‖^2)^4
      ∂jointLaw n (4*β) (wilsonDensity n β))≤
        3072*Real.exp 8+2048*coherenceMomentBudget 4 := by
  let μ:=jointLaw n (4*β) (wilsonDensity n β)
  let : IsProbabilityMeasure μ:=jointLaw_probability n (4*β) _ (wilsonDensity_pos n β)
  let F : C(Field (doubleIndex n),ℝ):=
    ⟨fun U=>(β*meanDefect U l)^4,by unfold meanDefect blockField;fun_prop⟩
  have hp (p : Field n × Field (doubleIndex n)) :
      (β*‖quaternion (p.1 l)-quaternion (blockField p.2 l)‖^2)^4≤
        8*(4*β*softGap p.1 p.2 l)^4+2048*F p.2 := by
    have h:=pow_le_pow_left₀
      (mul_nonneg hβ.le (sq_nonneg ‖quaternion (p.1 l)-quaternion (blockField p.2 l)‖))
      (mul_le_mul_of_nonneg_left (path_chord_sq_le_mismatch_defect p.1 p.2 l) hβ.le) 4
    have hh:=add_fourth_le_eight (4*β*softGap p.1 p.2 l) (4*β*meanDefect p.2 l)
    have he : (β*(4*(softGap p.1 p.2 l+meanDefect p.2 l)))^4=
        (4*β*softGap p.1 p.2 l+4*β*meanDefect p.2 l)^4 := by ring
    rw [he] at h
    have hs : 8*((4*β*softGap p.1 p.2 l)^4+(4*β*meanDefect p.2 l)^4)=
        8*(4*β*softGap p.1 p.2 l)^4+2048*F p.2 := by dsimp only [F,ContinuousMap.coe_mk];ring
    exact h.trans (hh.trans_eq hs)
  have hi:=integral_mono
    (f:=fun p : Field n × Field (doubleIndex n)=>
      (β*‖quaternion (p.1 l)-quaternion (blockField p.2 l)‖^2)^4)
    (g:=fun p : Field n × Field (doubleIndex n)=>8*(4*β*softGap p.1 p.2 l)^4+2048*F p.2)
    (μ:=μ)
    (IntegralKernel.integrable_continuous_fun _ (by unfold blockField;fun_prop))
    (IntegralKernel.integrable_continuous_fun _ (by unfold softGap;fun_prop)) hp
  rw [integral_add (IntegralKernel.integrable_continuous_fun _ (by unfold softGap;fun_prop))
      (IntegralKernel.integrable_continuous_fun _ (by fun_prop)),integral_const_mul,integral_const_mul] at hi
  have he : (∫p,F p.2 ∂μ)=∫U,F U ∂fineLaw n (wilsonDensity n β):=
    integral_joint_fine n (4*β) _ (wilsonDensity_pos n β) F
  rw [he] at hi
  have hm:=jointLaw_mismatch_moment_le n (s:=4*β) (by positivity) _ (wilsonDensity_pos n β) l 4
  have hC : ((4:ℕ).factorial:ℝ)*Real.exp 8/(1/2:ℝ)^4=384*Real.exp 8:=by norm_num;ring
  rw [hC] at hm
  have hF:=wilson_meanDefect_moment_le n hβ l 4
  dsimp only [μ,F,ContinuousMap.coe_mk] at hi
  nlinarith only [hi,hm,hF]

theorem softGap_gauge {n : ℕ} (g : Site 4 (doubleIndex n) → SU2)
    (V : Field n) (U : Field (doubleIndex n)) (l : Link 4 n) :
    softGap (gaugeAct (fun x=>g (doubleSite x)) V) (gaugeAct g U) l=softGap V U l := by
  let a:=g (doubleSite l.1)
  let b:=g (doubleSite (l.1+step l.2))
  have hq : mean (gaugeAct g U) l=frame a b (mean U l) := by
    simpa only [a,b,frame_apply,quaternion_inv] using mean_gauge g U l
  unfold softGap
  rw [hq]
  change ‖frame a b (mean U l)‖-pairing (a*V l*b⁻¹) (frame a b (mean U l))=_
  rw [(frame a b).norm_map,pairing_frame]

theorem path_chord_gauge {n : ℕ} (g : Site 4 (doubleIndex n) → SU2)
    (V : Field n) (U : Field (doubleIndex n)) (l : Link 4 n) :
    ‖quaternion (gaugeAct (fun x=>g (doubleSite x)) V l)-
      quaternion (blockField (gaugeAct g U) l)‖=
        ‖quaternion (V l)-quaternion (blockField U l)‖ := by
  rw [blockField_gaugeAct]
  exact (by
    simpa only [map_sub,frame_quaternion,WilsonDyadicGeometry.gaugeAct] using
      (frame (g (doubleSite l.1)) (g (doubleSite (l.1+step l.2)))).norm_map
        (quaternion (V l)-quaternion (blockField U l)))

/-- A single incoherent-center region has an exponentially small actual
starting-law probability. This does not control arbitrary nonquiet
interfaces or the reverse fixed-retained conditional law. -/
theorem wilson_joint_bad_center_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (l : Link 4 n) (δ : ℝ) :
    (jointLaw n (4*β) (wilsonDensity n β)).real {p | ‖mean p.2 l‖≤1-δ}≤
      Real.exp (256*SU2WilsonAssembly.Periodic.partitionCost-coherenceSourceScale*β*δ) := by
  let μ:=jointLaw n (4*β) (wilsonDensity n β)
  let : IsProbabilityMeasure μ:=jointLaw_probability n (4*β) _ (wilsonDensity_pos n β)
  let F : C(Field (doubleIndex n),ℝ):=
    ⟨fun U=>Real.exp (coherenceSourceScale*β*meanDefect U l),by unfold meanDefect blockField;fun_prop⟩
  let H : Field n × Field (doubleIndex n)→ℝ:=fun p=>F p.2
  have he : (∫p,H p ∂μ)=∫U,F U ∂fineLaw n (wilsonDensity n β):=
    integral_joint_fine n (4*β) _ (wilsonDensity_pos n β) F
  have hm : (∫p,H p ∂μ)≤Real.exp (256*SU2WilsonAssembly.Periodic.partitionCost) := by
    rw [he]
    exact wilson_meanDefect_exp_moment_le n hβ l
  have hMarkov:=mul_meas_ge_le_integral_of_nonneg (μ:=μ) (f:=H)
    (ae_of_all _ (fun _=>(Real.exp_pos _).le))
    (IntegralKernel.integrable_continuous_fun _ (F.continuous.comp continuous_snd))
    (Real.exp (coherenceSourceScale*β*δ))
  have hs : {p | ‖mean p.2 l‖≤1-δ}⊆{p | Real.exp (coherenceSourceScale*β*δ)≤H p} := by
    intro p hp
    change ‖mean p.2 l‖≤1-δ at hp
    apply Real.exp_le_exp.mpr
    have h:=norm_defect_le_meanDefect p.2 l
    exact mul_le_mul_of_nonneg_left (by linarith only [hp,h]) (mul_nonneg coherenceSourceScale_pos.le hβ.le)
  apply (measureReal_mono (μ:=μ) hs).trans
  have hh : μ.real {p | Real.exp (coherenceSourceScale*β*δ)≤H p}≤
      Real.exp (256*SU2WilsonAssembly.Periodic.partitionCost)/Real.exp (coherenceSourceScale*β*δ) := by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    have hb : μ.real {p | Real.exp (coherenceSourceScale*β*δ)≤H p}*Real.exp (coherenceSourceScale*β*δ)≤∫p,H p ∂μ := by
      simpa only [mul_comm] using hMarkov
    exact hb.trans hm
  exact hh.trans_eq (Real.exp_sub _ _).symm

end ForwardKernelNoise

/-! ## Simultaneous coherence and relative-fluctuation sources -/

section SimultaneousSources

open SU2WilsonAveragedDissipation Mettapedia.ProbabilityTheory.FiniteWitnesses
open SU2WilsonAveragedClassical SU2WilsonAveragedCurvature SU2WilsonAveragedNormalizer
open WilsonBlockElimination SU2WilsonBlockIntegration

/-- The actual path neighborhoods have volume-independent total overlap. -/
lemma sum_meanCurvatureNeighborhood_le {n : ℕ} (f : Plaquette 4 (doubleIndex n)→ℝ)
    (hf : ∀p,0≤f p) :
    (∑l : Link 4 n,∑p∈meanCurvatureNeighborhood l,f p)≤1024*∑p,f p := by
  have hlocal (l : Link 4 n) :
      (∑p∈meanCurvatureNeighborhood l,f p)≤
        ∑b : Cell 4,((∑p∈linkNeighborhood (cellPoint l.1 b,l.2),f p)+
          ∑p∈linkNeighborhood (cellPoint l.1 b+step l.2,l.2),f p) := by
    apply (sum_biUnion_le_of_nonneg univ _ f hf).trans
    apply sum_le_sum
    intro b _
    have h:=Finset.sum_union_inter (s₁:=linkNeighborhood (cellPoint l.1 b,l.2))
      (s₂:=linkNeighborhood (cellPoint l.1 b+step l.2,l.2)) (f:=f)
    have hp : 0≤∑p∈linkNeighborhood (cellPoint l.1 b,l.2) ∩
        linkNeighborhood (cellPoint l.1 b+step l.2,l.2),f p:=sum_nonneg (fun p _=>hf p)
    linarith only [h,hp]
  have h:=sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n)))=>hlocal l)
  have he:=SU2WilsonAveragedStability.sum_pathStraight_links
    (fun e : Link 4 (doubleIndex n)=>∑p∈linkNeighborhood e,f p)
  rw [he] at h
  have hm:=sum_linkNeighborhood_le f hf
  exact h.trans (by nlinarith only [hm])

/-- One physical plaquette witnesses at most 1024 coarse-link mean defects. -/
lemma meanCurvatureNeighborhood_incidence_le {n : ℕ} (p : Plaquette 4 (doubleIndex n)) :
    Fintype.card {l : Link 4 n // p∈meanCurvatureNeighborhood l}≤1024 := by
  have h:=sum_meanCurvatureNeighborhood_le (fun q : Plaquette 4 (doubleIndex n)=>
    if q=p then (1:ℝ) else 0) (fun _=>by split_ifs <;> norm_num)
  simp only [sum_ite_eq'] at h
  have he : (∑l : Link 4 n,if p∈meanCurvatureNeighborhood l then (1:ℝ) else 0)=
      ((univ.filter (fun l : Link 4 n=>p∈meanCurvatureNeighborhood l)).card:ℝ) := by
    rw [←sum_filter]
    simp
  rw [he] at h
  rw [Fintype.card_subtype]
  have h' : ((univ.filter (fun l : Link 4 n=>p∈meanCurvatureNeighborhood l)).card:ℝ)≤1024 := by
    simpa using h
  exact_mod_cast h'

/-- A selected family has at most 256 physical witnesses per coarse link. -/
lemma card_meanCurvatureUnion_le {n : ℕ} (S : Finset (Link 4 n)) :
    (S.biUnion meanCurvatureNeighborhood).card≤256*S.card := by
  apply (card_biUnion_le).trans
  apply (sum_le_sum (fun l _=>card_meanCurvatureNeighborhood_le l)).trans_eq
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id]
  omega

/-- Both witness amplitude and overlap are paid before taking expectations. -/
theorem meanDefect_set_curvature_le {n : ℕ} (U : Field (doubleIndex n)) (S : Finset (Link 4 n)) :
    (∑l∈S,meanDefect U l)≤262144*∑p∈S.biUnion meanCurvatureNeighborhood,
      potential (holonomy (fun i=>U (linkAt p i))) := by
  have h:=sum_le_sum (fun l (_ : l∈S)=>meanDefect_local_curvature_le U l)
  rw [←mul_sum] at h
  have hi:=sum_neighborhoods_le_incidence meanCurvatureNeighborhood
    (fun p : Plaquette 4 (doubleIndex n)=>potential (holonomy (fun i=>U (linkAt p i))))
    (fun p=>(potential_bounds _).1) meanCurvatureNeighborhood_incidence_le S
  norm_num only [Nat.cast_ofNat] at hi
  exact h.trans (by nlinarith only [hi])

/-- The simultaneous original-Wilson coherence source rate, equal to `2^(-31)`. -/
def patternCoherenceScale : ℝ:=coherenceSourceScale/1024
lemma patternCoherenceScale_pos : 0<patternCoherenceScale:=div_pos coherenceSourceScale_pos (by norm_num)

/-- Arbitrary selected mean defects have an exponential source under the
    original full Wilson law. No independence or quiet exterior is assumed. -/
theorem wilson_meanDefect_set_source_le (n : ℕ) {β : ℝ} (hβ : 0<β) (S : Finset (Link 4 n)) :
    (∫U,Real.exp (patternCoherenceScale*β*(∑l∈S,meanDefect U l))
      ∂fineLaw n (wilsonDensity n β))≤
      Real.exp (256*SU2WilsonAssembly.Periodic.partitionCost*S.card) := by
  let μ:=fineLaw n (wilsonDensity n β)
  let : IsProbabilityMeasure μ:=isProbabilityMeasure_normalizedLaw volume _ (wilsonDensity_pos n β)
  let T:=S.biUnion meanCurvatureNeighborhood
  have hp (U : Field (doubleIndex n)) :
      patternCoherenceScale*β*(∑l∈S,meanDefect U l)≤
        SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale*β*
          (∑p∈T,SU2WilsonAssembly.ScaleTwo.plaquetteAction p U) := by
    have h:=mul_le_mul_of_nonneg_left (meanDefect_set_curvature_le U S)
      (mul_nonneg patternCoherenceScale_pos.le hβ.le)
    simp only [T,SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
    apply h.trans_eq
    unfold patternCoherenceScale coherenceSourceScale
    ring
  have hi:=integral_mono
    (f:=fun U : Field (doubleIndex n)=>Real.exp (patternCoherenceScale*β*(∑l∈S,meanDefect U l)))
    (g:=fun U : Field (doubleIndex n)=>Real.exp
      (SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale*β*
        (∑p∈T,SU2WilsonAssembly.ScaleTwo.plaquetteAction p U))) (μ:=μ)
    (IntegralKernel.integrable_continuous_fun _ (by unfold meanDefect blockField;fun_prop))
    (IntegralKernel.integrable_continuous_fun _ (by fun_prop)) (fun U=>Real.exp_le_exp.mpr (hp U))
  have hs:=SU2WilsonAssembly.ScaleTwo.FullSource.plaquette_set_source_le n hβ T
  have he : (∫U,Real.exp
      (SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale*β*
        (∑p∈T,SU2WilsonAssembly.ScaleTwo.plaquetteAction p U)) ∂μ)≤
        Real.exp ((T.card:ℝ)*SU2WilsonAssembly.Periodic.partitionCost) := hs
  apply hi.trans (he.trans ?_)
  apply Real.exp_le_exp.mpr
  have hc : (T.card:ℝ)≤256*S.card:=by exact_mod_cast card_meanCurvatureUnion_le S
  nlinarith only [mul_le_mul_of_nonneg_right hc SU2WilsonAssembly.Periodic.partitionCost_pos.le]

/-- The actual joint law pays simultaneous noise and fine-coherence sources.
    The fine coherence estimate is used only for the original Wilson prior. -/
theorem wilson_joint_mismatch_coherence_source_le (n : ℕ) {β t : ℝ} (hβ : 0<β)
    (ht : 0≤t) (ht1 : t≤1/2) (S T : Finset (Link 4 n)) :
    (∫p,Real.exp (t*(4*β)*(∑l∈S,softGap p.1 p.2 l)+
      patternCoherenceScale*β*(∑l∈T,meanDefect p.2 l))
      ∂jointLaw n (4*β) (wilsonDensity n β))≤
      Real.exp (16*t*S.card+256*SU2WilsonAssembly.Periodic.partitionCost*T.card) := by
  let G : C(Field (doubleIndex n),ℝ):=
    ⟨fun U=>Real.exp (patternCoherenceScale*β*(∑l∈T,meanDefect U l)),by unfold meanDefect blockField;fun_prop⟩
  have h:=jointLaw_weighted_mismatch_source_le n (s:=4*β) (by positivity)
    (wilsonDensity n β) (wilsonDensity_pos n β) G (fun U=>(Real.exp_pos _).le)
    (fun l=>if l∈S then t else 0)
    (fun l=>by split_ifs <;> first | exact ht | rfl)
    (fun l=>by split_ifs <;> first | exact ht1 | norm_num)
  have he (p : Field n × Field (doubleIndex n)) :
      (4*β)*(∑l : Link 4 n,(if l∈S then t else 0)*softGap p.1 p.2 l)=
        t*(4*β)*(∑l∈S,softGap p.1 p.2 l) := by
    simp only [ite_mul,zero_mul,Finset.sum_ite_mem_eq]
    rw [←mul_sum]
    ring
  have he0 : (∑l : Link 4 n,if l∈S then t else 0)=t*S.card := by
    simp only [sum_ite_mem_eq,sum_const,nsmul_eq_mul]
    ring
  simp_rw [he] at h
  rw [he0] at h
  simp only [G,ContinuousMap.coe_mk,←Real.exp_add] at h
  apply h.trans
  rw [Real.exp_add]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    (wilson_meanDefect_set_source_le n hβ T) (Real.exp_pos (16*t*S.card)).le

/-- Simultaneous incoherent path centers have a cost per selected link under
    the original Wilson law. This is an unrestricted probability estimate. -/
theorem wilson_bad_center_pattern_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (S : Finset (Link 4 n)) (δ : ℝ) :
    (fineLaw n (wilsonDensity n β)).real {U | ∀l∈S,‖mean U l‖≤1-δ}≤
      Real.exp ((256*SU2WilsonAssembly.Periodic.partitionCost-patternCoherenceScale*β*δ)*S.card) := by
  let μ:=fineLaw n (wilsonDensity n β)
  let : IsProbabilityMeasure μ:=isProbabilityMeasure_normalizedLaw volume _ (wilsonDensity_pos n β)
  let X : Field (doubleIndex n)→ℝ:=fun U=>∑l∈S,meanDefect U l
  have hi : Integrable (fun U=>Real.exp ((patternCoherenceScale*β)*X U)) μ:=
    IntegralKernel.integrable_continuous_fun _ (by unfold X meanDefect blockField;fun_prop)
  have hc:=_root_.ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ:=μ) (X:=X)
    (t:=patternCoherenceScale*β) (δ*S.card) (by positivity [patternCoherenceScale_pos]) hi
  have hs:=wilson_meanDefect_set_source_le n hβ S
  have hm : _root_.ProbabilityTheory.mgf X μ (patternCoherenceScale*β)≤
      Real.exp (256*SU2WilsonAssembly.Periodic.partitionCost*S.card) := hs
  have hsub : {U : Field (doubleIndex n) | ∀l∈S,‖mean U l‖≤1-δ}⊆{U | δ*S.card≤X U} := by
    intro U hU
    change δ*S.card≤∑l∈S,meanDefect U l
    have h:=sum_le_sum (fun l hl=>
      (show δ≤1-‖mean U l‖ by linarith only [hU l hl]).trans (norm_defect_le_meanDefect U l))
    simpa only [sum_const,nsmul_eq_mul,mul_comm] using h
  apply (measureReal_mono (μ:=μ) hsub).trans
  apply (hc.trans (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)).trans_eq
  rw [←Real.exp_add]
  congr 1
  ring

lemma patternCoherenceScale_eq : patternCoherenceScale=(1/2147483648:ℝ) := by
  norm_num [patternCoherenceScale,coherenceSourceScale,
    SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale,
    SU2WilsonAssembly.ScaleTwo.TreeGauge.thermalSourceScale]

private lemma patternCoherenceScale_le_two : patternCoherenceScale≤2 := by
  norm_num [patternCoherenceScale_eq]

/-- The actual group-relative source rate, equal to `2^(-33)`. -/
def relativeChordSourceScale : ℝ:=patternCoherenceScale/4
lemma relativeChordSourceScale_pos : 0<relativeChordSourceScale:=div_pos patternCoherenceScale_pos (by norm_num)

/-- A simultaneous thermal source for actual gauge-relative group chords.
    The unit two-link paths are observable references only; the implementing
    kernel still uses all sixteen common-endpoint paths. -/
theorem wilson_joint_relative_chord_set_source_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (S : Finset (Link 4 n)) :
    (∫p,Real.exp (relativeChordSourceScale*β*(∑l∈S,
      ‖quaternion (p.1 l)-quaternion (blockField p.2 l)‖^2))
      ∂jointLaw n (4*β) (wilsonDensity n β))≤
      Real.exp ((4*patternCoherenceScale+256*SU2WilsonAssembly.Periodic.partitionCost)*S.card) := by
  let μ:=jointLaw n (4*β) (wilsonDensity n β)
  let : IsProbabilityMeasure μ:=jointLaw_probability n (4*β) _ (wilsonDensity_pos n β)
  have hp (p : Field n × Field (doubleIndex n)) :
      relativeChordSourceScale*β*(∑l∈S,‖quaternion (p.1 l)-quaternion (blockField p.2 l)‖^2)≤
        (patternCoherenceScale/4)*(4*β)*(∑l∈S,softGap p.1 p.2 l)+
          patternCoherenceScale*β*(∑l∈S,meanDefect p.2 l) := by
    have h:=sum_le_sum (fun l (_ : l∈S)=>path_chord_sq_le_mismatch_defect p.1 p.2 l)
    simp only [mul_add,←mul_sum,sum_add_distrib] at h
    have hh:=mul_le_mul_of_nonneg_left h
      (mul_nonneg relativeChordSourceScale_pos.le hβ.le)
    apply hh.trans_eq
    unfold relativeChordSourceScale
    ring
  have hi:=integral_mono
    (f:=fun p : Field n × Field (doubleIndex n)=>Real.exp
      (relativeChordSourceScale*β*(∑l∈S,‖quaternion (p.1 l)-quaternion (blockField p.2 l)‖^2)))
    (g:=fun p : Field n × Field (doubleIndex n)=>Real.exp
      ((patternCoherenceScale/4)*(4*β)*(∑l∈S,softGap p.1 p.2 l)+
        patternCoherenceScale*β*(∑l∈S,meanDefect p.2 l))) (μ:=μ)
    (IntegralKernel.integrable_continuous_fun _ (by unfold blockField;fun_prop))
    (IntegralKernel.integrable_continuous_fun _ (by unfold softGap meanDefect blockField;fun_prop))
    (fun p=>Real.exp_le_exp.mpr (hp p))
  have hs:=wilson_joint_mismatch_coherence_source_le n hβ
    (t:=patternCoherenceScale/4) (by positivity [patternCoherenceScale_pos])
    (by linarith only [patternCoherenceScale_le_two]) S S
  apply hi.trans (hs.trans_eq ?_)
  congr 1
  ring

lemma relativeChordSourceScale_eq : relativeChordSourceScale=(1/8589934592:ℝ) := by
  norm_num [relativeChordSourceScale,patternCoherenceScale_eq]

/-- Every selected relative-noise pattern costs an exponential factor per
    link under the actual original-Wilson joint law. This neither conditions
    on an exterior field nor propagates coherence to a generated prior. -/
theorem wilson_joint_bad_relative_pattern_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (S : Finset (Link 4 n)) (δ : ℝ) :
    (jointLaw n (4*β) (wilsonDensity n β)).real
      {p | ∀l∈S,δ≤‖quaternion (p.1 l)-quaternion (blockField p.2 l)‖^2}≤
      Real.exp ((4*patternCoherenceScale+256*SU2WilsonAssembly.Periodic.partitionCost-
        relativeChordSourceScale*β*δ)*S.card) := by
  let μ:=jointLaw n (4*β) (wilsonDensity n β)
  let : IsProbabilityMeasure μ:=jointLaw_probability n (4*β) _ (wilsonDensity_pos n β)
  let X : Field n × Field (doubleIndex n)→ℝ:=
    fun p=>∑l∈S,‖quaternion (p.1 l)-quaternion (blockField p.2 l)‖^2
  have hi : Integrable (fun p=>Real.exp ((relativeChordSourceScale*β)*X p)) μ:=
    IntegralKernel.integrable_continuous_fun _ (by unfold X blockField;fun_prop)
  have hc:=_root_.ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ:=μ) (X:=X)
    (t:=relativeChordSourceScale*β) (δ*S.card) (by positivity [relativeChordSourceScale_pos]) hi
  have hs:=wilson_joint_relative_chord_set_source_le n hβ S
  have hm : _root_.ProbabilityTheory.mgf X μ (relativeChordSourceScale*β)≤
      Real.exp ((4*patternCoherenceScale+256*SU2WilsonAssembly.Periodic.partitionCost)*S.card) := hs
  have hsub : {p : Field n × Field (doubleIndex n) |
      ∀l∈S,δ≤‖quaternion (p.1 l)-quaternion (blockField p.2 l)‖^2}⊆{p | δ*S.card≤X p} := by
    intro p hp
    change δ*S.card≤∑l∈S,‖quaternion (p.1 l)-quaternion (blockField p.2 l)‖^2
    have h:=sum_le_sum hp
    simpa only [sum_const,nsmul_eq_mul,mul_comm] using h
  apply (measureReal_mono (μ:=μ) hsub).trans
  apply (hc.trans (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)).trans_eq
  rw [←Real.exp_add]
  congr 1
  ring

end SimultaneousSources

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedFiniteEnergy
