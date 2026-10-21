import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSmallFieldHessian

/-!
# Finite energy and global chart mass for the actual averaged Wilson history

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
  exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

lemma smallFieldCutoff_eq_one (u : SU2) (hu : (1:ℝ)/2≤scalar u) : smallFieldCutoff u=1:=by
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

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedFiniteEnergy
