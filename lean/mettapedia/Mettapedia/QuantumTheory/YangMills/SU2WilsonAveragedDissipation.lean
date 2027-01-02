import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCurvature
/-!
# Nonlinear dissipation of the actual averaged Wilson block

An exact two-factor quaternion identity retains the negative quadratic
Wilson-potential correction. Its four-face consequence pays quartic fine
curvature and transported tangent differences by the loss from fine action
to the mean action of complete translated rectangle holonomies. Jensen
then compares this action with the chord energy of their quaternion mean.
All constants precede volume and field, including vanishing path means.

The full squared polar-rounding error is paid by the same coherent loss,
with explicit constant 2^26. The same loss also controls squared covariant
curvature differences in both directions of every plaquette plane, with
coefficient 1/16 and no small-field assumption. A mean norm at most one half forces at least
2^(-26) of that loss. These are one-step dissipation statements, not a
positive lower bound on full history cost independent of depth.

The final identity separates the actual polar block's energy correction
into a real product-of-means covariance, a favorable radial discount and
coherent-loop variance. The discount is nonnegative when coarse plaquette
potentials are at most one. Its exact cancellation with the remaining
covariance has not been estimated with a contracting coefficient. The
quaternion coherent energy is a proxy, not a coarse connection or a new
probability law; every existing stochastic kernel remains unchanged.

The covariant curvature divergence is identified with the actual Wilson
first derivative under arbitrary left Lie rotations, including all four
plaquette contacts. Its squared norm plus twelve times the quartic fine
curvature is at most forty-eight times the rectangle loss. This is a
fine-field score bound; the corresponding actual coarse-force descent
inequality is not proved. Covariant translations preserve action exactly,
before averaging. Their identity does not imply polar-block monotonicity.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Quaternion Classical
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedDissipation
open SU2WilsonAveragedCurvature
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonAveragedPaths

lemma norm_im_sub_sq (q r : ℍ) :
    ‖q.im-r.im‖^2=(q.imI-r.imI)^2+(q.imJ-r.imJ)^2+(q.imK-r.imK)^2 := by
  rw [pow_two,←Quaternion.normSq_eq_norm_mul_self]
  simp only [Quaternion.normSq_def',Quaternion.re_sub,Quaternion.imI_sub,Quaternion.imJ_sub,
    Quaternion.imK_sub,Quaternion.re_im,Quaternion.imI_im,Quaternion.imJ_im,Quaternion.imK_im]
  ring

/-- Exact two-factor dissipation, including the covariant tangent difference. -/
lemma potential_mul_gap (U V : SU2) :
    2*(potential U+potential V)-potential (U*V)=
      (1/2:ℝ)*(potential U+potential V)^2+
        (1/2:ℝ)*‖(quaternion U).im-(quaternion V).im‖^2 := by
  have hu := normSq_quaternion U
  have hv := normSq_quaternion V
  simp only [Quaternion.normSq_def'] at hu hv
  rw [norm_im_sub_sq]
  simp only [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,
    quaternion_mul,Quaternion.re_mul]
  nlinarith only [hu,hv]

lemma potential_mul_refined (U V : SU2) :
    potential (U*V)≤2*(potential U+potential V)-(1/2:ℝ)*(potential U+potential V)^2 := by
  have h := potential_mul_gap U V
  nlinarith only [h,sq_nonneg ‖(quaternion U).im-(quaternion V).im‖]

lemma potential_mul_triangle (U V : SU2) : potential (U*V)≤2*(potential U+potential V) := by
  have h := potential_mul_refined U V
  nlinarith only [h,sq_nonneg (potential U+potential V)]

/-- Two actual transported tangent differences and the quartic curvature
share one four-face dissipation budget. -/
lemma potential_product_four_tangent_refined (F : Fin 4 → SU2) :
    potential ((List.ofFn F).prod)+(∑i : Fin 4,potential (F i)^2)+
      ‖(quaternion (F 0)).im-(quaternion (F 1)).im‖^2+
      ‖(quaternion (F 2)).im-(quaternion (F 3)).im‖^2≤4*∑i : Fin 4,potential (F i) := by
  have h01 := potential_mul_gap (F 0) (F 1)
  have h23 := potential_mul_gap (F 2) (F 3)
  have ho := potential_mul_triangle (F 0*F 1) (F 2*F 3)
  have hn01 := mul_nonneg (potential_bounds (F 0)).1 (potential_bounds (F 1)).1
  have hn23 := mul_nonneg (potential_bounds (F 2)).1 (potential_bounds (F 3)).1
  simp only [List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one,
    Fin.sum_univ_four] at ⊢
  change potential (F 0*(F 1*(F 2*F 3)))+
    (potential (F 0)^2+potential (F 1)^2+potential (F 2)^2+potential (F 3)^2)+
      ‖(quaternion (F 0)).im-(quaternion (F 1)).im‖^2+
      ‖(quaternion (F 2)).im-(quaternion (F 3)).im‖^2≤
      4*(potential (F 0)+potential (F 1)+potential (F 2)+potential (F 3))
  simp only [mul_assoc] at ho
  nlinarith only [h01,h23,ho,hn01,hn23]

/-- The mean action of the actual complete translated rectangle holonomies. -/
def coherentLoopAction {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) : ℝ :=
  (1/16:ℝ)*∑p : Plaquette 4 n,∑b : PathIndex,potential (coherentLoop U p b)

/-- The chord energy of their quaternion mean, rather than a polar connection. -/
def coherentAction {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) : ℝ :=
  (1/2:ℝ)*∑p : Plaquette 4 n,‖coherentChord U p‖^2

def tangentDissipation {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) : ℝ :=
  (1/16:ℝ)*∑p : Plaquette 4 n,∑b : PathIndex,
    (‖(quaternion (transportedFace U p b 0)).im-(quaternion (transportedFace U p b 1)).im‖^2+
      ‖(quaternion (transportedFace U p b 2)).im-(quaternion (transportedFace U p b 3)).im‖^2)

lemma tangentDissipation_nonneg {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    0≤tangentDissipation U := by
  unfold tangentDissipation
  positivity

lemma coherentAction_le_loopAction {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    coherentAction U≤coherentLoopAction U := by
  have hp (p : Plaquette 4 n) :
      (1/2:ℝ)*‖coherentChord U p‖^2≤(1/16:ℝ)*∑b : PathIndex,potential (coherentLoop U p b) := by
    have hv := SU2WilsonAveragedHessian.variance_nonneg (fun b => quaternion (coherentLoop U p b)-1)
    have he : average (fun b => quaternion (coherentLoop U p b)-1)=coherentChord U p := by
      rw [average_sub,average_const]
      rfl
    change 0≤(1/16:ℝ)*∑b,‖quaternion (coherentLoop U p b)-1‖^2-
      ‖average (fun b => quaternion (coherentLoop U p b)-1)‖^2 at hv
    rw [he] at hv
    simp_rw [norm_quaternion_sub_one_sq] at hv
    rw [←mul_sum] at hv
    linarith
  have h := sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 n))) => hp p)
  simpa only [coherentAction,coherentLoopAction,←mul_sum] using h

lemma rectangle_tangent_quartic_slack {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (p : Plaquette 4 n) (b : PathIndex) :
    potential (coherentLoop U p b)+
      (∑i : Fin 4,potential (holonomy (fun j=>U (linkAt (rectangleSource (MaxwellAveragedBlock.cellPoint p.1 b) p.2 i) j)))^2)+
      ‖(quaternion (transportedFace U p b 0)).im-(quaternion (transportedFace U p b 1)).im‖^2+
      ‖(quaternion (transportedFace U p b 2)).im-(quaternion (transportedFace U p b 3)).im‖^2≤
      4*∑i : Fin 4,potential (holonomy (fun j=>U (linkAt (rectangleSource (MaxwellAveragedBlock.cellPoint p.1 b) p.2 i) j))) := by
  have h := potential_product_four_tangent_refined (transportedFace U p b)
  rw [←coherentLoop_eq_product] at h
  simpa only [potential_transportedFace] using h

/-- An exact volume-independent joint budget for quartic curvature and its
actual ordered, parallel-transported variation. -/
theorem tangent_quartic_energy_le_rectangle_loss {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    (1/4:ℝ)*(∑p : Plaquette 4 (doubleIndex n),potential (holonomy (fun j=>U (linkAt p j)))^2)+
      tangentDissipation U≤SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U-coherentLoopAction U := by
  have h := sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 n))) =>
    sum_le_sum (fun b (_ : b∈(univ : Finset PathIndex)) => rectangle_tangent_quartic_slack U p b))
  simp only [sum_add_distrib,←mul_sum] at h
  rw [sum_rectangleSources (fun p => potential (holonomy (fun j=>U (linkAt p j)))^2),
    sum_rectangleSources (fun p => potential (holonomy (fun j=>U (linkAt p j)))),
    ←SU2WilsonAssembly.ScaleTwo.totalAction_apply] at h
  unfold coherentLoopAction tangentDissipation
  simp only [sum_add_distrib]
  nlinarith only [h]

/-- Quartic fine curvature is paid by the exact four-face tiling loss. -/
theorem quartic_energy_le_rectangle_loss {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    (∑p : Plaquette 4 (doubleIndex n),potential (holonomy (fun j=>U (linkAt p j)))^2)≤
      4*(SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U-coherentLoopAction U) := by
  have h := tangent_quartic_energy_le_rectangle_loss U
  have ht := tangentDissipation_nonneg U
  linarith only [h,ht]

/-- All fields and volumes, with no small-field or nonzero-center premise. -/
theorem quartic_energy_le_coherent_loss {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    (∑p : Plaquette 4 (doubleIndex n),potential (holonomy (fun j=>U (linkAt p j)))^2)≤
      4*(SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U-coherentAction U) := by
  have h := quartic_energy_le_rectangle_loss U
  have hc := coherentAction_le_loopAction U
  linarith

lemma center_defect_sq_le_coherent_loss {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (l : Link 4 n) :
    (1-‖mean U l‖)^2≤16777216*(SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U-coherentAction U) := by
  let Q : ℝ := ∑p : Plaquette 4 (doubleIndex n),potential (holonomy (fun j=>U (linkAt p j)))^2
  have hQ : 0≤Q := sum_nonneg (fun _ _ => sq_nonneg _)
  have hUp (p : Plaquette 4 (doubleIndex n)) :
      potential (holonomy (fun j=>U (linkAt p j)))≤Real.sqrt Q := by
    have hs : potential (holonomy (fun j=>U (linkAt p j)))^2≤Q :=
      single_le_sum (f:=fun q : Plaquette 4 (doubleIndex n) => potential (holonomy (fun j=>U (linkAt q j)))^2)
        (fun _ _ => sq_nonneg _) (mem_univ p)
    exact (sq_le_sq₀ (potential_bounds _).1 (Real.sqrt_nonneg Q)).mp (by rwa [Real.sq_sqrt hQ])
  have hm := meanDefect_le U (Real.sqrt_nonneg Q) hUp l
  have hd := SU2WilsonAveragedNormalizer.norm_defect_le_meanDefect U l
  have hn : 0≤1-‖mean U l‖ := sub_nonneg.mpr (norm_mean_le U l)
  have hb : 1-‖mean U l‖≤2048*Real.sqrt Q := hd.trans hm
  have hs := (sq_le_sq₀ hn (by positivity : 0≤2048*Real.sqrt Q)).mpr hb
  rw [mul_pow,Real.sq_sqrt hQ] at hs
  have hD := quartic_energy_le_coherent_loss U
  change Q≤4*(SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U-coherentAction U) at hD
  nlinarith only [hs,hD]

/-- A single weak center forces a positive coherent-energy loss, before
volume and field. This is not a lower bound on full history cost. -/
theorem coherent_loss_ge_of_weak_center {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (l : Link 4 n) (hM : ‖mean U l‖≤(1/2:ℝ)) :
    (1/67108864:ℝ)≤SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U-coherentAction U := by
  have h := center_defect_sq_le_coherent_loss U l
  have hs : (1/2:ℝ)≤1-‖mean U l‖ := by linarith
  have hp := mul_nonneg (sub_nonneg.mpr hs) (by positivity : 0≤(1-‖mean U l‖)+(1/2:ℝ))
  nlinarith only [h,hp]

open WilsonBlockGauge SU2WilsonAveragedClassical

lemma sum_linkNeighborhood_le {n : ℕ} (f : Plaquette 4 (doubleIndex n) → ℝ)
    (hf : ∀p,0≤f p) :
    (∑l : Link 4 (doubleIndex n),∑p∈linkNeighborhood l,f p)≤512*∑p,f p := by
  have he (l : Link 4 (doubleIndex n)) :
      (∑p∈linkNeighborhood l,f p)=∑p,if p∈linkNeighborhood l then f p else 0 := by
    rw [←sum_filter]
    congr 1
    ext p
    simp
  simp_rw [he]
  rw [sum_comm,Finset.mul_sum]
  apply sum_le_sum
  intro p _
  rw [←sum_filter]
  simp only [sum_const,nsmul_eq_mul]
  have hc : ((univ.filter (fun l : Link 4 (doubleIndex n) => p∈linkNeighborhood l)).card:ℝ)≤512 := by
    exact_mod_cast (by simpa only [Fintype.card_subtype] using neighborhood_incidence_le p)
  exact mul_le_mul_of_nonneg_right hc (hf p)

lemma relativeLink_sq_local {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (l : Link 4 (doubleIndex n)) :
    relativeLink U l^2≤32768*∑p∈linkNeighborhood l,
      potential (holonomy (fun i=>U (linkAt p i)))^2 := by
  have hr := gaugeFix_relative_local_le length length_conjugate U l
  simp_rw [length_sq_potential] at hr
  rw [←mul_sum] at hr
  have hb : relativeLink U l≤64*∑p∈linkNeighborhood l,potential (holonomy (fun i=>U (linkAt p i))) := by
    change 4*relativeLink U l≤_ at hr
    linarith only [hr]
  have hs := sq_sum_le_card_mul_sum_sq (s:=linkNeighborhood l)
    (f:=fun p => potential (holonomy (fun i=>U (linkAt p i))))
  have hc : ((linkNeighborhood l).card:ℝ)≤8 := by exact_mod_cast card_linkNeighborhood_le l
  have hp : 0≤∑p∈linkNeighborhood l,potential (holonomy (fun i=>U (linkAt p i)))^2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  have hs' := hs.trans (mul_le_mul_of_nonneg_right hc hp)
  have hn : 0≤64*∑p∈linkNeighborhood l,potential (holonomy (fun i=>U (linkAt p i))) :=
    mul_nonneg (by norm_num) (sum_nonneg (fun p _ => (potential_bounds _).1))
  have hsq := (sq_le_sq₀ (relativeLink_nonneg U l) hn).mpr hb
  rw [mul_pow] at hsq
  nlinarith only [hsq,hs']

lemma sum_relativeLink_sq_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    (∑l,relativeLink U l^2)≤16777216*∑p : Plaquette 4 (doubleIndex n),
      potential (holonomy (fun i=>U (linkAt p i)))^2 := by
  have h := sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 (doubleIndex n)))) => relativeLink_sq_local U l)
  rw [←mul_sum] at h
  have hc := sum_linkNeighborhood_le
    (fun p : Plaquette 4 (doubleIndex n) => potential (holonomy (fun i=>U (linkAt p i)))^2)
    (fun _ => sq_nonneg _)
  nlinarith only [h,hc]

lemma sum_paths_potential_sq_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    (∑l : Link 4 n,∑b : PathIndex,potential (path U l b*(blockField U l)⁻¹)^2)≤16*∑e,relativeLink U e^2 := by
  have hp (l : Link 4 n) (b : PathIndex) :
      potential (path U l b*(blockField U l)⁻¹)^2≤
      8*(relativeLink U (MaxwellAveragedBlock.cellPoint l.1 b,l.2)^2+
        relativeLink U (MaxwellAveragedBlock.cellPoint l.1 b+step l.2,l.2)^2) := by
    have h := path_potential_le U l b
    have hn := add_nonneg
      (relativeLink_nonneg U (MaxwellAveragedBlock.cellPoint l.1 b,l.2))
      (relativeLink_nonneg U (MaxwellAveragedBlock.cellPoint l.1 b+step l.2,l.2))
    have hs := (sq_le_sq₀ (potential_bounds _).1 (mul_nonneg (by norm_num) hn)).mpr h
    nlinarith only [hs,sq_nonneg (relativeLink U (MaxwellAveragedBlock.cellPoint l.1 b,l.2)-
      relativeLink U (MaxwellAveragedBlock.cellPoint l.1 b+step l.2,l.2))]
  have hfirst : (∑l : Link 4 n,∑b : PathIndex,
      relativeLink U (MaxwellAveragedBlock.cellPoint l.1 b,l.2)^2)=∑e,relativeLink U e^2 := by
    simp only [Fintype.sum_prod_type]
    rw [sum_comm,sum_comm (s:=univ) (t:=(univ : Finset (Fin 4)))]
    apply sum_congr rfl
    intro μ _
    exact MaxwellAveragedBlock.sum_cells (fun z => relativeLink U (z,μ)^2)
  have hsecond : (∑l : Link 4 n,∑b : PathIndex,
      relativeLink U (MaxwellAveragedBlock.cellPoint l.1 b+step l.2,l.2)^2)=∑e,relativeLink U e^2 := by
    simp only [Fintype.sum_prod_type]
    rw [sum_comm,sum_comm (s:=univ) (t:=(univ : Finset (Fin 4)))]
    apply sum_congr rfl
    intro μ _
    exact MaxwellAveragedBlock.sum_cells_shift (fun z => relativeLink U (z,μ)^2) (step μ)
  have h := sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n))) =>
    sum_le_sum (fun b (_ : b∈(univ : Finset PathIndex)) => hp l b))
  simp only [←mul_sum,sum_add_distrib] at h
  rw [hfirst,hsecond] at h
  linarith

lemma meanDefect_sq_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (l : Link 4 n) :
    meanDefect U l^2≤(1/16:ℝ)*∑b : PathIndex,potential (path U l b*(blockField U l)⁻¹)^2 := by
  have h := sq_sum_le_card_mul_sum_sq (s:=univ)
    (f:=fun b : PathIndex => potential (path U l b*(blockField U l)⁻¹))
  norm_num only [card_univ,PathIndex,MaxwellAveragedBlock.Cell,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_ofNat,Nat.cast_pow] at h
  rw [meanDefect_eq]
  nlinarith only [h]

theorem sum_meanDefect_sq_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    (∑l,meanDefect U l^2)≤16777216*∑p : Plaquette 4 (doubleIndex n),
      potential (holonomy (fun i=>U (linkAt p i)))^2 := by
  have h := sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n))) => meanDefect_sq_le U l)
  rw [←mul_sum] at h
  have hp := sum_paths_potential_sq_le U
  have hr := sum_relativeLink_sq_le U
  nlinarith only [h,hp,hr]

lemma norm_polar_rounding {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (l : Link 4 n) :
    ‖quaternion (SU2WilsonAveragedJets.block U l)-mean U l‖=1-‖mean U l‖ := by
  have he : quaternion (SU2WilsonAveragedJets.block U l)-mean U l=
      (1-‖mean U l‖) • quaternion (SU2WilsonAveragedJets.block U l) := by
    nth_rw 1 [SU2WilsonAveragedJets.mean_eq_norm_smul_block U l]
    module
  rw [he,norm_smul,norm_quaternion,Real.norm_eq_abs,mul_one,abs_of_nonneg
    (sub_nonneg.mpr (norm_mean_le U l))]

/-- The full L2 polar-rounding error is paid by coherent curvature loss.
No volume factor, small-field hypothesis or nonzero-center restriction. -/
theorem polar_rounding_sq_le_coherent_loss {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    (∑l : Link 4 n,‖quaternion (SU2WilsonAveragedJets.block U l)-mean U l‖^2)≤
      67108864*(SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U-coherentAction U) := by
  have h0 : (∑l : Link 4 n,‖quaternion (SU2WilsonAveragedJets.block U l)-mean U l‖^2)≤∑l,meanDefect U l^2 := by
    apply sum_le_sum
    intro l _
    rw [norm_polar_rounding]
    exact (sq_le_sq₀ (sub_nonneg.mpr (norm_mean_le U l)) (meanDefect_nonneg U l)).mpr
      (SU2WilsonAveragedNormalizer.norm_defect_le_meanDefect U l)
  have h1 := sum_meanDefect_sq_le U
  have h2 := quartic_energy_le_coherent_loss U
  nlinarith only [h0,h1,h2]

lemma product4_oriented_radial (r : Fin 4 → ℝ) (v : Fin 4 → SU2) :
    product4 (oriented (fun i => r i • quaternion (v i)))=
      (∏i : Fin 4,r i) • quaternion (holonomy v) := by
  rw [←product4_oriented v]
  simp only [product4,oriented,Fin.prod_univ_four,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Matrix.cons_val_succ,
    Quaternion.star_smul,smul_mul_assoc,mul_smul_comm,smul_smul]
  congr 1
  ring

def radialFactor {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (p : Plaquette 4 n) : ℝ :=
  ∏i : Fin 4,‖mean U (linkAt p i)‖

lemma radialFactor_bounds {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (p : Plaquette 4 n) :
    0≤radialFactor U p ∧ radialFactor U p≤1 :=
  ⟨prod_nonneg (fun _ _ => norm_nonneg _),prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun _ _ => norm_mean_le U _)⟩

lemma meanLoop_eq_radial_block {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (p : Plaquette 4 n) :
    meanLoop U p=radialFactor U p •
      quaternion (holonomy (fun i=>SU2WilsonAveragedJets.block U (linkAt p i))) := by
  have he : (fun i => mean U (linkAt p i))=(fun i => ‖mean U (linkAt p i)‖ •
      quaternion (SU2WilsonAveragedJets.block U (linkAt p i))) := by
    funext i
    exact SU2WilsonAveragedJets.mean_eq_norm_smul_block U _
  rw [meanLoop,he,product4_oriented_radial]
  rfl

/-- Polar normalization is favorable in the positive-real-part sector.
The exact identity remains valid when some center vanishes. -/
lemma polar_potential_identity {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (p : Plaquette 4 n) :
    potential (holonomy (fun i=>SU2WilsonAveragedJets.block U (linkAt p i)))=
      1-(meanLoop U p).re-(1-radialFactor U p)*
        (quaternion (holonomy (fun i=>SU2WilsonAveragedJets.block U (linkAt p i)))).re := by
  rw [meanLoop_eq_radial_block,Quaternion.re_smul]
  simp only [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,smul_eq_mul]
  ring

lemma polar_potential_le_meanLoop {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (p : Plaquette 4 n)
    (hB : potential (holonomy (fun i=>SU2WilsonAveragedJets.block U (linkAt p i)))≤1) :
    potential (holonomy (fun i=>SU2WilsonAveragedJets.block U (linkAt p i)))≤1-(meanLoop U p).re := by
  have hr : 0≤(quaternion (holonomy (fun i=>SU2WilsonAveragedJets.block U (linkAt p i)))).re := by
    simp only [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re] at hB
    linarith only [hB]
  rw [polar_potential_identity]
  exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr (radialFactor_bounds U p).2) hr)

lemma average_potential_eq {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (p : Plaquette 4 n) :
    (1/16:ℝ)*∑b : PathIndex,potential (coherentLoop U p b)=
      1-(average (fun b => quaternion (coherentLoop U p b))).re := by
  have he : (∑b : PathIndex,quaternion (coherentLoop U p b)).re=
      ∑b : PathIndex,(quaternion (coherentLoop U p b)).re :=
    map_sum (QuaternionAlgebra.reₗ _ _ _ : ℍ →ₗ[ℝ] ℝ)
      (fun b : PathIndex => quaternion (coherentLoop U p b)) univ
  simp only [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,
    average,Quaternion.re_smul,he,smul_eq_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  norm_num only [PathIndex,MaxwellAveragedBlock.Cell,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  ring

/-- The real product-of-means covariance keeps the actual trace order. -/
def covarianceAction {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) : ℝ :=
  ∑p : Plaquette 4 n,((average (fun b => quaternion (coherentLoop U p b)))-meanLoop U p).re

/-- The favorable radial term is not replaced by an absolute-value envelope. -/
def radialDiscount {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) : ℝ :=
  ∑p : Plaquette 4 n,(1-radialFactor U p)*
    (quaternion (holonomy (fun i=>SU2WilsonAveragedJets.block U (linkAt p i)))).re

def coherentVariance {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) : ℝ :=
  coherentLoopAction U-coherentAction U

lemma coherentVariance_nonneg {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    0≤coherentVariance U := sub_nonneg.mpr (coherentAction_le_loopAction U)

lemma radialDiscount_nonneg {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (hB : ∀p : Plaquette 4 n,potential (holonomy (fun i=>SU2WilsonAveragedJets.block U (linkAt p i)))≤1) :
    0≤radialDiscount U := by
  apply sum_nonneg
  intro p _
  have hb := hB p
  have hr : 0≤(quaternion (holonomy (fun i=>SU2WilsonAveragedJets.block U (linkAt p i)))).re := by
    simp only [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re] at hb
    linarith only [hb]
  exact mul_nonneg (sub_nonneg.mpr (radialFactor_bounds U p).2) hr

/-- The exact signed energy correction. A small covariance-discount bound
is still needed; no contracting coefficient is asserted by this identity. -/
theorem signed_loss_identity {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (SU2WilsonAveragedJets.block U)-coherentAction U=
      covarianceAction U-radialDiscount U+coherentVariance U := by
  have hp (p : Plaquette 4 n) :
      potential (holonomy (fun i=>SU2WilsonAveragedJets.block U (linkAt p i)))-
        (1/16:ℝ)*∑b : PathIndex,potential (coherentLoop U p b)=
      ((average (fun b=>quaternion (coherentLoop U p b)))-meanLoop U p).re-
        (1-radialFactor U p)*(quaternion (holonomy (fun i=>SU2WilsonAveragedJets.block U (linkAt p i)))).re := by
    rw [average_potential_eq,polar_potential_identity,Quaternion.re_sub]
    ring
  have h := sum_congr rfl (fun p (_ : p∈(univ : Finset (Plaquette 4 n))) => hp p)
  simp only [sum_sub_distrib,←mul_sum] at h
  rw [←SU2WilsonAssembly.ScaleTwo.totalAction_apply] at h
  change SU2WilsonAssembly.ScaleTwo.totalAction n (SU2WilsonAveragedJets.block U)-coherentLoopAction U=
    covarianceAction U-radialDiscount U at h
  unfold coherentVariance
  linarith only [h]

lemma im_difference_sq_conjugate (g U V : SU2) :
    ‖(quaternion (g*U*g⁻¹)).im-(quaternion (g*V*g⁻¹)).im‖^2=
      ‖(quaternion U).im-(quaternion V).im‖^2 := by
  have h := potential_mul_gap (g*U*g⁻¹) (g*V*g⁻¹)
  have h0 := potential_mul_gap U V
  have he : (g*U*g⁻¹)*(g*V*g⁻¹)=g*(U*V)*g⁻¹ := by group
  rw [he] at h
  simp only [WilsonBianchi.potential_conjugate] at h
  linarith only [h,h0]

lemma im_difference_sq_inverse (U V : SU2) :
    ‖(quaternion U⁻¹).im-(quaternion V⁻¹).im‖^2=
      ‖(quaternion U).im-(quaternion V).im‖^2 := by
  rw [SU2WilsonAveragedLinearization.quaternion_inv_star,
    SU2WilsonAveragedLinearization.quaternion_inv_star,Quaternion.im_star,Quaternion.im_star,
    neg_sub_neg,norm_sub_rev]

section Group
variable {E : Type*} [Group E]

def faceAlong {n : ℕ} (U : Link 4 n → E) (x : Site 4 n) (μ ν : Fin 4) : E :=
  U (x,μ)*U (x+step μ,ν)*(U (x+step ν,μ))⁻¹*(U (x,ν))⁻¹

def rectangleAlong {n : ℕ} (U : Link 4 n → E) (x : Site 4 n) (μ ν : Fin 4) : E :=
  segment U x μ*segment U (x+step μ+step μ) ν*
    (segment U (x+step ν+step ν) μ)⁻¹*(segment U x ν)⁻¹

def faceSitesAlong {n : ℕ} (x : Site 4 n) (μ ν : Fin 4) : Fin 4 → Site 4 n :=
  ![x+step μ,x,x+step μ+step ν,x+step ν]

def faceFramesAlong {n : ℕ} (U : Link 4 n → E) (x : Site 4 n) (μ ν : Fin 4) : Fin 4 → E :=
  ![U (x,μ),1,U (x,ν)*U (x+step ν,μ),U (x,ν)]

def facesAlong {n : ℕ} (U : Link 4 n → E) (x : Site 4 n) (μ ν : Fin 4) (i : Fin 4) : E :=
  faceFramesAlong U x μ ν i*faceAlong U (faceSitesAlong x μ ν i) μ ν*(faceFramesAlong U x μ ν i)⁻¹

lemma faceAlong_swap {n : ℕ} (U : Link 4 n → E) (x : Site 4 n) (μ ν : Fin 4) :
    faceAlong U x ν μ=(faceAlong U x μ ν)⁻¹ := by unfold faceAlong;group

lemma rectangleAlong_swap {n : ℕ} (U : Link 4 n → E) (x : Site 4 n) (μ ν : Fin 4) :
    rectangleAlong U x ν μ=(rectangleAlong U x μ ν)⁻¹ := by unfold rectangleAlong;group

lemma rectangleAlong_eq_product {n : ℕ} (U : Link 4 n → E) (x : Site 4 n) (μ ν : Fin 4) :
    rectangleAlong U x μ ν=(List.ofFn (facesAlong U x μ ν)).prod := by
  simp only [rectangleAlong,SU2WilsonAveragedCurvature.segment,facesAlong,faceFramesAlong,faceSitesAlong,
    List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.vecHead,Matrix.vecTail,Function.comp_apply,faceAlong,mul_one,one_mul,inv_one]
  simp only [add_comm,add_left_comm]
  group

lemma faceAlong_eq_holonomy {n : ℕ} (U : Link 4 n → E) (p : Plaquette 4 n) :
    faceAlong U p.1 p.2.1.1 p.2.1.2=holonomy (fun i=>U (linkAt p i)) := by
  simp only [faceAlong,holonomy,linkAt,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.vecHead,Matrix.vecTail,Function.comp_apply]

lemma rectangleAlong_eq_rectangle {n : ℕ} (U : Link 4 n → E) (x : Site 4 n) (p : Plane 4) :
    rectangleAlong U x p.1.1 p.1.2=rectangle U x p := rfl
end Group

/-- Forward covariant difference of the actual imaginary plaquette curvature. -/
def covariantCurvatureDifference {n : ℕ} (U : Link 4 n → SU2) (x : Site 4 n) (μ ν δ : Fin 4) : ℍ :=
  (quaternion (U (x,δ)*faceAlong U (x+step δ) μ ν*(U (x,δ))⁻¹)).im-
    (quaternion (faceAlong U x μ ν)).im

lemma covariantCurvatureDifference_swap_norm {n : ℕ} (U : Link 4 n → SU2) (x : Site 4 n) (μ ν δ : Fin 4) :
    ‖covariantCurvatureDifference U x ν μ δ‖^2=‖covariantCurvatureDifference U x μ ν δ‖^2 := by
  have he : U (x,δ)*(faceAlong U (x+step δ) μ ν)⁻¹*(U (x,δ))⁻¹=
      (U (x,δ)*faceAlong U (x+step δ) μ ν*(U (x,δ))⁻¹)⁻¹ := by group
  dsimp only [covariantCurvatureDifference]
  rw [faceAlong_swap U (x+step δ) μ ν,faceAlong_swap U x μ ν,he,im_difference_sq_inverse]

lemma facesAlong_tangent_first {n : ℕ} (U : Link 4 n → SU2) (x : Site 4 n) (μ ν : Fin 4) :
    ‖(quaternion (facesAlong U x μ ν 0)).im-(quaternion (facesAlong U x μ ν 1)).im‖^2=
      ‖covariantCurvatureDifference U x μ ν μ‖^2 := by
  simp only [facesAlong,faceSitesAlong,faceFramesAlong,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,one_mul,inv_one,mul_one,covariantCurvatureDifference]

lemma facesAlong_tangent_second {n : ℕ} (U : Link 4 n → SU2) (x : Site 4 n) (μ ν : Fin 4) :
    ‖(quaternion (facesAlong U x μ ν 2)).im-(quaternion (facesAlong U x μ ν 3)).im‖^2=
      ‖covariantCurvatureDifference U (x+step ν) μ ν μ‖^2 := by
  have hx : x+step μ+step ν=x+step ν+step μ := by abel
  have he2 : facesAlong U x μ ν 2=U (x,ν)*
      (U (x+step ν,μ)*faceAlong U (x+step ν+step μ) μ ν*(U (x+step ν,μ))⁻¹)*(U (x,ν))⁻¹ := by
    simp only [facesAlong,faceSitesAlong,faceFramesAlong,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,hx]
    group
  have he3 : facesAlong U x μ ν 3=U (x,ν)*faceAlong U (x+step ν) μ ν*(U (x,ν))⁻¹ := by
    simp only [facesAlong,faceSitesAlong,faceFramesAlong,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_three,
      Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail,Function.comp_apply]
  rw [he2,he3,im_difference_sq_conjugate]
  rfl

lemma potential_facesAlong {n : ℕ} (U : Link 4 n → SU2) (x : Site 4 n) (μ ν : Fin 4) (i : Fin 4) :
    potential (facesAlong U x μ ν i)=potential (faceAlong U (faceSitesAlong x μ ν i) μ ν) := by
  simp only [facesAlong,WilsonBianchi.potential_conjugate]

lemma rectangle_tangent_along {n : ℕ} (U : Link 4 n → SU2) (x : Site 4 n) (μ ν : Fin 4) :
    potential (rectangleAlong U x μ ν)+
      (∑i : Fin 4,potential (faceAlong U (faceSitesAlong x μ ν i) μ ν)^2)+
      ‖covariantCurvatureDifference U x μ ν μ‖^2+‖covariantCurvatureDifference U (x+step ν) μ ν μ‖^2≤
      4*∑i : Fin 4,potential (faceAlong U (faceSitesAlong x μ ν i) μ ν) := by
  have h := potential_product_four_tangent_refined (facesAlong U x μ ν)
  rw [←rectangleAlong_eq_product,facesAlong_tangent_first,facesAlong_tangent_second] at h
  simpa only [potential_facesAlong] using h


lemma sum_faceSitesAlong {n : ℕ} (f : Site 4 n → ℝ) (μ ν : Fin 4) :
    (∑x : Site 4 n,∑i : Fin 4,f (faceSitesAlong x μ ν i))=4*∑x,f x := by
  have ht (t : Site 4 n) : (∑x : Site 4 n,f (x+t))=∑x,f x :=
    Equiv.sum_comp (Equiv.addRight t) f
  simp only [Fin.sum_univ_four]
  change (∑x : Site 4 n,(f (x+step μ)+f x+f (x+step μ+step ν)+f (x+step ν)))=_
  simp only [sum_add_distrib,add_assoc,ht]
  ring

lemma covariantCurvatureDifference_plane_budget_one {n : ℕ} (U : Link 4 n → SU2) (μ ν : Fin 4) :
    (∑x : Site 4 n,potential (rectangleAlong U x μ ν))+
      4*(∑x : Site 4 n,potential (faceAlong U x μ ν)^2)+
      2*(∑x : Site 4 n,‖covariantCurvatureDifference U x μ ν μ‖^2)≤
      16*∑x : Site 4 n,potential (faceAlong U x μ ν) := by
  have h := sum_le_sum (fun x (_ : x∈(univ : Finset (Site 4 n))) => rectangle_tangent_along U x μ ν)
  simp only [sum_add_distrib,←mul_sum] at h
  rw [sum_faceSitesAlong (fun x : Site 4 n => potential (faceAlong U x μ ν)^2) μ ν,
    sum_faceSitesAlong (fun x : Site 4 n => potential (faceAlong U x μ ν)) μ ν] at h
  have ht : (∑x : Site 4 n,‖covariantCurvatureDifference U (x+step ν) μ ν μ‖^2)=
      ∑x : Site 4 n,‖covariantCurvatureDifference U x μ ν μ‖^2 :=
    Equiv.sum_comp (Equiv.addRight (step ν)) (fun x => ‖covariantCurvatureDifference U x μ ν μ‖^2)
  rw [ht] at h
  linarith only [h]

/-- Both directions of each plane, without changing the noncommutative trace order. -/
lemma covariantCurvatureDifference_plane_budget {n : ℕ} (U : Link 4 n → SU2) (μ ν : Fin 4) :
    (∑x : Site 4 n,potential (rectangleAlong U x μ ν))+
      4*(∑x : Site 4 n,potential (faceAlong U x μ ν)^2)+
      (∑x : Site 4 n,(‖covariantCurvatureDifference U x μ ν μ‖^2+
        ‖covariantCurvatureDifference U x μ ν ν‖^2))≤
      16*∑x : Site 4 n,potential (faceAlong U x μ ν) := by
  have hμ := covariantCurvatureDifference_plane_budget_one U μ ν
  have hν := covariantCurvatureDifference_plane_budget_one U ν μ
  have hf (x : Site 4 n) : potential (faceAlong U x ν μ)=potential (faceAlong U x μ ν) := by
    rw [faceAlong_swap U x μ ν,WilsonBianchi.potential_inverse]
  have hr (x : Site 4 n) : potential (rectangleAlong U x ν μ)=potential (rectangleAlong U x μ ν) := by
    rw [rectangleAlong_swap U x μ ν,WilsonBianchi.potential_inverse]
  simp_rw [hf,hr,covariantCurvatureDifference_swap_norm U _ μ ν ν] at hν
  rw [sum_add_distrib]
  linarith only [hμ,hν]


/-- Squared covariant differences of imaginary plaquette curvature, along
both directions of each plaquette plane. Counting measure is explicit. -/
def covariantCurvatureEnergy {n : ℕ} (U : Link 4 n → SU2) : ℝ :=
  ∑p : Plaquette 4 n,(‖covariantCurvatureDifference U p.1 p.2.1.1 p.2.1.2 p.2.1.1‖^2+
    ‖covariantCurvatureDifference U p.1 p.2.1.1 p.2.1.2 p.2.1.2‖^2)

lemma covariantCurvatureEnergy_nonneg {n : ℕ} (U : Link 4 n → SU2) :
    0≤covariantCurvatureEnergy U := sum_nonneg (fun _ _ => by positivity)

lemma sum_plane_sites {n : ℕ} (f : Plaquette 4 n → ℝ) :
    (∑a : Plane 4,∑x : Site 4 n,f (x,a))=∑p,f p := by
  rw [Fintype.sum_prod_type,sum_comm]

lemma covariant_curvature_budget {n : ℕ} (U : Link 4 n → SU2) :
    4*(∑p : Plaquette 4 n,potential (holonomy (fun i=>U (linkAt p i)))^2)+
      covariantCurvatureEnergy U≤16*SU2WilsonAssembly.ScaleTwo.totalAction n U-
        ∑p : Plaquette 4 n,potential (rectangleAlong U p.1 p.2.1.1 p.2.1.2) := by
  have h := sum_le_sum (fun a (_ : a∈(univ : Finset (Plane 4))) =>
    covariantCurvatureDifference_plane_budget U a.1.1 a.1.2)
  have hf (x : Site 4 n) (a : Plane 4) :
      potential (faceAlong U x a.1.1 a.1.2)=potential (holonomy (fun i=>U (linkAt (x,a) i))) :=
    congrArg SU2WilsonBlockIntegration.potential (faceAlong_eq_holonomy U (x,a))
  simp_rw [hf] at h
  simp only [sum_add_distrib,←mul_sum] at h
  rw [sum_plane_sites (fun p : Plaquette 4 n => potential (rectangleAlong U p.1 p.2.1.1 p.2.1.2)),
    sum_plane_sites (fun p : Plaquette 4 n => potential (holonomy (fun i=>U (linkAt p i)))^2),
    sum_plane_sites (fun p : Plaquette 4 n => ‖covariantCurvatureDifference U p.1 p.2.1.1 p.2.1.2 p.2.1.1‖^2),
    sum_plane_sites (fun p : Plaquette 4 n => ‖covariantCurvatureDifference U p.1 p.2.1.1 p.2.1.2 p.2.1.2‖^2),
    sum_plane_sites (fun p : Plaquette 4 n => potential (holonomy (fun i=>U (linkAt p i)))),
    ←SU2WilsonAssembly.ScaleTwo.totalAction_apply] at h
  unfold covariantCurvatureEnergy
  rw [sum_add_distrib]
  linarith only [h]

lemma sum_cells_plaquettes {n : ℕ} (f : Plaquette 4 (doubleIndex n) → ℝ) :
    (∑p : Plaquette 4 n,∑b : PathIndex,f (MaxwellAveragedBlock.cellPoint p.1 b,p.2))=∑p,f p := by
  simp only [Fintype.sum_prod_type]
  rw [sum_comm,sum_comm (s:=univ) (t:=(univ : Finset (Plane 4)))]
  apply sum_congr rfl
  intro a _
  exact MaxwellAveragedBlock.sum_cells (fun z => f (z,a))

lemma coherentLoopAction_eq_rectangles {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    coherentLoopAction U=(1/16:ℝ)*∑p : Plaquette 4 (doubleIndex n),
      potential (rectangleAlong U p.1 p.2.1.1 p.2.1.2) := by
  unfold coherentLoopAction
  simp_rw [coherentLoop_eq_rectangle,WilsonBianchi.potential_conjugate]
  congr 1
  simpa only [rectangleAlong,rectangle] using
    sum_cells_plaquettes (fun p => potential (rectangle U p.1 p.2))

/-- A volume-independent nonlinear spatial dissipation budget for every
actual fine field, with both covariant directions and quartic curvature. -/
theorem covariant_quartic_energy_le_rectangle_loss {n : ℕ}
    (U : Link 4 (doubleIndex n) → SU2) :
    (1/4:ℝ)*(∑p : Plaquette 4 (doubleIndex n),potential (holonomy (fun i=>U (linkAt p i)))^2)+
      (1/16:ℝ)*covariantCurvatureEnergy U≤
      SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U-coherentLoopAction U := by
  have h := covariant_curvature_budget U
  rw [coherentLoopAction_eq_rectangles]
  linarith only [h]


/-- Covariant backward difference in the frame of the current link vertex. -/
def backwardCurvatureDifference {n : ℕ} (U : Link 4 n → SU2) (x : Site 4 n) (μ ν δ : Fin 4) : ℍ :=
  (quaternion (faceAlong U x μ ν)).im-
    (quaternion ((U (x-step δ,δ))⁻¹*faceAlong U (x-step δ) μ ν*U (x-step δ,δ))).im

lemma backwardCurvatureDifference_norm_sq {n : ℕ} (U : Link 4 n → SU2)
    (x : Site 4 n) (μ ν δ : Fin 4) :
    ‖backwardCurvatureDifference U x μ ν δ‖^2=
      ‖covariantCurvatureDifference U (x-step δ) μ ν δ‖^2 := by
  have h := im_difference_sq_conjugate (U (x-step δ,δ))
    (faceAlong U x μ ν) ((U (x-step δ,δ))⁻¹*faceAlong U (x-step δ) μ ν*U (x-step δ,δ))
  have he : U (x-step δ,δ)*((U (x-step δ,δ))⁻¹*faceAlong U (x-step δ) μ ν*U (x-step δ,δ))*
      (U (x-step δ,δ))⁻¹=faceAlong U (x-step δ) μ ν := by group
  rw [he] at h
  simpa only [backwardCurvatureDifference,covariantCurvatureDifference,sub_add_cancel] using h.symm

lemma backwardCurvatureDifference_swap {n : ℕ} (U : Link 4 n → SU2)
    (x : Site 4 n) (μ ν δ : Fin 4) :
    backwardCurvatureDifference U x ν μ δ= -backwardCurvatureDifference U x μ ν δ := by
  have he : (U (x-step δ,δ))⁻¹*(faceAlong U (x-step δ) μ ν)⁻¹*U (x-step δ,δ)=
      ((U (x-step δ,δ))⁻¹*faceAlong U (x-step δ) μ ν*U (x-step δ,δ))⁻¹ := by group
  unfold backwardCurvatureDifference
  rw [faceAlong_swap U x μ ν,faceAlong_swap U (x-step δ) μ ν,he]
  simp only [SU2WilsonAveragedLinearization.quaternion_inv_star,Quaternion.im_star]
  abel

/-- Covariant divergence of the actual imaginary plaquette curvature. -/
def wilsonForce {n : ℕ} (U : Link 4 n → SU2) (l : Link 4 n) : ℍ :=
  ∑ν∈univ.erase l.2,backwardCurvatureDifference U l.1 l.2 ν ν

def wilsonForceEnergy {n : ℕ} (U : Link 4 n → SU2) : ℝ := ∑l : Link 4 n,‖wilsonForce U l‖^2

lemma wilsonForce_sq_le {n : ℕ} (U : Link 4 n → SU2) (l : Link 4 n) :
    ‖wilsonForce U l‖^2≤3*∑ν∈univ.erase l.2,‖backwardCurvatureDifference U l.1 l.2 ν ν‖^2 := by
  have h0 := norm_sum_le (univ.erase l.2) (fun ν => backwardCurvatureDifference U l.1 l.2 ν ν)
  have h := sq_sum_le_card_mul_sum_sq (s:=univ.erase l.2)
    (f:=fun ν => ‖backwardCurvatureDifference U l.1 l.2 ν ν‖)
  have hc : ((univ.erase l.2 : Finset (Fin 4)).card:ℝ)=3 := by simp
  rw [hc] at h
  exact ((sq_le_sq₀ (norm_nonneg _) (sum_nonneg (fun _ _=>norm_nonneg _))).mpr h0).trans h

lemma sum_ordered_plane (f : Fin 4 → Fin 4 → ℝ) :
    (∑μ : Fin 4,∑ν∈univ.erase μ,f μ ν)=
      ∑a : Plane 4,(f a.1.1 a.1.2+f a.1.2 a.1.1) := by
  rw [PathBlock.sum_plane_four]
  simp only [Fin.sum_univ_four]
  have he (μ : Fin 4) : (∑ν∈univ.erase μ,f μ ν)=∑ν : Fin 4,if ν=μ then 0 else f μ ν := by
    rw [sum_ite]
    simp only [sum_const_zero,zero_add]
    congr 1
    ext ν
    simp [eq_comm]
  simp_rw [he]
  simp only [Fin.sum_univ_four]
  simp only [Fin.reduceEq,if_true,if_false,add_zero,zero_add]
  ring

lemma sum_backwardCurvatureDifference_sq {n : ℕ} (U : Link 4 n → SU2) :
    (∑l : Link 4 n,∑ν∈univ.erase l.2,‖backwardCurvatureDifference U l.1 l.2 ν ν‖^2)=
      covariantCurvatureEnergy U := by
  simp_rw [backwardCurvatureDifference_norm_sq]
  rw [Fintype.sum_prod_type]
  have h := sum_ordered_plane (fun μ ν => ∑x : Site 4 n,
    ‖covariantCurvatureDifference U (x-step ν) μ ν ν‖^2)
  have ht (μ ν : Fin 4) : (∑x : Site 4 n,‖covariantCurvatureDifference U (x-step ν) μ ν ν‖^2)=
      ∑x : Site 4 n,‖covariantCurvatureDifference U x μ ν ν‖^2 := by
    simpa only [sub_eq_add_neg,Equiv.coe_addRight] using Equiv.sum_comp (Equiv.addRight (-step ν))
      (fun x : Site 4 n => ‖covariantCurvatureDifference U x μ ν ν‖^2)
  simp_rw [ht,covariantCurvatureDifference_swap_norm] at h
  rw [sum_comm]
  simp_rw [sum_comm (s:=univ) (t:=univ.erase _)]
  simp_rw [ht]
  rw [h]
  unfold covariantCurvatureEnergy
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [sum_add_distrib]
  ring

lemma wilsonForceEnergy_le_covariantCurvature {n : ℕ} (U : Link 4 n → SU2) :
    wilsonForceEnergy U≤3*covariantCurvatureEnergy U := by
  have h := sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n))) => wilsonForce_sq_le U l)
  rw [←mul_sum,sum_backwardCurvatureDifference_sq] at h
  exact h

lemma wilsonForce_quartic_le_rectangle_loss {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    wilsonForceEnergy U+12*(∑p : Plaquette 4 (doubleIndex n),potential (holonomy (fun i=>U (linkAt p i)))^2)≤
      48*(SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U-coherentLoopAction U) := by
  have h := covariant_quartic_energy_le_rectangle_loss U
  have hf := wilsonForceEnergy_le_covariantCurvature U
  linarith only [h,hf]


local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q := by simpa only [star_trivial] using Quaternion.star_smul r q

lemma neg_real_mul_pure (q r : ℍ) (hq : q.re=0) :
    -(q*r).re=inner ℝ q r.im := by
  simp only [Quaternion.inner_def,Quaternion.re_mul,Quaternion.re_im,Quaternion.imI_im,
    Quaternion.imJ_im,Quaternion.imK_im,Quaternion.re_star,Quaternion.imI_star,
    Quaternion.imJ_star,Quaternion.imK_star,hq]
  ring

lemma real_mul_cycle (q r : ℍ) : (q*r).re=(r*q).re := by
  simp only [Quaternion.re_mul]
  ring

/-- The four exact left-link plaquette scores, in their own vertex frames. -/
def plaquetteLeftDerivative (v : Fin 4 → SU2) (ξ : Fin 4 → ℍ) : ℝ :=
  inner ℝ (ξ 0) (quaternion (holonomy v)).im+
    inner ℝ (ξ 1) (quaternion ((v 0)⁻¹*holonomy v*v 0)).im-
    inner ℝ (ξ 2) (quaternion ((v 3)⁻¹*holonomy v*v 3)).im-
    inner ℝ (ξ 3) (quaternion (holonomy v)).im

lemma plaquetteLeftDerivative_eq (v : Fin 4 → SU2) (ξ : Fin 4 → ℍ) (hξ : ∀i,(ξ i).re=0) :
    plaquetteLeftDerivative v ξ= -(
      (((ξ 0*quaternion (v 0))*quaternion (v 1)+quaternion (v 0)*(ξ 1*quaternion (v 1)))*
        star (quaternion (v 2))+quaternion (v 0)*quaternion (v 1)*star (ξ 2*quaternion (v 2)))*
          star (quaternion (v 3))+
      quaternion (v 0)*quaternion (v 1)*star (quaternion (v 2))*star (ξ 3*quaternion (v 3))).re := by
  have he0 : (v 0)⁻¹*holonomy v*v 0=v 1*(v 2)⁻¹*(v 3)⁻¹*v 0 := by unfold holonomy;group
  have he3 : (v 3)⁻¹*holonomy v*v 3=(v 3)⁻¹*v 0*v 1*(v 2)⁻¹ := by unfold holonomy;group
  unfold plaquetteLeftDerivative
  rw [he0,he3]
  simp_rw [←neg_real_mul_pure _ _ (hξ _)]
  simp only [holonomy,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star,
    star_mul,Quaternion.star_eq_neg.mpr (hξ 2),Quaternion.star_eq_neg.mpr (hξ 3),
    mul_neg,neg_mul,mul_add,add_mul,Quaternion.re_add,Quaternion.re_neg,mul_assoc]
  have hr1 := real_mul_cycle (quaternion (v 0))
    (ξ 1*quaternion (v 1)*star (quaternion (v 2))*star (quaternion (v 3)))
  have hr2 := real_mul_cycle (quaternion (v 0)*quaternion (v 1)*star (quaternion (v 2)))
    (ξ 2*star (quaternion (v 3)))
  have hr3 := real_mul_cycle (quaternion (v 0)*quaternion (v 1)*star (quaternion (v 2))*star (quaternion (v 3))) (ξ 3)
  simp only [mul_assoc] at hr1 hr2 hr3
  linarith only [hr1,hr2,hr3]

/-- Differentiation of the actual unitary plaquette under arbitrary pure
left Lie tangents, including all four oriented contacts. -/
lemma hasDerivAt_plaquette_left (v : ℝ → Fin 4 → SU2) (ξ : Fin 4 → ℍ) (t : ℝ)
    (hξ : ∀i,(ξ i).re=0)
    (hv : ∀i,HasDerivAt (fun s=>quaternion (v s i)) (ξ i*quaternion (v t i)) t) :
    HasDerivAt (fun s=>potential (holonomy (v s))) (plaquetteLeftDerivative (v t) ξ) t := by
  have hp := (((hv 0).mul (hv 1)).mul (hv 2).star).mul (hv 3).star
  have h := (hasDerivAt_const t (1:ℝ)).sub (realCLM.hasFDerivAt.comp_hasDerivAt t hp)
  have he (s : ℝ) : potential (holonomy (v s))=
      1-realCLM (quaternion (v s 0)*quaternion (v s 1)*star (quaternion (v s 2))*star (quaternion (v s 3))) := by
    simp only [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,
      holonomy,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star,realCLM_apply]
  simp_rw [he]
  convert! h using 1
  simpa only [realCLM_apply,zero_sub,Pi.mul_apply] using plaquetteLeftDerivative_eq (v t) ξ hξ


lemma sum_shifted_pair {n : ℕ} (f : Site 4 n → Site 4 n → ℝ) (δ : Site 4 n) :
    (∑x : Site 4 n,f (x+δ) x)=∑x : Site 4 n,f x (x-δ) := by
  simpa only [Equiv.coe_addRight,add_sub_cancel_right] using
    Equiv.sum_comp (Equiv.addRight δ) (fun x : Site 4 n => f x (x-δ))

lemma sum_plaquetteLeftDerivative_plane {n : ℕ} (U : Link 4 n → SU2)
    (ξ : Link 4 n → ℍ) (a : Plane 4) :
    (∑x : Site 4 n,plaquetteLeftDerivative (fun i => U (linkAt (x,a) i))
      (fun i=>ξ (linkAt (x,a) i)))=
      (∑x : Site 4 n,inner ℝ (ξ (x,a.1.1)) (backwardCurvatureDifference U x a.1.1 a.1.2 a.1.2))+
      (∑x : Site 4 n,inner ℝ (ξ (x,a.1.2)) (backwardCurvatureDifference U x a.1.2 a.1.1 a.1.1)) := by
  have he (x : Site 4 n) : plaquetteLeftDerivative (fun i => U (linkAt (x,a) i))
      (fun i=>ξ (linkAt (x,a) i))=
      inner ℝ (ξ (x,a.1.1)) (quaternion (faceAlong U x a.1.1 a.1.2)).im+
      inner ℝ (ξ (x+step a.1.1,a.1.2))
        (quaternion ((U (x,a.1.1))⁻¹*faceAlong U x a.1.1 a.1.2*U (x,a.1.1))).im-
      inner ℝ (ξ (x+step a.1.2,a.1.1))
        (quaternion ((U (x,a.1.2))⁻¹*faceAlong U x a.1.1 a.1.2*U (x,a.1.2))).im-
      inner ℝ (ξ (x,a.1.2)) (quaternion (faceAlong U x a.1.1 a.1.2)).im := rfl
  simp_rw [he]
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,
    sum_shifted_pair (fun y x : Site 4 n => inner ℝ (ξ (y,a.1.2))
      (quaternion ((U (x,a.1.1))⁻¹*faceAlong U x a.1.1 a.1.2*U (x,a.1.1))).im) (step a.1.1),
    sum_shifted_pair (fun y x : Site 4 n => inner ℝ (ξ (y,a.1.1))
      (quaternion ((U (x,a.1.2))⁻¹*faceAlong U x a.1.1 a.1.2*U (x,a.1.2))).im) (step a.1.2)]
  simp_rw [backwardCurvatureDifference_swap U _ a.1.1 a.1.2 a.1.1]
  simp only [backwardCurvatureDifference,inner_neg_right,inner_sub_right,sum_sub_distrib,sum_neg_distrib]
  ring

lemma sum_plaquetteLeftDerivative {n : ℕ} (U : Link 4 n → SU2) (ξ : Link 4 n → ℍ) :
    (∑p : Plaquette 4 n,plaquetteLeftDerivative (fun i => U (linkAt p i))
      (fun i => ξ (linkAt p i)))=∑l : Link 4 n,inner ℝ (ξ l) (wilsonForce U l) := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp_rw [sum_plaquetteLeftDerivative_plane]
  have h := sum_ordered_plane (fun μ ν => ∑x : Site 4 n,
    inner ℝ (ξ (x,μ)) (backwardCurvatureDifference U x μ ν ν))
  rw [←h]
  simp only [wilsonForce,Fintype.sum_prod_type,inner_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro μ _
  rw [sum_comm]

/-- The divergence above is exactly the first derivative of the Wilson
action for arbitrary actual unitary curves and pure left Lie tangents. -/
theorem hasDerivAt_totalAction_left {n : ℕ} (U : ℝ → Link 4 n → SU2)
    (ξ : Link 4 n → ℍ) (t : ℝ) (hξ : ∀l,(ξ l).re=0)
    (hU : ∀l,HasDerivAt (fun s=>quaternion (U s l)) (ξ l*quaternion (U t l)) t) :
    HasDerivAt (fun s=>SU2WilsonAssembly.ScaleTwo.totalAction n (U s))
      (∑l : Link 4 n,inner ℝ (ξ l) (wilsonForce (U t) l)) t := by
  have h := HasDerivAt.fun_sum (u:=univ) (fun p (_ : p∈(univ : Finset (Plaquette 4 n))) =>
    hasDerivAt_plaquette_left (fun s i=>U s (linkAt p i)) (fun i=>ξ (linkAt p i)) t
      (fun i => hξ (linkAt p i)) (fun i=>hU (linkAt p i)))
  rw [sum_plaquetteLeftDerivative] at h
  simpa only [SU2WilsonAssembly.ScaleTwo.totalAction_apply] using h


lemma wilsonForce_re_zero {n : ℕ} (U : Link 4 n → SU2) (l : Link 4 n) : (wilsonForce U l).re=0 := by
  change (QuaternionAlgebra.reₗ _ _ _ : ℍ →ₗ[ℝ] ℝ) (∑ν∈univ.erase l.2,
    backwardCurvatureDifference U l.1 l.2 ν ν)=0
  rw [map_sum]
  change (∑ν∈univ.erase l.2,(backwardCurvatureDifference U l.1 l.2 ν ν).re)=0
  simp only [backwardCurvatureDifference,Quaternion.re_sub,Quaternion.re_im,sub_self,sum_const_zero]

/-- The directional derivative is realized by the actual SU(2) exponential
curves; no abstract tangent-existence premise remains. -/
theorem hasDerivAt_totalAction_exp_left {n : ℕ} (U : Link 4 n → SU2)
    (A : Link 4 n → Vector) :
    HasDerivAt (fun t : ℝ=>SU2WilsonAssembly.ScaleTwo.totalAction n
      (fun l=>expChart (t • A l)*U l))
      (∑l : Link 4 n,inner ℝ (imaginary (A l)) (wilsonForce U l)) 0 := by
  have hd (l : Link 4 n) : HasDerivAt
      (fun t : ℝ=>quaternion (expChart (t • A l)*U l)) (imaginary (A l)*quaternion (U l)) 0 := by
    have hi : HasDerivAt (fun t : ℝ=>t • imaginary (A l)) (imaginary (A l)) 0 := by
      simpa only [id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const (imaginary (A l))
    have he : HasFDerivAt (NormedSpace.exp : ℍ → ℍ) (1 : ℍ →L[ℝ] ℍ)
        ((fun t : ℝ=>t • imaginary (A l)) 0) := by
      simpa only [zero_smul] using hasFDerivAt_exp_zero (𝕂:=ℝ) (𝔸:=ℍ)
    have h := (he.comp_hasDerivAt 0 hi).mul_const (quaternion (U l))
    convert! h using 1 <;>
      simp only [quaternion_mul,quaternion_expChart,map_smul,one_apply_eq_self,Function.comp_apply]
  have h := hasDerivAt_totalAction_left (fun t l=>expChart (t • A l)*U l)
    (fun l=>imaginary (A l)) 0 (fun l=>imaginary_re (A l)) (fun l=>by simpa using hd l)
  simpa only [zero_smul,expChart_zero,one_mul] using h

/-- In particular the divergence norm is the actual Wilson gradient norm,
with unit quaternion generators fixing its normalization. -/
theorem hasDerivAt_totalAction_wilsonForce {n : ℕ} (U : Link 4 n → SU2) :
    HasDerivAt (fun t : ℝ=>SU2WilsonAssembly.ScaleTwo.totalAction n
      (fun l=>expChart (t • vectorL (wilsonForce U l))*U l)) (wilsonForceEnergy U) 0 := by
  have he (l : Link 4 n) : imaginary (vectorL (wilsonForce U l))=wilsonForce U l := by
    rw [imaginary_vectorL]
    apply Quaternion.ext <;> simp [wilsonForce_re_zero U l]
  have h := hasDerivAt_totalAction_exp_left U (fun l=>vectorL (wilsonForce U l))
  simpa only [he,real_inner_self_eq_norm_sq,wilsonForceEnergy] using h

/-- A fine translation with its actual field-dependent endpoint gauge. -/
def covariantTranslate {n : ℕ} {E : Type*} [Group E]
    (U : Link 4 n → E) (δ : Fin 4) : Link 4 n → E :=
  WilsonDyadicGeometry.gaugeAct (fun x=>U (x,δ)) (fun l=>U (l.1+step δ,l.2))

lemma faceAlong_translate {n : ℕ} {E : Type*} [Group E]
    (U : Link 4 n → E) (t x : Site 4 n) (μ ν : Fin 4) :
    faceAlong (fun l=>U (l.1+t,l.2)) x μ ν=faceAlong U (x+t) μ ν := by
  simp only [faceAlong]
  congr 3 <;> abel

lemma totalAction_translate {n : ℕ} (U : Link 4 n → SU2) (t : Site 4 n) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (fun l=>U (l.1+t,l.2))=
      SU2WilsonAssembly.ScaleTwo.totalAction n U := by
  simp only [SU2WilsonAssembly.ScaleTwo.totalAction_apply,Fintype.sum_prod_type]
  have he (x : Site 4 n) (a : Plane 4) :
      potential (holonomy (fun i=>U ((linkAt (x,a) i).1+t,(linkAt (x,a) i).2)))=
      potential (holonomy (fun i=>U (linkAt (x+t,a) i))) := by
    calc
      _ = potential (faceAlong (fun l=>U (l.1+t,l.2)) x a.1.1 a.1.2) :=
        congrArg SU2WilsonBlockIntegration.potential
          (faceAlong_eq_holonomy (fun l=>U (l.1+t,l.2)) (x,a)).symm
      _ = potential (faceAlong U (x+t) a.1.1 a.1.2) := by rw [faceAlong_translate]
      _ = _ := congrArg SU2WilsonBlockIntegration.potential (faceAlong_eq_holonomy U (x+t,a))
  simp_rw [he]
  rw [sum_comm,sum_comm (s:=univ) (t:=(univ : Finset (Plane 4)))]
  apply sum_congr rfl
  intro a _
  exact Equiv.sum_comp (Equiv.addRight t) (fun x=>potential (holonomy (fun i=>U (linkAt (x,a) i))))

/-- Exact finite-lattice symmetry, before any averaging or approximation.
It does not assert monotonicity of the polar average. -/
theorem totalAction_covariantTranslate {n : ℕ} (U : Link 4 n → SU2) (δ : Fin 4) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (covariantTranslate U δ)=
      SU2WilsonAssembly.ScaleTwo.totalAction n U := by
  rw [covariantTranslate,SU2WilsonAssembly.ScaleTwo.totalAction_gauge,totalAction_translate]


end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedDissipation
