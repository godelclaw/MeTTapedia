import Mettapedia.QuantumTheory.YangMills.WilsonCovariantTransport
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability

/-!
# The actual coarse Wilson force is paid by fine curvature dissipation

The existing fine-face source is exactly an average of ordered covariant
words of length at most six. Its connection comparison and its error from
the actual polar plaquette chord are controlled by the fine quartic budget
`Q`. The actual sixteen-path block therefore satisfies, for every field,

`forceEnergy (block U) <= 2^17 * fullGradientEnergy U + 2^48 * Q`.

The constants precede volume and field; zero path means are included.
The anchored two-link field is used only as a comparison connection in
the proof. All conclusions concern the existing actual averaged block.

At total fine action `S <= 2^(-80)`, critical covariant control pays the
actual coarse force from the reserved coherent loss:

`S(block U) + forceEnergy (block U) / 2^56 + (S - Ecoherent) / 2
 <= S + 2^21 * S * sqrt S / Lfine^2`.

The finite-size harmonic remainder is explicit. No replacement of the
generated measure, arbitrary soft-history iteration or identity-normalized
free-energy bound is asserted by this module.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open Finset
open scoped Classical Quaternion InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability
open StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonAveragedPaths
open SU2WilsonAveragedCurvature SU2WilsonAveragedDissipation SU2WilsonBlockIntegration

open WilsonCovariantEnergy

def rectangleWord (a : Plane 4) : Fin 4 → List (Fin 4) := ![[a.1.1],[],[a.1.2,a.1.1],[a.1.2]]

lemma rectangleWord_length (a : Plane 4) (i : Fin 4) : (rectangleWord a i).length≤2 := by
  fin_cases i <;> simp [rectangleWord]

lemma directions_length (b : MaxwellAveragedBlock.Cell 4) : (directions b).length≤4 := by
  unfold directions
  split_ifs <;> decide

lemma sourceWord_length (a : Plane 4) (b : MaxwellAveragedBlock.Cell 4) (i : Fin 4) :
    (directions b++rectangleWord a i).length≤6 := by
  rw [List.length_append]
  have h1 := directions_length b
  have h2 := rectangleWord_length a i
  omega

lemma rectangleFace_chord {n : ℕ} (U : Link 4 n → SU2) (a : Plane 4) (i : Fin 4) (x : Site 4 n) :
    quaternion (rectangleFace U x a i)-1=transport U (rectangleWord a i) (faceChord U a.1.1 a.1.2) x := by
  rw [rectangleFace,quaternion_conjugate_chord]
  rw [←faceAlong_eq_holonomy]
  fin_cases i
  · change _=forward U a.1.1 (faceChord U a.1.1 a.1.2) x
    rfl
  · change quaternion 1*(quaternion (faceAlong U x a.1.1 a.1.2)-1)*star (quaternion 1)=
      faceChord U a.1.1 a.1.2 x
    simp only [quaternion_one,star_one,one_mul,mul_one,faceChord]
  · change quaternion (U (x,a.1.2)*U (x+step a.1.2,a.1.1))*
        (quaternion (faceAlong U (x+step a.1.1+step a.1.2) a.1.1 a.1.2)-1)*
        star (quaternion (U (x,a.1.2)*U (x+step a.1.2,a.1.1)))=
      forward U a.1.2 (forward U a.1.1 (faceChord U a.1.1 a.1.2)) x
    have h : x+step a.1.1+step a.1.2=x+step a.1.2+step a.1.1 := by abel
    rw [h]
    simp only [forward,faceChord,quaternion_mul,star_mul]
    noncomm_ring
  · change _=forward U a.1.2 (faceChord U a.1.1 a.1.2) x
    rfl

lemma transportedFace_chord {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (p : Plaquette 4 n)
    (b : MaxwellAveragedBlock.Cell 4) (i : Fin 4) :
    quaternion (transportedFace U p b i)-1=
      transport U (directions b++rectangleWord p.2 i) (faceChord U p.2.1.1 p.2.1.2) (doubleSite p.1) := by
  rw [transport_append,transport_apply,transportedFace,quaternion_conjugate_chord]
  rw [endpoint_directions,←rectangleFace_chord]
  rfl

lemma sourceLinear_eq_transports {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (p : Plaquette 4 n) :
    sourceLinear U p=(1/16:ℝ) • ∑b : MaxwellAveragedBlock.Cell 4,∑i : Fin 4,
      transport U (directions b++rectangleWord p.2 i) (faceChord U p.2.1.1 p.2.1.2) (doubleSite p.1) := by
  simp only [sourceLinear,average,transportedFace_chord]

def fineSource {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (a : Plane 4) : Field (doubleIndex n) :=
  (1/16:ℝ) • ∑bi : MaxwellAveragedBlock.Cell 4 × Fin 4,
    transport U (directions bi.1++rectangleWord a bi.2) (faceChord U a.1.1 a.1.2)

lemma fineSource_restrict {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (a : Plane 4) (x : Site 4 n) :
    evenSiteRestriction (fineSource U a) x=sourceLinear U (x,a) := by
  rw [sourceLinear_eq_transports]
  simp only [evenSiteRestriction,fineSource,Pi.smul_apply,Finset.sum_apply,Fintype.sum_prod_type]

lemma fourthEnergy_fineSource_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (a : Plane 4) :
    fourthEnergy (fineSource U a)≤1024*quarticEnergy U := by
  unfold fineSource
  rw [fourthEnergy_smul]
  have h := fourthEnergy_sum_le (fun bi : MaxwellAveragedBlock.Cell 4 × Fin 4=>
    transport U (directions bi.1++rectangleWord a bi.2) (faceChord U a.1.1 a.1.2))
  simp only [fourthEnergy_transport,sum_const,card_univ,nsmul_eq_mul] at h
  norm_num only [Fintype.card_prod,MaxwellAveragedBlock.Cell,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  have h4 : fourthEnergy (faceChord U a.1.1 a.1.2)≤4*quarticEnergy U := by
    rw [fourthEnergy_faceChord]
    exact mul_le_mul_of_nonneg_left (planeQuartic_le U _ _) (by norm_num)
  nlinarith only [h,h4]

lemma energy_double_fineSource_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (a : Plane 4) (δ : Fin 4) :
    energy (forward U δ (forward U δ (fineSource U a))-fineSource U a)≤
      4096*energy (plus U δ (faceChord U a.1.1 a.1.2))+163840*quarticEnergy U := by
  let f : MaxwellAveragedBlock.Cell 4 × Fin 4 → Field (doubleIndex n) := fun bi=>
    transport U (directions bi.1++rectangleWord a bi.2) (faceChord U a.1.1 a.1.2)
  have hp (bi : MaxwellAveragedBlock.Cell 4 × Fin 4) :
      energy (forward U δ (forward U δ (f bi))-f bi)≤
        256*energy (plus U δ (faceChord U a.1.1 a.1.2))+10240*quarticEnergy U := by
    have h1 := energy_double_forward_sub_le U δ (f bi)
    have h2 := energy_plus_short_word_faceChord_le U δ a.1.1 a.1.2
      (directions bi.1++rectangleWord a bi.2) (sourceWord_length a bi.1 bi.2)
    linarith only [h1,h2]
  have he : forward U δ (forward U δ (fineSource U a))-fineSource U a=
      (1/16:ℝ) • ∑bi : MaxwellAveragedBlock.Cell 4 × Fin 4,
        (forward U δ (forward U δ (f bi))-f bi) := by
    unfold fineSource
    rw [forward_smul,forward_smul,forward_sum,forward_sum,←smul_sub,←sum_sub_distrib]
  rw [he,energy_smul]
  have h := energy_sum_le (fun bi : MaxwellAveragedBlock.Cell 4 × Fin 4=>
    forward U δ (forward U δ (f bi))-f bi)
  have hs := sum_le_sum (fun bi (_ : bi∈(univ : Finset (MaxwellAveragedBlock.Cell 4 × Fin 4)))=>hp bi)
  simp only [sum_const,card_univ,nsmul_eq_mul] at hs
  norm_num only [Fintype.card_prod,MaxwellAveragedBlock.Cell,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h hs
  linarith only [h,hs]

lemma energy_anchored_source_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (a : Plane 4) (δ : Fin 4) :
    energy (plus (blockField U) δ (fun x=>sourceLinear U (x,a)))≤
      4096*energy (plus U δ (faceChord U a.1.1 a.1.2))+163840*quarticEnergy U := by
  have he : (fun x=>sourceLinear U (x,a))=evenSiteRestriction (fineSource U a) := by
    funext x
    exact (fineSource_restrict U a x).symm
  rw [he,plus,forward_restrict]
  have he2 : evenSiteRestriction (forward U δ (forward U δ (fineSource U a)))-evenSiteRestriction (fineSource U a)=
      evenSiteRestriction (forward U δ (forward U δ (fineSource U a))-fineSource U a) := rfl
  rw [he2]
  exact (energy_restrict_le _).trans (energy_double_fineSource_le U a δ)

lemma sum_sourceBudget_sq_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    (∑p : Plaquette 4 n,sourceBudget U p^2)≤quarticEnergy U := by
  have hp (p : Plaquette 4 n) : sourceBudget U p^2≤(1/4:ℝ)*
      ∑b : MaxwellAveragedBlock.Cell 4,∑i : Fin 4,
        potential (holonomy (fun j=>U (linkAt (rectangleSource (MaxwellAveragedBlock.cellPoint p.1 b) p.2 i) j)))^2 := by
    have h := sq_sum_le_card_mul_sum_sq (s:=(univ : Finset (MaxwellAveragedBlock.Cell 4 × Fin 4)))
      (f:=fun bi=>potential (holonomy (fun j=>U (linkAt
        (rectangleSource (MaxwellAveragedBlock.cellPoint p.1 bi.1) p.2 bi.2) j))))
    norm_num only [card_univ,Fintype.card_prod,MaxwellAveragedBlock.Cell,Fintype.card_fun,
      Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Fintype.sum_prod_type] at h
    unfold sourceBudget
    nlinarith only [h]
  have h := sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 n)))=>hp p)
  rw [←mul_sum,sum_rectangleSources (fun p : Plaquette 4 (doubleIndex n)=>
    potential (holonomy (fun i=>U (linkAt p i)))^2)] at h
  change (∑p : Plaquette 4 n,sourceBudget U p^2)≤(1/4:ℝ)*(4*quarticEnergy U) at h
  linarith only [h]

lemma block_linear_error_squared_sum_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    (∑p : Plaquette 4 n,‖plaquetteChord (SU2WilsonAveragedJets.block U) p-sourceLinear U p‖^2)≤
      34359738368*quarticEnergy U := by
  have hp (p : Plaquette 4 n) :
      ‖plaquetteChord (SU2WilsonAveragedJets.block U) p-sourceLinear U p‖^2≤
        2*‖SU2WilsonAveragedStability.blockChordError U p‖^2+32*sourceBudget U p^2 := by
    let A := ‖SU2WilsonAveragedStability.blockChordError U p‖
    let B := ‖coherentChord U p-sourceLinear U p‖
    have he : plaquetteChord (SU2WilsonAveragedJets.block U) p-sourceLinear U p=
        SU2WilsonAveragedStability.blockChordError U p+(coherentChord U p-sourceLinear U p) := by
      unfold SU2WilsonAveragedStability.blockChordError
      abel
    have hn : ‖plaquetteChord (SU2WilsonAveragedJets.block U) p-sourceLinear U p‖≤A+B := by
      rw [he]
      exact norm_add_le _ _
    have hs := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hn
    have hb : B^2≤16*sourceBudget U p^2 := by
      have h := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num : (0:ℝ)≤4)
        (sourceBudget_nonneg U p))).mpr (norm_coherent_linear_error_le U p)
      change B^2≤(4*sourceBudget U p)^2 at h
      nlinarith only [h]
    change _≤2*A^2+32*sourceBudget U p^2
    nlinarith only [hs,hb,sq_nonneg (A-B)]
  have h := sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 n)))=>hp p)
  simp only [sum_add_distrib,←mul_sum] at h
  have he := SU2WilsonAveragedStability.blockChordError_squared_sum_le U
  have hs := sum_sourceBudget_sq_le U
  have hq := SU2WilsonAveragedStability.quarticEnergy_nonneg U
  nlinarith only [h,he,hs,hq]

lemma block_anchored_fourth_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    (∑l : Link 4 n,‖quaternion (SU2WilsonAveragedJets.block U l)-quaternion (blockField U l)‖^4)≤
      1073741824*quarticEnergy U := by
  have hp (l : Link 4 n) :
      ‖quaternion (SU2WilsonAveragedJets.block U l)-quaternion (blockField U l)‖^4≤64*
        SU2WilsonAveragedClassical.meanDefect U l^2 := by
    let M := mean U l
    let W := quaternion (blockField U l)
    let B := quaternion (SU2WilsonAveragedJets.block U l)
    let D := SU2WilsonAveragedClassical.meanDefect U l
    have hnD : 0≤D := SU2WilsonAveragedClassical.meanDefect_nonneg U l
    have hb : ‖B-M‖≤1 := by
      rw [norm_polar_rounding]
      have hn := norm_nonneg (mean U l)
      linarith only [hn]
    have hd : ‖B-M‖≤D := by
      rw [norm_polar_rounding]
      exact SU2WilsonAveragedNormalizer.norm_defect_le_meanDefect U l
    have hs : ‖B-M‖^2≤D := by
      have h := mul_nonneg (norm_nonneg (B-M)) (sub_nonneg.mpr hb)
      nlinarith only [h,hd]
    have hm : ‖M-W‖^2≤2*D := by
      have hnorm := (sq_le_sq₀ (norm_nonneg (mean U l)) (by norm_num : (0:ℝ)≤1)).mpr (norm_mean_le U l)
      have hpair : inner ℝ M W=1-D := by
        dsimp only [M,W,D,SU2WilsonAveragedClassical.meanDefect,SU2WilsonAveragedKernel.pairing]
        rw [real_inner_comm]
        ring
      rw [norm_sub_sq_real,hpair]
      change ‖M‖^2-2*(1-D)+‖quaternion (blockField U l)‖^2≤2*D
      rw [norm_quaternion]
      nlinarith only [hnorm]
    have ht : ‖B-W‖≤‖B-M‖+‖M-W‖ := by
      have he : B-W=(B-M)+(M-W) := by abel
      rw [he]
      exact norm_add_le _ _
    have htri := (sq_le_sq₀ (norm_nonneg (B-W))
      (add_nonneg (norm_nonneg (B-M)) (norm_nonneg (M-W)))).mpr ht
    have h3 : ‖B-W‖^2≤6*D := by
      nlinarith only [htri,hs,hm,sq_nonneg (‖B-M‖-‖M-W‖)]
    have h4 := (sq_le_sq₀ (sq_nonneg ‖B-W‖) (mul_nonneg (by norm_num : (0:ℝ)≤6) hnD)).mpr h3
    change ‖B-W‖^4≤64*D^2
    nlinarith only [h4,sq_nonneg D]
  have h := sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n)))=>hp l)
  rw [←mul_sum] at h
  have hs := sum_meanDefect_sq_le U
  change (∑l : Link 4 n,SU2WilsonAveragedClassical.meanDefect U l^2)≤16777216*quarticEnergy U at hs
  linarith only [h,hs]

lemma fourthEnergy_source_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (a : Plane 4) :
    fourthEnergy (fun x=>sourceLinear U (x,a))≤1024*quarticEnergy U := by
  have he : (fun x=>sourceLinear U (x,a))=evenSiteRestriction (fineSource U a) := by
    funext x
    exact (fineSource_restrict U a x).symm
  rw [he]
  exact (fourthEnergy_restrict_le _).trans (fourthEnergy_fineSource_le U a)

lemma energy_block_source_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (a : Plane 4) (δ : Fin 4) :
    energy (plus (SU2WilsonAveragedJets.block U) δ (fun x=>sourceLinear U (x,a)))≤
      8192*energy (plus U δ (faceChord U a.1.1 a.1.2))+8589934592*quarticEnergy U := by
  have h := energy_plus_connection_le (SU2WilsonAveragedJets.block U) (blockField U) δ
    (fun x=>sourceLinear U (x,a))
  have ha := energy_anchored_source_le U a δ
  have hc := block_anchored_fourth_le U
  have hf := fourthEnergy_source_le U a
  have hq := SU2WilsonAveragedStability.quarticEnergy_nonneg U
  nlinarith only [h,ha,hc,hf,hq]

lemma energy_block_linear_error_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (a : Plane 4) :
    energy (fun x=>plaquetteChord (SU2WilsonAveragedJets.block U) (x,a)-sourceLinear U (x,a))≤
      34359738368*quarticEnergy U := by
  have hslice : energy (fun x=>plaquetteChord (SU2WilsonAveragedJets.block U) (x,a)-sourceLinear U (x,a))≤
      ∑p : Plaquette 4 n,‖plaquetteChord (SU2WilsonAveragedJets.block U) p-sourceLinear U p‖^2 := by
    exact sum_le_sum_of_injOn (s:=(univ : Finset (Site 4 n))) (t:=(univ : Finset (Plaquette 4 n)))
      (f:=fun x=>‖plaquetteChord (SU2WilsonAveragedJets.block U) (x,a)-sourceLinear U (x,a)‖^2)
      (g:=fun p=>‖plaquetteChord (SU2WilsonAveragedJets.block U) p-sourceLinear U p‖^2)
      (fun x=>(x,a)) (fun _ _ _ _ h=>congrArg Prod.fst h) (subset_univ _)
      (fun _ _=>le_refl _) (fun _ _ _=>sq_nonneg _)
  exact hslice.trans (block_linear_error_squared_sum_le U)

lemma energy_block_faceChord_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (a : Plane 4) (δ : Fin 4) :
    energy (plus (SU2WilsonAveragedJets.block U) δ
      (faceChord (SU2WilsonAveragedJets.block U) a.1.1 a.1.2))≤
        16384*energy (plus U δ (faceChord U a.1.1 a.1.2))+549755813888*quarticEnergy U := by
  let V := SU2WilsonAveragedJets.block U
  let f : Field n := fun x=>sourceLinear U (x,a)
  let e : Field n := fun x=>plaquetteChord V (x,a)-sourceLinear U (x,a)
  have he : faceChord V a.1.1 a.1.2=f+e := by
    funext x
    change quaternion (faceAlong V x a.1.1 a.1.2)-1=sourceLinear U (x,a)+
      (quaternion (holonomy (fun i=>V (linkAt (x,a) i)))-1-sourceLinear U (x,a))
    rw [faceAlong_eq_holonomy V (x,a)]
    abel
  have hadd : plus V δ (f+e)=plus V δ f+plus V δ e := by
    simp only [plus,forward_add]
    abel
  rw [he,hadd]
  have h := energy_add_le (plus V δ f) (plus V δ e)
  have hs := energy_block_source_le U a δ
  have he1 := energy_plus_le V δ e
  have he2 := energy_block_linear_error_le U a
  have hq := SU2WilsonAveragedStability.quarticEnergy_nonneg U
  change energy e≤34359738368*quarticEnergy U at he2
  change energy (plus V δ f)≤8192*energy (plus U δ (faceChord U a.1.1 a.1.2))+
    8589934592*quarticEnergy U at hs
  nlinarith only [h,hs,he1,he2,hq]

theorem block_chordGradient_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    chordGradientEnergy (SU2WilsonAveragedJets.block U)≤
      16384*chordGradientEnergy U+17592186044416*quarticEnergy U := by
  have h := sum_le_sum (fun δ (_ : δ∈(univ : Finset (Fin 4)))=>
    sum_le_sum (fun a (_ : a∈(univ : Finset (Plane 4)))=>energy_block_faceChord_le U a δ))
  have hc : Fintype.card (Plane 4)=6 := by decide
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,Fintype.card_fin,nsmul_eq_mul] at h
  change chordGradientEnergy (SU2WilsonAveragedJets.block U)≤
    16384*chordGradientEnergy U+549755813888*((6:ℝ)*(4*quarticEnergy U)) at h
  have hq := SU2WilsonAveragedStability.quarticEnergy_nonneg U
  linarith only [h,hq]

theorem coarse_force_energy_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    wilsonForceEnergy (SU2WilsonAveragedJets.block U)≤
      131072*gradientEnergy U (curvature U)+281474976710656*quarticEnergy U := by
  have hf := wilsonForceEnergy_le_chordGradient (SU2WilsonAveragedJets.block U)
  have hb := block_chordGradient_le U
  have hg := chordGradient_le_fullGradient U
  have hnG := gradientEnergy_nonneg U (curvature U)
  have hnQ := SU2WilsonAveragedStability.quarticEnergy_nonneg U
  linarith only [hf,hb,hg,hnG,hnQ]

theorem small_action_force_reserve {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (hS : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U≤1/(2:ℝ)^80) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (SU2WilsonAveragedJets.block U)+
      wilsonForceEnergy (SU2WilsonAveragedJets.block U)/72057594037927936+
        (1/2:ℝ)*(SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U-coherentAction U)≤
      SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U+
        2097152*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U*
          Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U)/(doubleIndex n+3:ℝ)^2 := by
  let S := SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U
  let H := S-coherentAction U
  let D := covariantCurvatureEnergy U
  let Q := quarticEnergy U
  let G := gradientEnergy U (curvature U)
  let R := S*Real.sqrt S/(doubleIndex n+3:ℝ)^2
  have hnS : 0≤S := SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ U
  have hnH : 0≤H := sub_nonneg.mpr (coherent_energy_le U)
  have hnQ : 0≤Q := SU2WilsonAveragedStability.quarticEnergy_nonneg U
  have hnR : 0≤R := div_nonneg (mul_nonneg hnS (Real.sqrt_nonneg S)) (sq_nonneg _)
  have hQ : Q≤4*H := quartic_energy_le_coherent_loss U
  have hD : D≤16*H := by
    have h := covariant_quartic_energy_le_rectangle_loss U
    have hc := coherentAction_le_loopAction U
    change (1/4:ℝ)*Q+(1/16:ℝ)*D≤S-coherentLoopAction U at h
    change D≤16*(S-coherentAction U)
    linarith only [h,hc,hnQ]
  have hg : G≤4*D+72*R := by
    have h := small_action_gradient U (hS.trans (by norm_num))
    change G≤4*D+72*S*Real.sqrt S/(doubleIndex n+3:ℝ)^2 at h
    convert h using 1 <;> dsimp only [R] <;> ring
  have hf := coarse_force_energy_le U
  change wilsonForceEnergy (SU2WilsonAveragedJets.block U)≤131072*G+281474976710656*Q at hf
  have hpaid : wilsonForceEnergy (SU2WilsonAveragedJets.block U)/72057594037927936≤
      H/4+1048576*R := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<72057594037927936)).mpr
    nlinarith only [hf,hg,hD,hQ,hnH,hnR]
  have hd := SU2WilsonAveragedStability.small_action_hard_descent U hS
  have hd' : SU2WilsonAssembly.ScaleTwo.totalAction n (SU2WilsonAveragedJets.block U)+
      (3/4:ℝ)*H≤S+1048576*R := by
    convert hd using 1 <;> dsimp only [S,H,R] <;> ring
  change SU2WilsonAssembly.ScaleTwo.totalAction n (SU2WilsonAveragedJets.block U)+
    wilsonForceEnergy (SU2WilsonAveragedJets.block U)/72057594037927936+(1/2:ℝ)*H≤S+
      2097152*S*Real.sqrt S/(doubleIndex n+3:ℝ)^2
  have hm : 2097152*S*Real.sqrt S/(doubleIndex n+3:ℝ)^2=2097152*R := by dsimp only [R];ring
  rw [hm]
  linarith only [hd',hpaid]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability
