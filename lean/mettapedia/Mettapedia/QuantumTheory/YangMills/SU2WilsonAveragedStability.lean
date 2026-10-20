import Mettapedia.QuantumTheory.YangMills.WilsonCovariantSobolev

/-!
# Small-total-action stability of the actual averaged SU(2) block

The block is the polar normalization of the sixteen common-endpoint
ordered paths. Its plaquette chord differs from the coherent averaged
rectangle chord by a squared counting norm at most `2^33 * Q`, where
`Q` is the actual fine sum of squared plaquette potentials. The resulting
all-field energy correction is at most
`2^17 * sqrt S * sqrt Q + 2^32 * Q`. Zero path means are included in this
comparison; no replacement of the actual block is made.

Critical covariant Sobolev control then gives, for total fine Wilson
action `S <= 2^(-80)` on a torus of side `Lf`,

`S(block U) + (3/4) * (S - Ecoherent) <= S + 2^20 * S * sqrt S / Lf^2`.

Every constant precedes volume and field. The coherent loss is a
comparison quantity, not a new generated density. The finite-size
harmonic remainder is explicit. This theorem does not claim exact action
monotonicity, stability from local plaquette smallness alone, a soft-history
bound, or an identity-normalized free-energy comparison.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
noncomputable section
open Finset
open scoped Classical Quaternion InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability
open StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonAveragedPaths
open SU2WilsonAveragedClassical SU2WilsonAveragedCurvature SU2WilsonAveragedDissipation
open WilsonCovariantEnergy (quarticEnergy)

lemma quarticEnergy_nonneg {n : ℕ} (U : Link 4 n → SU2) : 0≤quarticEnergy U :=
  sum_nonneg (fun _ _=>sq_nonneg _)

lemma softGap_block {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (l : Link 4 n) :
    softGap (SU2WilsonAveragedJets.block U) U l=0 := by
  have hp : SU2WilsonAveragedKernel.pairing (SU2WilsonAveragedJets.block U l) (mean U l)=‖mean U l‖ := by
    change inner ℝ (quaternion (SU2WilsonAveragedJets.block U l)) (mean U l)=_
    calc
      _=inner ℝ (quaternion (SU2WilsonAveragedJets.block U l))
          (‖mean U l‖ • quaternion (SU2WilsonAveragedJets.block U l)) :=
        congrArg (fun q : ℍ=>inner ℝ (quaternion (SU2WilsonAveragedJets.block U l)) q)
          (SU2WilsonAveragedJets.mean_eq_norm_smul_block U l)
      _=‖mean U l‖ := by
        rw [real_inner_smul_right,real_inner_self_eq_norm_sq,norm_quaternion]
        ring
  simp only [softGap,hp,sub_self]

lemma softRootBudget_block {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (p : Plaquette 4 n) :
    softRootBudget (SU2WilsonAveragedJets.block U) U p=0 := by
  simp only [softRootBudget,softGap_block,Real.sqrt_zero,sum_const_zero]

def blockChordError {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (p : Plaquette 4 n) : ℍ :=
  plaquetteChord (SU2WilsonAveragedJets.block U) p-coherentChord U p

lemma norm_blockChordError_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (p : Plaquette 4 n) :
    ‖blockChordError U p‖≤4*defectBudget U p := by
  have hA := norm_holonomy_sub_meanLoop_le U (SU2WilsonAveragedJets.block U) p
  change ‖quaternion (holonomy (fun i=>SU2WilsonAveragedJets.block U (linkAt p i)))-meanLoop U p‖≤
    defectBudget U p+2*softRootBudget (SU2WilsonAveragedJets.block U) U p at hA
  rw [softRootBudget_block,mul_zero,add_zero] at hA
  have hB := norm_coherent_sub_meanLoop_le U p
  change ‖average (fun b=>quaternion (coherentLoop U p b))-meanLoop U p‖≤3*defectBudget U p at hB
  have he : blockChordError U p=
      (quaternion (holonomy (fun i=>SU2WilsonAveragedJets.block U (linkAt p i)))-meanLoop U p)+
        (meanLoop U p-average (fun b=>quaternion (coherentLoop U p b))) := by
    unfold blockChordError plaquetteChord coherentChord
    abel
  rw [he]
  have h := norm_add_le
    (quaternion (holonomy (fun i=>SU2WilsonAveragedJets.block U (linkAt p i)))-meanLoop U p)
    (meanLoop U p-average (fun b=>quaternion (coherentLoop U p b)))
  rw [norm_sub_rev (meanLoop U p)] at h
  linarith only [h,hA,hB]

lemma sum_defectBudget_sq_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    (∑p : Plaquette 4 n,defectBudget U p^2)≤536870912*quarticEnergy U := by
  have hp (p : Plaquette 4 n) : defectBudget U p^2≤4*∑i : Fin 4,meanDefect U (linkAt p i)^2 := by
    have h := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun i : Fin 4=>meanDefect U (linkAt p i))
    norm_num only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at h
    exact h
  have h := sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 n)))=>hp p)
  rw [←mul_sum,sum_linkAt_total (fun l : Link 4 n=>meanDefect U l^2)] at h
  have hM := sum_meanDefect_sq_le U
  change (∑l : Link 4 n,meanDefect U l^2)≤16777216*quarticEnergy U at hM
  have hn := quarticEnergy_nonneg U
  nlinarith only [h,hM,hn]

theorem blockChordError_squared_sum_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    (∑p : Plaquette 4 n,‖blockChordError U p‖^2)≤8589934592*quarticEnergy U := by
  have hp (p : Plaquette 4 n) : ‖blockChordError U p‖^2≤16*defectBudget U p^2 := by
    have hs := (sq_le_sq₀ (norm_nonneg (blockChordError U p))
      (mul_nonneg (by norm_num : (0:ℝ)≤4) (defectBudget_nonneg U p))).mpr (norm_blockChordError_le U p)
    nlinarith only [hs]
  have h := sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 n)))=>hp p)
  rw [←mul_sum] at h
  have hD := sum_defectBudget_sq_le U
  nlinarith only [h,hD]

/-- The essential cubic term is retained; a quartic-only correction is false. -/
theorem polar_error_cubic_quartic {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (SU2WilsonAveragedJets.block U)-coherentAction U≤
      131072*Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U)*Real.sqrt (quarticEnergy U)+
        4294967296*quarticEnergy U := by
  let A := rootSumSq (fun p : Plaquette 4 n=>‖plaquetteChord (SU2WilsonAveragedJets.block U) p‖)
  let B := rootSumSq (fun p : Plaquette 4 n=>‖coherentChord U p‖)
  let E := rootSumSq (fun p : Plaquette 4 n=>‖blockChordError U p‖)
  have hA : A^2=2*SU2WilsonAssembly.ScaleTwo.totalAction n (SU2WilsonAveragedJets.block U) := by
    rw [rootSumSq_sq]
    simp only [plaquetteChord,norm_quaternion_sub_one_sq,←mul_sum,
      SU2WilsonAssembly.ScaleTwo.totalAction_apply]
  have hB : B^2=2*coherentAction U := by
    rw [rootSumSq_sq]
    unfold coherentAction
    ring
  have hE : E^2≤8589934592*quarticEnergy U := by
    rw [rootSumSq_sq]
    exact blockChordError_squared_sum_le U
  have htri : A≤B+E := by
    calc
      _≤rootSumSq (fun p : Plaquette 4 n=>‖coherentChord U p‖+‖blockChordError U p‖) := by
        apply rootSumSq_mono (fun _=>norm_nonneg _)
        intro p
        have he : plaquetteChord (SU2WilsonAveragedJets.block U) p=coherentChord U p+blockChordError U p := by
          unfold blockChordError
          abel
        rw [he]
        exact norm_add_le _ _
      _≤B+E := rootSumSq_add_le _ _
  have hnA : 0≤A := rootSumSq_nonneg _
  have hnB : 0≤B := rootSumSq_nonneg _
  have hnE : 0≤E := rootSumSq_nonneg _
  have hsq := (sq_le_sq₀ hnA (add_nonneg hnB hnE)).mpr htri
  have hS := SU2WilsonAssembly.ScaleTwo.totalAction_nonneg (doubleIndex n) U
  have hQ := quarticEnergy_nonneg U
  have hBp : B^2≤2*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U := by
    rw [hB]
    exact mul_le_mul_of_nonneg_left (coherent_energy_le U) (by norm_num)
  have hprod := mul_le_mul hBp hE (sq_nonneg E) (mul_nonneg (by norm_num) hS)
  have hprod' : B*E≤131072*Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U)*Real.sqrt (quarticEnergy U) := by
    apply (sq_le_sq₀ (mul_nonneg hnB hnE) (by positivity)).mp
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hS,Real.sq_sqrt hQ]
    nlinarith only [hprod]
  nlinarith only [hA,hB,hE,hsq,hprod']



/-- At a volume-independent total radius, the correction spends only a fraction
of the actual plane-derivative budget and an explicit harmonic error. -/
theorem small_action_polar_error {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (hS : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U≤1/(2:ℝ)^80) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (SU2WilsonAveragedJets.block U)-coherentAction U≤
      covariantCurvatureEnergy U/64+
        1048576*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U*
          Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U)/(doubleIndex n+3:ℝ)^2 := by
  let S := SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U
  let M := WilsonBianchi.curvatureEnergy U
  let G := WilsonCovariantEnergy.gradientEnergy U (WilsonCovariantEnergy.curvature U)
  let D := covariantCurvatureEnergy U
  let Q := quarticEnergy U
  let L : ℝ := doubleIndex n+3
  have hnS : 0≤S := SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ U
  have hnM : 0≤M := WilsonBianchi.curvatureEnergy_nonneg U
  have hnG : 0≤G := WilsonCovariantEnergy.gradientEnergy_nonneg U _
  have hnQ : 0≤Q := quarticEnergy_nonneg U
  have hMS : M≤2*S := WilsonCovariantEnergy.curvatureEnergy_le_action U
  have hs : S≤1/(2:ℝ)^80 := hS
  have hr : Real.sqrt S≤1/1099511627776 := by
    apply (Real.sqrt_le_left (by norm_num : (0:ℝ)≤1/1099511627776)).mpr
    norm_num at hs ⊢
    exact hs
  have hU (p : Plaquette 4 (doubleIndex n)) :
      SU2WilsonBlockIntegration.potential (holonomy (fun i=>U (linkAt p i)))≤1 := by
    have h := SU2WilsonAssembly.ScaleTwo.plaquette_potential_le_totalAction _ U p
    change _≤S at h
    have hs1 : S≤1 := hs.trans (by norm_num)
    exact h.trans hs1
  have hcoef : 72*131072*Real.sqrt S+144*4294967296*S≤1/256 := by
    norm_num at hs
    nlinarith only [hr,hs]
  have hgrad : G≤4*D+72*S*Real.sqrt S/L^2 :=
    WilsonCovariantEnergy.small_action_gradient U (hS.trans (by norm_num))
  have hrootQ : Real.sqrt Q≤72*G+4*S/L^2 := by
    have h := WilsonCovariantEnergy.quartic_root_le_gradient U hU
    have hm : 2*M≤4*S := by linarith only [hMS]
    have hd := div_le_div_of_nonneg_right hm (sq_nonneg L)
    change Real.sqrt Q≤72*G+2*M/L^2 at h
    linarith only [h,hd]
  have hQ : Q≤144*S*G+8*S^2/L^2 := by
    have h := WilsonCovariantEnergy.quartic_le_gradient U hU
    change Q≤72*M*G+2*M^2/L^2 at h
    have hMg := mul_le_mul_of_nonneg_right hMS hnG
    have hM2 := (sq_le_sq₀ hnM (mul_nonneg (by norm_num : (0:ℝ)≤2) hnS)).mpr hMS
    have hm : 2*M^2≤8*S^2 := by nlinarith only [hM2]
    have hd := div_le_div_of_nonneg_right hm (sq_nonneg L)
    nlinarith only [h,hMg,hd]
  have hs2 : S^2≤(1/1099511627776:ℝ)*S*Real.sqrt S := by
    calc
      _=(S*Real.sqrt S)*Real.sqrt S := by
        rw [mul_assoc,←pow_two,Real.sq_sqrt hnS]
        ring
      _≤(S*Real.sqrt S)*(1/1099511627776) :=
        mul_le_mul_of_nonneg_left hr (mul_nonneg hnS (Real.sqrt_nonneg S))
      _=_ := by ring
  have hmean : 524288*S*Real.sqrt S+34359738368*S^2≤524289*S*Real.sqrt S := by
    nlinarith only [hs2,mul_nonneg hnS (Real.sqrt_nonneg S)]
  have hp := polar_error_cubic_quartic U
  have h0 : SU2WilsonAssembly.ScaleTwo.totalAction n (SU2WilsonAveragedJets.block U)-coherentAction U≤
      (72*131072*Real.sqrt S+144*4294967296*S)*G+
        (524288*S*Real.sqrt S+34359738368*S^2)/L^2 := by
    calc
      _≤131072*Real.sqrt S*Real.sqrt Q+4294967296*Q := hp
      _≤131072*Real.sqrt S*(72*G+4*S/L^2)+4294967296*(144*S*G+8*S^2/L^2) := by
        gcongr
      _=_ := by ring
  have h1 : SU2WilsonAssembly.ScaleTwo.totalAction n (SU2WilsonAveragedJets.block U)-coherentAction U≤
      (1/256:ℝ)*G+524289*S*Real.sqrt S/L^2 := by
    refine h0.trans ?_
    gcongr
  have hg := mul_le_mul_of_nonneg_left hgrad (by norm_num : (0:ℝ)≤1/256)
  have hm : (72/256+524289:ℝ)*(S*Real.sqrt S)≤1048576*S*Real.sqrt S := by
    have hn := mul_nonneg hnS (Real.sqrt_nonneg S)
    nlinarith only [hn]
  have hd := div_le_div_of_nonneg_right hm (sq_nonneg L)
  change SU2WilsonAssembly.ScaleTwo.totalAction n (SU2WilsonAveragedJets.block U)-coherentAction U≤
    D/64+1048576*S*Real.sqrt S/L^2
  calc
    _≤(1/256:ℝ)*(4*D+72*S*Real.sqrt S/L^2)+524289*S*Real.sqrt S/L^2 := by
      linarith only [h1,hg]
    _=D/64+(72/256+524289)*(S*Real.sqrt S)/L^2 := by ring
    _≤_ := by linarith only [hd]

/-- One actual hard block step, with three quarters of its coherent loss reserved. -/
theorem small_action_hard_descent {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (hS : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U≤1/(2:ℝ)^80) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (SU2WilsonAveragedJets.block U)+
      (3/4:ℝ)*(SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U-coherentAction U)≤
        SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U+
          1048576*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U*
            Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U)/(doubleIndex n+3:ℝ)^2 := by
  have hp := small_action_polar_error U hS
  have hd := covariant_quartic_energy_le_rectangle_loss U
  have hc := coherentAction_le_loopAction U
  have hq := quarticEnergy_nonneg U
  change 1/4*quarticEnergy U+1/16*covariantCurvatureEnergy U≤_ at hd
  linarith only [hp,hd,hc,hq]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability
