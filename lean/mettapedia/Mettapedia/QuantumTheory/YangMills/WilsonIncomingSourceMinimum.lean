/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonIncomingGaugeMoments
import Mettapedia.QuantumTheory.YangMills.WilsonRegionalNormalization
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLocalHistory

/-!
# Minimum shift for the incoming alignment source

The two-step mark is controlled by a bounded local set of soft gaps and
older physical plaquettes. At flat retention, an explicit trial history
pays only the selected root potentials. The sourced minimum therefore
moves by a controlled fraction of this pin cost, with the exact
field-dependent normalizers and every prior level present.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Finset MeasureTheory
open scoped Classical Quaternion Topology InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonIncomingSourceMinimum

open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates
open SU2WilsonAveragedKernel SU2WilsonAveragedPaths SU2WilsonAveragedClassical
open SU2WilsonAveragedBlock SU2WilsonAveragedRooted SU2WilsonAveragedEntropy
open SU2WilsonAveragedCurvature (softGap softGap_nonneg)
open SU2WilsonAveragedLaplace SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedHaarHistory (historyAction_one)
open SU2WilsonAveragedNormalizer (norm_defect_le_meanDefect)
open SU2WilsonAveragedStability
  (localHistoryCoercivity localHistoryCoercivity_pos historyAction_extensive_lower)
open SU2WilsonAveragedFiniteEnergy (meanCurvatureNeighborhood meanDefect_local_curvature_le)
open WilsonIncomingGaugeMoments
open WilsonKernelGaugeOrbit (fillRoots continuous_fillRoots)
open WilsonRegionalNormalization (relativeCost_upper_linear kernelCost_sum_upper)
open SU2WilsonAssembly.ScaleTwo (totalAction totalAction_nonneg totalAction_referenceLift)
open SU2WilsonBlockIntegration (potential potential_bounds)
open SU2WilsonAssembly.ScaleTwo.TreeGauge.ReflectionSource (potential_inv)

/-- The sourced deficit has a local physical energy budget on the full
configuration space, including zero path means. The plaquette sum keeps
the multiplicity with which the older paths use each neighborhood. -/
theorem neighborDeficit_le_local_action {k : ℕ} (x : Site 4 (doubleIndex k))
    (U : Field (doubleIndex k)) (X : Field (doubleIndex (doubleIndex k))) :
    neighborDeficit x U X≤(9/4:ℝ)*
      ∑l∈neighborStarLinks x,(softGap U X l+
        256*∑p∈meanCurvatureNeighborhood l,potential (holonomy (fun i=>X (linkAt p i)))) := by
  apply (neighborDeficit_le_local_linkDefect x U X).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro l _
  have h := (norm_defect_le_meanDefect X l).trans (meanDefect_local_curvature_le X l)
  unfold softGap
  linarith only [h]

lemma neighborDeficit_le_action {k : ℕ} (x : Site 4 (doubleIndex k))
    (U : Field (doubleIndex k)) (X : Field (doubleIndex (doubleIndex k))) :
    neighborDeficit x U X≤2304*totalAction (doubleIndex (doubleIndex k)) X+
      (9/4:ℝ)*softPenalty U X := by
  have hs := sum_le_sum_of_subset_of_nonneg (subset_univ (neighborStarLinks x))
    (f:=fun l=>1-pairing (U l) (mean X l))
    (fun l _ _=>sub_nonneg.mpr ((le_abs_self _).trans ((abs_pairing_le _ _).trans (norm_mean_le X l))))
  have h := (neighborDeficit_le_local_linkDefect x U X).trans
    (mul_le_mul_of_nonneg_left hs (by norm_num : 0≤(9/4:ℝ)))
  have he (l : Link 4 (doubleIndex k)) :
      1-pairing (U l) (mean X l)=(1-‖mean X l‖)+softGap U X l := by
    unfold softGap
    ring
  simp only [he,sum_add_distrib] at h
  have hm := (sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 (doubleIndex k))))=>
    norm_defect_le_meanDefect X l)).trans (sum_meanDefect_le X)
  have he' : (∑l : Link 4 (doubleIndex k),softGap U X l)=softPenalty U X := rfl
  rw [he'] at h
  linarith only [h,hm]

private def stepCost {n : ℕ} (s : ℝ) (V : Field n) (U : Field (doubleIndex n)) : ℝ :=
  ∑l : Link 4 n,relativeKernelCost s (mean U l) (V l)

@[fun_prop] private lemma continuous_stepCost (n : ℕ) (s : ℝ) :
    Continuous (fun p : Field n × Field (doubleIndex n)=>stepCost s p.1 p.2) := by
  unfold stepCost relativeKernelCost
  apply continuous_finsetSum
  intro l _
  have hp (p : Field n × Field (doubleIndex n)) : 0<rho s (mean p.2 l) (p.1 l) := rho_pos _ _ _
  have hpair : Continuous (fun p : Field n × Field (doubleIndex n) => ((s,mean p.2 l),p.1 l)) :=
    (continuous_const.prodMk ((continuous_mean l).comp continuous_snd)).prodMk
      ((continuous_apply l).comp continuous_fst)
  have hc := continuous_rho.comp hpair
  have h : Continuous (fun p : Field n × Field (doubleIndex n)=>rho s (mean p.2 l) (p.1 l)) := hc
  exact (h.log (fun p=>(hp p).ne')).neg.add continuous_const

private lemma softPenalty_le_stepCost {n : ℕ} {s : ℝ} (hs : 0≤s) (V : Field n)
    (U : Field (doubleIndex n)) : s*softPenalty V U≤stepCost s V U := by
  unfold softPenalty stepCost
  rw [mul_sum]
  exact sum_le_sum (fun l _=>relativeKernelCost_ge hs (norm_mean_le U l) (V l))

private lemma historyCost_reference_zero (n j : ℕ) {β : ℝ} (hβ : 0≤β)
    (V : Field n) (hV : totalAction n V=0) :
    historyCost n j β 4 (V,historyRootMap n j V 1)=0 := by
  let h := historyRootMap n j V 1
  have hH : historyAction n j 4 (V,h)=0 := by
    dsimp only [h]
    rw [historyAction_one,hV,mul_zero]
  have hc := historyCurvatureSum_le_historyAction (by norm_num : (0:ℝ)<4) n j (V,h)
  simp only [hH,mul_zero,Prod.snd] at hc
  have hs : 0≤4*β := by positivity
  have he := historyCost_error_global n hs j V h
  simp only [hH,mul_zero,sub_zero] at he
  exact le_antisymm (he.2.trans (mul_nonpos_of_nonneg_of_nonpos
    (globalNormalizerCoefficient_nonneg hs) hc)) he.1

private lemma sum_trial_defect {k : ℕ} (V : Field k) (u : RootConfig k) :
    (∑l : Link 4 (doubleIndex k),
      (1-pairing (rootedSection k V u l) (mean (referenceLift (referenceLift V)) l)))=
      rootedDistance V (rootedSection k V u) := by
  unfold rootedDistance
  apply sum_congr rfl
  intro l _
  have hG : gaugeFix (rootedSection k V u)=rootedSection k V u :=
    SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField _ _ _
  rw [hG,mean_referenceLift,pairing_quaternion,sub_sub_cancel]
  rw [←potential_inv (rootedSection k V u l*(referenceLift V l)⁻¹),mul_inv_rev,inv_inv]

private lemma pinned_trial_upper (k : ℕ) {β : ℝ} (hβ : 0≤β)
    (V : Field k) (S : Finset (RootIndex k)) (u : RootConfig k) :
    let U := rootedSection k V (fillRoots S u 1)
    stepCost (4*β) U (referenceLift (referenceLift V))+
      stepCost (4*β) V U≤5*β*∑i∈S,potential (u i) := by
  dsimp only
  let v := fillRoots S u 1
  let U := rootedSection k V v
  have h₁ : stepCost (4*β) U (referenceLift (referenceLift V))≤
      (4*β)*rootedDistance V U := by
    rw [←sum_trial_defect V v,mul_sum]
    exact sum_le_sum (fun l _=>relativeCost_upper_linear (by positivity)
      (norm_mean_le _ _) _)
  have h₂ : stepCost (4*β) V U≤(4*β)/4*rootedDistance V U :=
    kernelCost_sum_upper (by positivity) V U
  have h₃ : rootedDistance V U=∑i∈S,potential (u i) := by
    rw [rootedDistance_rootedSection]
    have he (i : RootIndex k) : potential (v i)=(if i∈S then potential (u i) else 0) := by
      by_cases hi : i∈S <;> simp [v,fillRoots,hi,SU2WilsonAssembly.Periodic.potential_one]
    simp_rw [he]
    let f (i : RootIndex k) := if i∈S then potential (u i) else 0
    change (∑i,f i)=_
    calc
      _ = ∑i∈S,f i := (sum_subset (subset_univ S) (fun i _ hi=>ite_eq_right hi)).symm
      _ = _ := sum_congr rfl (fun i hi=>ite_eq_left hi)
  rw [h₃] at h₁ h₂
  nlinarith only [h₁,h₂]

/-- Uniform energy coefficient of the two-step source on a history.
The argument allows any proved prior curvature constant at most one. -/
def sourceCoefficient (κ : ℝ) : ℝ := 2304/κ

private lemma sourceCoefficient_ge {κ : ℝ} (hκ : 0<κ) (hκ₁ : κ≤1) :
    2304≤sourceCoefficient κ := by
  unfold sourceCoefficient
  apply (le_div_iff₀ hκ).mpr
  linarith only [mul_le_mul_of_nonneg_left hκ₁ (by norm_num : 0≤(2304:ℝ))]

private lemma beta_neighborDeficit_le {k : ℕ} (x : Site 4 (doubleIndex k))
    {β κ B : ℝ} (hβ : 0≤β) (hκ : 0<κ) (hκ₁ : κ≤1)
    (V : Field k) (U : Field (doubleIndex k)) (X : Field (doubleIndex (doubleIndex k)))
    (hB : κ*(β*totalAction (doubleIndex (doubleIndex k)) X)≤B) :
    β*neighborDeficit x U X≤sourceCoefficient κ*
      (B+stepCost (4*β) U X+stepCost (4*β) V U) := by
  let C := sourceCoefficient κ
  have hC : 0≤C := (by norm_num : (0:ℝ)≤2304).trans (sourceCoefficient_ge hκ hκ₁)
  have hCκ : C*κ=2304 := div_mul_cancel₀ _ hκ.ne'
  have h₁ := mul_le_mul_of_nonneg_left hB hC
  rw [←mul_assoc,hCκ] at h₁
  have hin := softPenalty_le_stepCost (by positivity : 0≤4*β) U X
  have hout := (mul_nonneg (by positivity : 0≤4*β) (softPenalty_nonneg V U)).trans
    (softPenalty_le_stepCost (by positivity : 0≤4*β) V U)
  have h₂ := (mul_nonneg (by positivity : 0≤4*β) (softPenalty_nonneg U X)).trans hin
  have h₃ := mul_le_mul_of_nonneg_right
    ((by norm_num : (9:ℝ)/16≤2304).trans (sourceCoefficient_ge hκ hκ₁)) h₂
  have h₄ := mul_le_mul_of_nonneg_left (neighborDeficit_le_action x U X) hβ
  change β*neighborDeficit x U X≤C*(B+stepCost (4*β) U X+stepCost (4*β) V U)
  nlinarith only [h₁,h₂,h₃,h₄,hin,mul_nonneg hC hout]

section Minima

variable {A : Type*} [TopologicalSpace A] [CompactSpace A]
variable {k : ℕ} {S : Finset (RootIndex k)}
abbrev Complement (S : Finset (RootIndex k)) := {i : RootIndex k // i∉S}→SU2

/-- The exact two adjacent kernel costs joined to an older logarithmic
weight. The root pins constrain only the current complement. -/
def pinnedCost (β : ℝ) (V : Field k) (u : RootConfig k)
    (X : C(A,Field (doubleIndex (doubleIndex k)))) (W : C(A,ℝ))
    (p : Complement S×A) : ℝ :=
  let U := rootedSection k V (fillRoots S u p.1)
  W p.2+stepCost (4*β) U (X p.2)+stepCost (4*β) V U

omit [CompactSpace A] in
@[fun_prop] private lemma continuous_pinnedCost (β : ℝ) (V : Field k) (u : RootConfig k)
    (X : C(A,Field (doubleIndex (doubleIndex k)))) (W : C(A,ℝ)) :
    Continuous (pinnedCost (S:=S) β V u X W) := by
  unfold pinnedCost
  fun_prop

private theorem pinned_minimum_shift {β t κ : ℝ} (hβ : 0≤β) (ht : 0≤t)
    (hκ : 0<κ) (hκ₁ : κ≤1) (htC : 8*t*sourceCoefficient κ≤1/2)
    (V : Field k) (u : RootConfig k) (x : Site 4 (doubleIndex k))
    (X : C(A,Field (doubleIndex (doubleIndex k)))) (W : C(A,ℝ))
    (hW : ∀w,κ*(β*totalAction (doubleIndex (doubleIndex k)) (X w))≤W w)
    (w₀ : A) (hX₀ : X w₀=referenceLift (referenceLift V)) (hW₀ : W w₀=0) :
    let G := pinnedCost (S:=S) β V u X W
    let Gt := fun p=>G p-8*t*β*neighborDeficit x
      (rootedSection k V (fillRoots S u p.1)) (X p.2)
    ∃ p₀ pₜ, IsMinOn G Set.univ p₀ ∧ IsMinOn Gt Set.univ pₜ ∧
      0≤G p₀-Gt pₜ ∧ G p₀-Gt pₜ≤40*t*sourceCoefficient κ*β*∑i∈S,potential (u i) := by
  dsimp only
  let G := pinnedCost (S:=S) β V u X W
  let L (p : Complement S×A) := 8*t*β*neighborDeficit x
    (rootedSection k V (fillRoots S u p.1)) (X p.2)
  let Gt := fun p=>G p-L p
  have hn : (Set.univ : Set (Complement S×A)).Nonempty := ⟨(1,w₀),Set.mem_univ _⟩
  obtain ⟨p₀,_,hp₀⟩ := isCompact_univ.exists_isMinOn hn
    (continuous_pinnedCost (S:=S) β V u X W).continuousOn
  have hGt : Continuous Gt := by unfold Gt G L; fun_prop
  obtain ⟨pₜ,_,hpₜ⟩ := isCompact_univ.exists_isMinOn hn hGt.continuousOn
  refine ⟨p₀,pₜ,hp₀,hpₜ,?_,?_⟩
  · have ha : Gt pₜ≤Gt p₀ := hpₜ (Set.mem_univ p₀)
    have hl : 0≤L p₀ := by
      dsimp only [L]
      positivity [neighborDeficit_nonneg x (rootedSection k V (fillRoots S u p₀.1)) (X p₀.2)]
    change 0≤G p₀-Gt pₜ
    dsimp only [Gt] at ha
    linarith only [hl,ha]
  · let r := 8*t*sourceCoefficient κ
    have hr : 0≤r := by dsimp only [r,sourceCoefficient]; positivity
    have hl : L pₜ≤r*G pₜ := by
      have h := beta_neighborDeficit_le x hβ hκ hκ₁ V
        (rootedSection k V (fillRoots S u pₜ.1)) (X pₜ.2) (hW pₜ.2)
      have hh := mul_le_mul_of_nonneg_left h (show 0≤8*t by positivity)
      dsimp only [L,r,G,pinnedCost]
      nlinarith only [hh]
    have hb : (1-r)*G p₀≤Gt pₜ := by
      have hg : G p₀≤G pₜ := hp₀ (Set.mem_univ pₜ)
      have hh := mul_le_mul_of_nonneg_left hg (show 0≤1-r by dsimp only [r];linarith only [htC])
      dsimp only [Gt]
      nlinarith only [hh,hl]
    have htrial : G (1,w₀)≤5*β*∑i∈S,potential (u i) := by
      unfold G pinnedCost
      dsimp only
      rw [hW₀,hX₀,zero_add]
      exact pinned_trial_upper k hβ V S u
    have hh := mul_le_mul_of_nonneg_left
      ((show G p₀≤G (1,w₀) from hp₀ (Set.mem_univ _)).trans htrial) hr
    change G p₀-Gt pₜ≤40*t*sourceCoefficient κ*β*∑i∈S,potential (u i)
    dsimp only [r] at hh
    nlinarith only [hb,hh]

end Minima

/-- The actual original-Wilson two-kernel posterior, expressed relative
to the aligned constant vacuum. -/
def wilsonPinnedCost (k : ℕ) (β : ℝ) (V : Field k) (S : Finset (RootIndex k))
    (u : RootConfig k) (p : Complement S×Field (doubleIndex (doubleIndex k))) : ℝ :=
  pinnedCost β V u (ContinuousMap.id _)
    ⟨fun X=>β*totalAction (doubleIndex (doubleIndex k)) X,by fun_prop⟩ p

theorem wilsonPinnedCost_eq_log (k : ℕ) (β : ℝ) (V : Field k) (S : Finset (RootIndex k))
    (u : RootConfig k) (p : Complement S×Field (doubleIndex (doubleIndex k))) :
    let s := 4*β
    let U := rootedSection k V (fillRoots S u p.1)
    wilsonPinnedCost k β V S u p =
      -Real.log (SU2WilsonAveragedBlock.wilsonDensity (doubleIndex k) β p.2*
        density (doubleIndex k) s (U,p.2)*
        density k s (V,U))+
      ((Fintype.card (Link 4 (doubleIndex k)):ℝ)+Fintype.card (Link 4 k))*Real.log (rho s 1 1) := by
  dsimp only
  unfold wilsonPinnedCost pinnedCost stepCost
  simp only [ContinuousMap.coe_mk,ContinuousMap.id_apply,sum_relativeKernelCost_eq_log_density]
  rw [Real.log_mul (mul_pos (wilsonDensity_pos _ _ _) (density_pos _ _ _)).ne'
      (density_pos _ _ _).ne',
    Real.log_mul (wilsonDensity_pos _ _ _).ne' (density_pos _ _ _).ne',
    show Real.log (SU2WilsonAveragedBlock.wilsonDensity (doubleIndex k) β p.2)=
      -β*totalAction (doubleIndex (doubleIndex k)) p.2 from
      SU2WilsonAssembly.ScaleTwo.log_fineDensity_totalAction _ _ _]
  ring

/-- Exact finite-temperature pin payment on the original Wilson entry
fiber, with flat retention and all complementary group variables. -/
theorem wilson_pinned_minimum_shift (k : ℕ) (x : Site 4 (doubleIndex k))
    {β t : ℝ} (hβ : 0≤β) (ht : 0≤t) (ht' : t≤1/(16*2304))
    (V : Field k) (hV : totalAction k V=0) (S : Finset (RootIndex k)) (u : RootConfig k) :
    let G := wilsonPinnedCost k β V S u
    let Gt := fun p=>G p-8*t*β*neighborDeficit x
      (rootedSection k V (fillRoots S u p.1)) p.2
    ∃ a b, IsMinOn G Set.univ a ∧ IsMinOn Gt Set.univ b ∧
      0≤G a-Gt b ∧ G a-Gt b≤92160*t*β*∑i∈S,potential (u i) := by
  let w₀ := referenceLift (referenceLift V)
  have hW : β*totalAction (doubleIndex (doubleIndex k)) w₀=0 := by
    rw [show w₀=referenceLift (referenceLift V) from rfl,
      totalAction_referenceLift,totalAction_referenceLift,hV]
    ring
  have htC : 8*t*sourceCoefficient 1≤1/2 := by
    norm_num only [sourceCoefficient,div_one]
    linarith
  obtain ⟨a,b,ha,hb,hn,h⟩ := pinned_minimum_shift (S:=S) hβ ht
    (by norm_num : 0<(1:ℝ)) le_rfl htC V u x (ContinuousMap.id _)
    ⟨fun X=>β*totalAction (doubleIndex (doubleIndex k)) X,by fun_prop⟩
    (fun X=>by simp only [ContinuousMap.coe_mk,ContinuousMap.id_apply,one_mul,le_refl])
    w₀ rfl hW
  refine ⟨a,b,ha,hb,hn,?_⟩
  exact h.trans_eq (by simp only [sourceCoefficient,div_one]; ring)

/-- Curvature paid by the older history each time the source is used. -/
def historyKappa : ℝ := min 1 (localHistoryCoercivity 4)

attribute [local irreducible] SU2WilsonAveragedStability.localHistoryCoercivity

lemma historyKappa_pos : 0<historyKappa :=
  lt_min zero_lt_one (localHistoryCoercivity_pos (by norm_num))

/-- The original Wilson history with every prefix field left integrated
in the declared measure. -/
def wilsonHistoryPinnedCost (k j : ℕ) (β : ℝ) (V : Field k)
    (S : Finset (RootIndex k)) (u : RootConfig k)
    (p : Complement S×(Field (doubleIndex (doubleIndex k))×
      History (doubleIndex (doubleIndex k)) j)) : ℝ :=
  pinnedCost β V u ⟨Prod.fst,continuous_fst⟩
    (historyCost (doubleIndex (doubleIndex k)) j β 4) p


/-- The full-history cost is the logarithm of the literal joint
density up to the same field-independent aligned normalization. -/
theorem wilsonHistoryPinnedCost_eq_log (k j : ℕ) (β : ℝ) (V : Field k)
    (S : Finset (RootIndex k)) (u : RootConfig k)
    (p : Complement S×(Field (doubleIndex (doubleIndex k))×
      History (doubleIndex (doubleIndex k)) j)) :
    let n := doubleIndex (doubleIndex k)
    let s := 4*β
    let U := rootedSection k V (fillRoots S u p.1)
    let X := p.2.1
    let h := p.2.2
    wilsonHistoryPinnedCost k j β V S u p =
      -Real.log (SU2WilsonAveragedBlock.wilsonDensity (scaleIndex n j) β (finestField n j h)*
        historyKernel n s j (X,h)*density (doubleIndex k) s (U,X)*density k s (V,U))+
      ((linkCount n j:ℝ)+Fintype.card (Link 4 (doubleIndex k))+Fintype.card (Link 4 k))*
        Real.log (rho s 1 1) := by
  dsimp only
  let n := doubleIndex (doubleIndex k)
  unfold wilsonHistoryPinnedCost pinnedCost stepCost
  simp only [historyCost,ContinuousMap.coe_mk,Prod.mk.eta,sum_relativeKernelCost_eq_log_density]
  rw [Real.log_mul (mul_pos (mul_pos (SU2WilsonAveragedBlock.wilsonDensity_pos _ _ _)
      (historyKernel_pos _ _ _ _)) (density_pos _ _ _)).ne' (density_pos _ _ _).ne',
    Real.log_mul (mul_pos (SU2WilsonAveragedBlock.wilsonDensity_pos _ _ _)
      (historyKernel_pos _ _ _ _)).ne' (density_pos _ _ _).ne',
    Real.log_mul (SU2WilsonAveragedBlock.wilsonDensity_pos _ _ _).ne'
      (historyKernel_pos _ _ _ _).ne',
    show Real.log (SU2WilsonAveragedBlock.wilsonDensity (scaleIndex n j) β (finestField n j p.2.2))=
      -β*totalAction (scaleIndex n (j+1)) (finestField n j p.2.2) from
      SU2WilsonAssembly.ScaleTwo.log_fineDensity_totalAction _ _ _]
  ring

/-- Flat retained holonomies and arbitrary pins. The depth-uniform bound
uses the actual prefix costs, with an exact minimum on the stated full
history domain. -/
theorem wilson_history_pinned_minimum_shift (k j : ℕ) (x : Site 4 (doubleIndex k))
    {β t : ℝ} (hβ : 0≤β) (ht : 0≤t) (ht' : 8*t*sourceCoefficient historyKappa≤1/2)
    (V : Field k) (hV : totalAction k V=0) (S : Finset (RootIndex k)) (u : RootConfig k) :
    let G := wilsonHistoryPinnedCost k j β V S u
    let Gt := fun p=>G p-8*t*β*neighborDeficit x
      (rootedSection k V (fillRoots S u p.1)) p.2.1
    ∃ a b, IsMinOn G Set.univ a ∧ IsMinOn Gt Set.univ b ∧
      0≤G a-Gt b ∧ G a-Gt b≤40*t*sourceCoefficient historyKappa*β*∑i∈S,potential (u i) := by
  let n := doubleIndex (doubleIndex k)
  let X₀ : Field n := referenceLift (referenceLift V)
  have hX₀ : totalAction n X₀=0 := by
    dsimp only [n,X₀]
    rw [totalAction_referenceLift,totalAction_referenceLift,hV]
    ring
  have hW (p : Field n×History n j) :
      historyKappa*(β*totalAction n p.1)≤historyCost n j β 4 p := by
    have hc := historyAction_extensive_lower (by norm_num : (0:ℝ)<4) n j p
    have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (min_le_right (1:ℝ) (localHistoryCoercivity 4)) (totalAction_nonneg n p.1)) hβ
    have hd := (historyCost_bounds n hβ (by norm_num : (0:ℝ)≤4) j p.1 p.2).1
    simp only [Prod.mk.eta] at hd
    unfold historyKappa
    nlinarith only [hb,mul_le_mul_of_nonneg_left hc hβ,hd]
  exact pinned_minimum_shift (S:=S) hβ ht historyKappa_pos (min_le_left _ _) ht'
    V u x ⟨Prod.fst,continuous_fst⟩ (historyCost n j β 4) hW
    (X₀,historyRootMap n j X₀ 1) rfl (historyCost_reference_zero n j hβ X₀ hX₀)

end Mettapedia.QuantumTheory.YangMills.WilsonIncomingSourceMinimum
