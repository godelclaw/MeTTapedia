import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRegional
import Mettapedia.QuantumTheory.YangMills.WilsonKineticReference

/-!
# Local birth estimates for rooted Wilson noise

A selected set of gauge-fixed fine links relative to the supplied retained
field is controlled by local fine curvature and the actual normalized-kernel
mismatch. The source estimate is re-derived from a source of the current fine
law. Its original Wilson instance is unconditioned. No fixed-retained or
fixed-exterior estimate, generated-law induction, or regional partition
normalization is inferred.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open Finset MeasureTheory
open scoped Classical Quaternion Topology InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonRootNoiseBirth
open StrongCouplingCrossing WilsonDyadicGeometry MaxwellAveragedBlock WilsonBlockGauge WilsonMaxwellBlock
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration
open SU2WilsonAveragedPaths SU2WilsonAveragedClassical SU2WilsonAveragedEntropy SU2WilsonAveragedCurvature
open SU2WilsonAveragedBlock SU2WilsonAveragedFiniteEnergy CompactTransferGap
open SU2WilsonAveragedRooted SU2WilsonAveragedRegional WilsonBlockElimination
open Mettapedia.ProbabilityTheory.FiniteWitnesses

/-- The coarse cell and direction containing a fine link. -/
def coarseLink {n : ℕ} (e : Link 4 (doubleIndex n)) : Link 4 n :=
  (lowerSite e.1,e.2)

/-- The actual gauge-fixed group displacement, with its ordered retained lift. -/
def noise {n : ℕ} (V : Field n) (U : Field (doubleIndex n))
    (e : Link 4 (doubleIndex n)) : SU2 :=
  gaugeFix U e*(referenceLift V e)⁻¹

def noiseEnergy {n : ℕ} (V : Field n) (U : Field (doubleIndex n))
    (e : Link 4 (doubleIndex n)) : ℝ := potential (noise V U e)

lemma noiseEnergy_nonneg {n : ℕ} (V : Field n) (U : Field (doubleIndex n))
    (e : Link 4 (doubleIndex n)) : 0≤noiseEnergy V U e := (potential_bounds _).1

@[fun_prop] lemma continuous_noiseEnergy {n : ℕ} (e : Link 4 (doubleIndex n)) :
    Continuous (fun p : Field n × Field (doubleIndex n)=>noiseEnergy p.1 p.2 e) := by
  have hg : Continuous (fun U : Field (doubleIndex n) => gaugeFix U e) :=
    (continuous_apply e).comp continuous_gaugeFix
  have hr : Continuous (fun V : Field n => referenceLift V e) := by
    unfold referenceLift
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  have h : Continuous (fun p : Field n × Field (doubleIndex n) => noise p.1 p.2 e) :=
    (hg.comp continuous_snd).mul (hr.comp continuous_fst).inv
  have hcomp := SU2WilsonBlockIntegration.potential.continuous.comp h
  exact hcomp

lemma coarseLink_fiber_le {n : ℕ} (l : Link 4 n) :
    Fintype.card {e : Link 4 (doubleIndex n) // coarseLink e=l}≤16 := by
  let f (e : {e : Link 4 (doubleIndex n) // coarseLink e=l}) :
      WilsonMaxwellBlock.Cell.Corner := parity e.val.1
  have hf : Function.Injective f := by
    intro a b h
    have hbase : lowerSite a.val.1=lowerSite b.val.1 :=
      (congrArg Prod.fst a.property).trans (congrArg Prod.fst b.property).symm
    have hdir : a.val.2=b.val.2 :=
      (congrArg Prod.snd a.property).trans (congrArg Prod.snd b.property).symm
    apply Subtype.ext
    apply Prod.ext
    · calc
        a.val.1 = embed (lowerSite a.val.1) (WilsonMaxwellBlock.Cell.corner (parity a.val.1)) :=
          (embed_lowerSite_parity _).symm
        _ = embed (lowerSite b.val.1) (WilsonMaxwellBlock.Cell.corner (parity b.val.1)) := by
          rw [hbase,show parity a.val.1=parity b.val.1 from h]
        _ = b.val.1 := embed_lowerSite_parity _
    · exact hdir
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hf

lemma sum_coarseLink_le {n : ℕ} (S : Finset (Link 4 (doubleIndex n)))
    (f : Link 4 n→ℝ) (hf : ∀l,0≤f l) :
    (∑e∈S,f (coarseLink e))≤16*∑l∈S.image coarseLink,f l := by
  have h:=sum_neighborhoods_le_incidence (fun e : Link 4 (doubleIndex n)=>{coarseLink e})
    f hf (D:=16) (fun l=>by simpa only [Finset.mem_singleton,eq_comm] using coarseLink_fiber_le l) S
  have he : S.biUnion (fun e=>{coarseLink e})=S.image coarseLink := by
    ext l
    simp [eq_comm]
  simpa only [Finset.sum_singleton,he,Nat.cast_ofNat] using h

/-- This comparison holds on the entire group space, including zero path means. -/
lemma noiseEnergy_local_le {n : ℕ} (V : Field n) (U : Field (doubleIndex n))
    (e : Link 4 (doubleIndex n)) :
    noiseEnergy V U e≤128*∑p∈linkNeighborhood e,
      potential (holonomy (fun i=>U (linkAt p i)))+
        6*meanDefect U (coarseLink e)+4*softGap V U (coarseLink e) := by
  have h:=seminorm_triangle length (gaugeFix U e) (referenceLift (blockField U) e) (referenceLift V e)
  have hsq:=(sq_le_sq₀ (apply_nonneg length _)
    (add_nonneg (apply_nonneg length _) (apply_nonneg length _))).mpr h
  have hcross:=sq_nonneg (length (gaugeFix U e*(referenceLift (blockField U) e)⁻¹)-
    length (referenceLift (blockField U) e*(referenceLift V e)⁻¹))
  simp only [length_sq_potential] at hsq hcross
  have hp : noiseEnergy V U e≤2*(relativeLink U e+
      potential (referenceLift (blockField U) e*(referenceLift V e)⁻¹)) := by
    have hab:=length_sq_potential (gaugeFix U e*(referenceLift (blockField U) e)⁻¹)
    have hbc:=length_sq_potential (referenceLift (blockField U) e*(referenceLift V e)⁻¹)
    change potential (gaugeFix U e*(referenceLift V e)⁻¹)≤_
    change _≤2*(potential (gaugeFix U e*(referenceLift (blockField U) e)⁻¹)+_)
    nlinarith only [hsq,hcross,hab,hbc]
  have hr : potential (referenceLift (blockField U) e*(referenceLift V e)⁻¹)≤
      potential (blockField U (coarseLink e)*(V (coarseLink e))⁻¹) := by
    unfold referenceLift
    split_ifs
    · rfl
    · simpa only [inv_one,mul_one,(potential_zero_iff (1:SU2)).mpr rfl] using
        (potential_bounds (blockField U (coarseLink e)*(V (coarseLink e))⁻¹)).1
  have hf:=relativeLink_local_curvature_le U e
  have hc:=coarsePotential_le_defect_softGap U V (coarseLink e)
  nlinarith only [hp,hr,hf,hc]

/-- A bounded physical stencil for the selected rooted links. -/
def curvatureSupport {n : ℕ} (S : Finset (Link 4 (doubleIndex n))) :
    Finset (Plaquette 4 (doubleIndex n)) :=
  S.biUnion linkNeighborhood ∪ (S.image coarseLink).biUnion meanCurvatureNeighborhood

lemma curvatureSupport_card_le {n : ℕ} (S : Finset (Link 4 (doubleIndex n))) :
    (curvatureSupport S).card≤264*S.card := by
  have ha : (S.biUnion linkNeighborhood).card≤8*S.card := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (fun e _=>card_linkNeighborhood_le e)).trans_eq
    simp [Nat.mul_comm]
  have hb:=card_meanCurvatureUnion_le (S.image coarseLink)
  have hc:=Finset.card_image_le (s:=S) (f:=coarseLink)
  exact (Finset.card_union_le _ _).trans (by omega)

/-- A simultaneous local reconstruction bound, with all witness overlap paid. -/
theorem noiseEnergy_set_le {n : ℕ} (V : Field n) (U : Field (doubleIndex n))
    (S : Finset (Link 4 (doubleIndex n))) :
    (∑e∈S,noiseEnergy V U e)≤
      25231360*∑p∈curvatureSupport S,potential (holonomy (fun i=>U (linkAt p i)))+
        64*∑l∈S.image coarseLink,softGap V U l := by
  let f (p : Plaquette 4 (doubleIndex n)) := potential (holonomy (fun i=>U (linkAt p i)))
  have hf (p) : 0≤f p := (potential_bounds _).1
  have ha:=sum_neighborhoods_le_incidence linkNeighborhood f hf neighborhood_incidence_le S
  norm_num only [Nat.cast_ofNat] at ha
  have hb:=sum_coarseLink_le S (meanDefect U) (meanDefect_nonneg U)
  have hc:=meanDefect_set_curvature_le U (S.image coarseLink)
  have hd:=sum_coarseLink_le S (softGap V U) (softGap_nonneg V U)
  have he:=sum_le_sum (fun e (_ : e∈S)=>noiseEnergy_local_le V U e)
  simp only [sum_add_distrib,←mul_sum] at he
  have ha' : (∑p∈S.biUnion linkNeighborhood,f p)≤∑p∈curvatureSupport S,f p :=
    sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left) (fun p _ _=>hf p)
  have hb' : (∑p∈(S.image coarseLink).biUnion meanCurvatureNeighborhood,f p)≤
      ∑p∈curvatureSupport S,f p :=
    sum_le_sum_of_subset_of_nonneg (Finset.subset_union_right) (fun p _ _=>hf p)
  change _≤25231360*(∑p∈curvatureSupport S,f p)+_
  dsimp only [f] at ha ha' hb'
  nlinarith only [ha,hb,hc,hd,he,ha',hb']

/-- At a free rooted link this is exactly its independent Haar coordinate. -/
lemma noise_rootLink (n : ℕ) (V : Field n) (u : RootConfig n) (i : RootIndex n) :
    noise V (rootedSection n V u) (rootLink n i)=u i := by
  unfold noise
  rw [show gaugeFix (rootedSection n V u)=rootedSection n V u from
    SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField n _ _]
  rw [←rootedSection_one n V]
  cases i with
  | inl l=>
    simp only [rootLink,rootedSection,blockIndexEquiv_second,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_second,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first,Pi.one_apply,inv_one,one_mul,Pi.mul_apply]
    group
  | inr j=>
    simp only [rootLink,rootedSection,blockIndexEquiv_unused,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_unused,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_cotree n (1,1) _ j.val j.property,
      Pi.one_apply,Pi.mul_apply]
    group

lemma noiseEnergy_rootLink (n : ℕ) (V : Field n) (u : RootConfig n) (i : RootIndex n) :
    noiseEnergy V (rootedSection n V u) (rootLink n i)=potential (u i) := by
  rw [noiseEnergy,noise_rootLink]

/-- A fixed one-step rate from a source of the current fine law. -/
def sourceRate (ρ : ℝ) : ℝ := min (ρ/25231360) (1/32)

lemma sourceRate_pos {ρ : ℝ} (hρ : 0<ρ) : 0<sourceRate ρ := by
  unfold sourceRate
  positivity

lemma sourceRate_curvature_le (ρ : ℝ) : sourceRate ρ*25231360≤ρ := by
  have h:=min_le_left (ρ/25231360) (1/32:ℝ)
  change sourceRate ρ≤ρ/25231360 at h
  linarith only [h]

lemma sourceRate_kernel_le (ρ : ℝ) : 16*sourceRate ρ≤1/2 := by
  have h:=min_le_right (ρ/25231360) (1/32:ℝ)
  change sourceRate ρ≤1/32 at h
  linarith only [h]

/-- Exact one-step reconstruction with any nonnegative current fine-field
insertion. Its integral and both probability normalizers are retained. -/
theorem weighted_noise_source_le (n : ℕ) {ρ β s : ℝ}
    (hρ : 0<ρ) (hβ : 0<β) (hs : 4*β≤s)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀U,0<W U)
    (S : Finset (Link 4 (doubleIndex n)))
    (A : C(Field (doubleIndex n),ℝ)) (hA : ∀U,0≤A U) :
    (∫p,Real.exp (sourceRate ρ*β*∑e∈S,noiseEnergy p.1 p.2 e)*A p.2 ∂jointLaw n s W)≤
      Real.exp (256*sourceRate ρ*(S.image coarseLink).card)*
        (∫U,Real.exp (ρ*β*∑p∈curvatureSupport S,potential (holonomy (fun i=>U (linkAt p i))))*
          A U ∂fineLaw n W) := by
  let r:=sourceRate ρ
  have hr : 0≤r := (sourceRate_pos hρ).le
  let P:=S.image coarseLink
  let T:=curvatureSupport S
  let G : C(Field (doubleIndex n),ℝ):=
    ⟨fun U=>Real.exp (ρ*β*∑p∈T,potential (holonomy (fun i=>U (linkAt p i))))*A U,by
      simp_rw [←SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
      fun_prop⟩
  let μ:=jointLaw n s W
  let : IsProbabilityMeasure μ:=jointLaw_probability n s W hW
  have hp (p : Field n × Field (doubleIndex n)) :
      r*β*(∑e∈S,noiseEnergy p.1 p.2 e)≤
        (16*r)*s*(∑l∈P,softGap p.1 p.2 l)+
          ρ*β*(∑q∈T,potential (holonomy (fun i=>p.2 (linkAt q i)))) := by
    have h:=mul_le_mul_of_nonneg_left (noiseEnergy_set_le p.1 p.2 S) (mul_nonneg hr hβ.le)
    have hcurv : 0≤∑q∈T,potential (holonomy (fun i=>p.2 (linkAt q i))) :=
      sum_nonneg (fun q _=>(potential_bounds _).1)
    have hc:=mul_le_mul_of_nonneg_right (sourceRate_curvature_le ρ)
      (mul_nonneg hβ.le hcurv)
    have hsoft : 0≤∑l∈P,softGap p.1 p.2 l :=
      sum_nonneg (fun l _=>softGap_nonneg p.1 p.2 l)
    have hk:=mul_le_mul_of_nonneg_left hs
      (mul_nonneg (by positivity : 0≤16*r) hsoft)
    dsimp only [r,P,T] at *
    nlinarith only [h,hc,hk]
  have hi:=integral_mono
    (f:=fun p : Field n × Field (doubleIndex n)=>Real.exp (r*β*∑e∈S,noiseEnergy p.1 p.2 e)*A p.2)
    (g:=fun p : Field n × Field (doubleIndex n)=>Real.exp
      ((16*r)*s*(∑l∈P,softGap p.1 p.2 l)+ρ*β*∑q∈T,potential (holonomy (fun i=>p.2 (linkAt q i))))*A p.2)
    (μ:=μ)
    (IntegralKernel.integrable_continuous_fun _ (by fun_prop))
    (IntegralKernel.integrable_continuous_fun _ (by
      unfold softGap
      simp_rw [←SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
      fun_prop))
    (fun p=>mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hp p)) (hA p.2))
  have hk:=jointLaw_weighted_mismatch_source_le n (s:=s) (by linarith only [hs,hβ])
    W hW G (fun U=>mul_nonneg (Real.exp_pos _).le (hA U))
    (fun l=>if l∈P then 16*r else 0)
    (fun l=>by split_ifs <;> positivity)
    (fun l=>by split_ifs; exact sourceRate_kernel_le ρ; norm_num)
  have he (p : Field n × Field (doubleIndex n)) :
      s*(∑l : Link 4 n,(if l∈P then 16*r else 0)*softGap p.1 p.2 l)=
        (16*r)*s*(∑l∈P,softGap p.1 p.2 l) := by
    simp only [ite_mul,zero_mul,sum_ite_mem_eq]
    rw [←mul_sum]
    ring
  have he0 : (∑l : Link 4 n,if l∈P then 16*r else 0)=16*r*P.card := by
    simp only [sum_ite_mem_eq,sum_const,nsmul_eq_mul]
    ring
  simp_rw [he] at hk
  rw [he0] at hk
  simp only [G,ContinuousMap.coe_mk,←mul_assoc,←Real.exp_add] at hk
  apply hi.trans (hk.trans_eq ?_)
  congr 2
  ring

/-- This estimate uses the source of the current law once. Its constants
precede volume, coupling, selected links and both fields. In particular it
is not an iterated propagation rule for the source rate. -/
theorem current_noise_source_le (n : ℕ) {ρ H β s : ℝ}
    (hρ : 0<ρ) (hH : 0≤H) (hβ : 0<β) (hs : 4*β≤s)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀U,0<W U)
    (hsource : ∀T : Finset (Plaquette 4 (doubleIndex n)),
      (∫U,Real.exp (ρ*β*∑p∈T,potential (holonomy (fun i=>U (linkAt p i))))
        ∂fineLaw n W)≤Real.exp (H*T.card))
    (S : Finset (Link 4 (doubleIndex n))) :
    (∫p,Real.exp (sourceRate ρ*β*∑e∈S,noiseEnergy p.1 p.2 e) ∂jointLaw n s W)≤
      Real.exp ((264*H+256*sourceRate ρ)*S.card) := by
  have h:=weighted_noise_source_le n hρ hβ hs W hW S 1 (fun _=>by simp)
  simp only [ContinuousMap.one_apply,mul_one] at h
  apply h.trans ((mul_le_mul_of_nonneg_left (hsource (curvatureSupport S)) (Real.exp_pos _).le).trans ?_)
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hT : ((curvatureSupport S).card:ℝ)≤264*S.card := by
    exact_mod_cast curvatureSupport_card_le S
  have hP : ((S.image coarseLink).card:ℝ)≤S.card := by
    exact_mod_cast Finset.card_image_le (s:=S) (f:=coarseLink)
  nlinarith only [mul_le_mul_of_nonneg_left hT hH,
    mul_le_mul_of_nonneg_left hP (sourceRate_pos hρ).le]

/-- The actual Wilson starting law satisfies the current-law premise. No
regular-chart event, flat retained field, or quiet exterior is assumed. -/
theorem wilson_noise_source_le (n : ℕ) {β s : ℝ} (hβ : 0<β) (hs : 4*β≤s)
    (S : Finset (Link 4 (doubleIndex n))) :
    (∫p,Real.exp (sourceRate SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale*β*
      ∑e∈S,noiseEnergy p.1 p.2 e) ∂jointLaw n s (wilsonDensity n β))≤
      Real.exp ((264*SU2WilsonAssembly.Periodic.partitionCost+
        256*sourceRate SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale)*S.card) := by
  apply current_noise_source_le n
    (by norm_num [SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.thermalSourceScale])
    SU2WilsonAssembly.Periodic.partitionCost_pos.le hβ hs
    (wilsonDensity n β) (wilsonDensity_pos n β)
  intro T
  have he : (∫U,Real.exp (SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale*β*
      (∑p∈T,SU2WilsonAssembly.ScaleTwo.plaquetteAction p U))
        ∂fineLaw n (wilsonDensity n β))≤
      Real.exp ((T.card:ℝ)*SU2WilsonAssembly.Periodic.partitionCost) :=
    SU2WilsonAssembly.ScaleTwo.FullSource.plaquette_set_source_le n hβ T
  simpa only [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply,mul_comm] using he

/-- A current selected positive-reference source pays rooted noise while
retaining another selected reference source. The depth index appears only
in the actual reference energy, never in the constants. -/
theorem current_reference_marked_noise_source_le (n j : ℕ) {σ H β s t : ℝ}
    (hσ : 0<σ) (hH : 0≤H) (hβ : 0<β) (hs : 4*β≤s)
    (htσ : t≤σ/2)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀U,0<W U)
    (hsource : ∀T : Finset (Plaquette 4 (doubleIndex n)),
      (∫U,Real.exp (σ*β*WilsonKineticReference.energy j T U) ∂fineLaw n W)≤
        Real.exp (H*T.card))
    (S : Finset (Link 4 (doubleIndex n))) (Q : Finset (Plaquette 4 (doubleIndex n))) :
    (∫p,Real.exp (sourceRate (σ*WilsonKineticReference.wilsonReserve/2)*β*
      (∑e∈S,noiseEnergy p.1 p.2 e)+t*β*WilsonKineticReference.energy j Q p.2)
        ∂jointLaw n s W)≤
      Real.exp ((264*H+256*sourceRate (σ*WilsonKineticReference.wilsonReserve/2))*S.card+
        H*Q.card) := by
  let ρ:=σ*WilsonKineticReference.wilsonReserve/2
  have hρ : 0<ρ := by dsimp only [ρ]; positivity [WilsonKineticReference.wilsonReserve_pos]
  let A : C(Field (doubleIndex n),ℝ):=
    ⟨fun U=>Real.exp (t*β*WilsonKineticReference.energy j Q U),by fun_prop⟩
  let T:=curvatureSupport S
  let μ:=fineLaw n W
  let : IsProbabilityMeasure μ:=isProbabilityMeasure_normalizedLaw volume W hW
  have hp (U : Field (doubleIndex n)) :
      ρ*β*(∑p∈T,potential (holonomy (fun i=>U (linkAt p i))))+
          t*β*WilsonKineticReference.energy j Q U≤
        σ*β*WilsonKineticReference.energy j (T∪Q) U := by
    have hT : WilsonKineticReference.energy j T U≤WilsonKineticReference.energy j (T∪Q) U :=
      sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun p _ _=>WilsonKineticReference.energyTerm_nonneg j U p)
    have hQ : WilsonKineticReference.energy j Q U≤WilsonKineticReference.energy j (T∪Q) U :=
      sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
        (fun p _ _=>WilsonKineticReference.energyTerm_nonneg j U p)
    have hc:=WilsonKineticReference.energy_lower j T U
    have hc':=mul_le_mul_of_nonneg_left (hc.trans hT)
      (by positivity : 0≤σ*β/2)
    have ht':=mul_le_mul_of_nonneg_right htσ
      (mul_nonneg hβ.le (WilsonKineticReference.energy_nonneg j Q U))
    have hq':=mul_le_mul_of_nonneg_left hQ (by positivity : 0≤σ*β/2)
    dsimp only [ρ]
    nlinarith only [hc',ht',hq']
  have hi:=integral_mono
    (f:=fun U : Field (doubleIndex n)=>Real.exp (ρ*β*
      ∑p∈T,potential (holonomy (fun i=>U (linkAt p i))))*A U)
    (g:=fun U : Field (doubleIndex n)=>Real.exp (σ*β*WilsonKineticReference.energy j (T∪Q) U))
    (μ:=μ)
    (IntegralKernel.integrable_continuous_fun _ (by
      simp_rw [←SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]; fun_prop))
    (IntegralKernel.integrable_continuous_fun _ (by fun_prop))
    (fun U=>by simpa only [A,ContinuousMap.coe_mk,←Real.exp_add] using Real.exp_le_exp.mpr (hp U))
  simp only [A,ContinuousMap.coe_mk,←Real.exp_add] at hi
  have hh:=weighted_noise_source_le n hρ hβ hs W hW S A (fun U=>(Real.exp_pos _).le)
  simp only [A,ContinuousMap.coe_mk,←Real.exp_add] at hh
  apply hh.trans ((mul_le_mul_of_nonneg_left (hi.trans (hsource (T∪Q))) (Real.exp_pos _).le).trans ?_)
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hcard : ((T∪Q).card:ℝ)≤264*S.card+Q.card := by
    have h:=Finset.card_union_le T Q
    have h':=curvatureSupport_card_le S
    dsimp only [T] at h
    exact_mod_cast (show (curvatureSupport S∪Q).card≤264*S.card+Q.card by omega)
  have hparent : ((S.image coarseLink).card:ℝ)≤S.card := by
    exact_mod_cast Finset.card_image_le (s:=S) (f:=coarseLink)
  nlinarith only [mul_le_mul_of_nonneg_left hcard hH,
    mul_le_mul_of_nonneg_left hparent (sourceRate_pos hρ).le]

/-- Source-weighted bad patterns at birth under the actual joint law.
This is the full numerator, not a fixed-retained regional activity and not
a comparison with an omitted reference partition function. -/
theorem current_reference_marked_bad_pattern_le (n j : ℕ) {σ H β s t δ : ℝ}
    (hσ : 0<σ) (hH : 0≤H) (hβ : 0<β) (hs : 4*β≤s) (htσ : t≤σ/2)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀U,0<W U)
    (hsource : ∀T : Finset (Plaquette 4 (doubleIndex n)),
      (∫U,Real.exp (σ*β*WilsonKineticReference.energy j T U) ∂fineLaw n W)≤
        Real.exp (H*T.card))
    (S : Finset (Link 4 (doubleIndex n))) (Q : Finset (Plaquette 4 (doubleIndex n))) :
    (∫p in {p | ∀e∈S,δ≤noiseEnergy p.1 p.2 e},
      Real.exp (t*β*WilsonKineticReference.energy j Q p.2) ∂jointLaw n s W)≤
      Real.exp ((264*H+256*sourceRate (σ*WilsonKineticReference.wilsonReserve/2)-
        sourceRate (σ*WilsonKineticReference.wilsonReserve/2)*β*δ)*S.card+H*Q.card) := by
  let μ:=jointLaw n s W
  let : IsProbabilityMeasure μ:=jointLaw_probability n s W hW
  let r:=sourceRate (σ*WilsonKineticReference.wilsonReserve/2)
  have hr : 0≤r := (sourceRate_pos (by positivity [WilsonKineticReference.wilsonReserve_pos])).le
  let B : Set (Field n × Field (doubleIndex n)):=
    {p | ∀e∈S,δ≤noiseEnergy p.1 p.2 e}
  have hB : MeasurableSet B := by
    have hh:=S.measurableSet_biInter (f:=fun e=>
      {p : Field n × Field (doubleIndex n) | δ≤noiseEnergy p.1 p.2 e})
      (fun e _=>measurableSet_le measurable_const (continuous_noiseEnergy e).measurable)
    have he : B=⋂e∈S,{p : Field n × Field (doubleIndex n) | δ≤noiseEnergy p.1 p.2 e} := by
      ext p
      simp only [B,Set.mem_iInter,Set.mem_ofPred_eq]
    rw [he]
    exact hh
  let Y (p : Field n × Field (doubleIndex n)):=
    Real.exp (r*β*(∑e∈S,noiseEnergy p.1 p.2 e)+t*β*WilsonKineticReference.energy j Q p.2)
  have hY : Integrable Y μ:=IntegralKernel.integrable_continuous_fun _ (by unfold Y; fun_prop)
  have hA : Integrable (fun p : Field n × Field (doubleIndex n)=>
      Real.exp (t*β*WilsonKineticReference.energy j Q p.2)) μ :=
    IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have hp (p : Field n × Field (doubleIndex n)) (hp : p∈B) :
      Real.exp (t*β*WilsonKineticReference.energy j Q p.2)≤
        Real.exp (-r*β*δ*S.card)*Y p := by
    have hx:=sum_le_sum hp
    have hx' : δ*S.card≤∑e∈S,noiseEnergy p.1 p.2 e := by
      simpa only [sum_const,nsmul_eq_mul,mul_comm] using hx
    dsimp only [Y]
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hx' (mul_nonneg hr hβ.le)]
  have hi:=setIntegral_mono_on hA.integrableOn
    ((hY.const_mul (Real.exp (-r*β*δ*S.card))).integrableOn) hB hp
  rw [integral_const_mul] at hi
  have hj:=mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (s:=B) hY (ae_of_all _ (fun _=>(Real.exp_pos _).le)))
    (Real.exp_pos (-r*β*δ*S.card)).le
  have hm:=current_reference_marked_noise_source_le n j hσ hH hβ hs htσ W hW hsource S Q
  have hk:=mul_le_mul_of_nonneg_left hm (Real.exp_pos (-r*β*δ*S.card)).le
  apply hi.trans (hj.trans (hk.trans_eq ?_))
  rw [←Real.exp_add]
  congr 1
  dsimp only [r]
  ring

/-- A selected source bound gives an unconditioned simultaneous noise tail. -/
theorem bad_pattern_le_of_source (n : ℕ) {r H β s δ : ℝ}
    (hr : 0<r) (hβ : 0<β)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀U,0<W U)
    (S : Finset (Link 4 (doubleIndex n)))
    (hsource : (∫p,Real.exp (r*β*∑e∈S,noiseEnergy p.1 p.2 e) ∂jointLaw n s W)≤
      Real.exp (H*S.card)) :
    (jointLaw n s W).real {p | ∀e∈S,δ≤noiseEnergy p.1 p.2 e}≤
      Real.exp ((H-r*β*δ)*S.card) := by
  let μ:=jointLaw n s W
  let : IsProbabilityMeasure μ:=jointLaw_probability n s W hW
  let X : Field n × Field (doubleIndex n)→ℝ:=fun p=>∑e∈S,noiseEnergy p.1 p.2 e
  have hi : Integrable (fun p=>Real.exp ((r*β)*X p)) μ:=
    IntegralKernel.integrable_continuous_fun _ (by unfold X; fun_prop)
  have hc:=_root_.ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ:=μ) (X:=X)
    (t:=r*β) (δ*S.card) (mul_pos hr hβ).le hi
  have hm : _root_.ProbabilityTheory.mgf X μ (r*β)≤Real.exp (H*S.card) := hsource
  have hsub : {p : Field n × Field (doubleIndex n) | ∀e∈S,δ≤noiseEnergy p.1 p.2 e}⊆
      {p | δ*S.card≤X p} := by
    intro p hp
    change δ*S.card≤∑e∈S,noiseEnergy p.1 p.2 e
    have h:=sum_le_sum hp
    simpa only [sum_const,nsmul_eq_mul,mul_comm] using h
  apply (measureReal_mono (μ:=μ) hsub).trans
  apply (hc.trans (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)).trans_eq
  rw [←Real.exp_add]
  congr 1
  ring

/-- An actual starting-Wilson bad-pattern estimate, without a chart or
fixed-retained hypothesis. The implementing block remains the full-cell kernel. -/
theorem wilson_bad_noise_pattern_le (n : ℕ) {β s : ℝ} (hβ : 0<β) (hs : 4*β≤s)
    (S : Finset (Link 4 (doubleIndex n))) (δ : ℝ) :
    (jointLaw n s (wilsonDensity n β)).real {p | ∀e∈S,δ≤noiseEnergy p.1 p.2 e}≤
      Real.exp ((264*SU2WilsonAssembly.Periodic.partitionCost+
        256*sourceRate SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale-
        sourceRate SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale*β*δ)*S.card) := by
  exact bad_pattern_le_of_source n (sourceRate_pos (by
    norm_num [SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.thermalSourceScale]))
    hβ (wilsonDensity n β) (wilsonDensity_pos n β) S (wilson_noise_source_le n hβ hs S)

lemma initial_sourceRate_eq : sourceRate SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale=
    (1/206695301120:ℝ) := by
  norm_num [sourceRate,SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale,
    SU2WilsonAssembly.ScaleTwo.TreeGauge.thermalSourceScale]

/-- The selected physical links can be the actual independent rooted
coordinates; their injection introduces no volume or multiplicity loss. -/
theorem wilson_root_source_le (n : ℕ) {β s : ℝ} (hβ : 0<β) (hs : 4*β≤s)
    (S : Finset (RootIndex n)) :
    (∫p,Real.exp ((1/206695301120:ℝ)*β*
      ∑i∈S,potential (noise p.1 p.2 (rootLink n i))) ∂jointLaw n s (wilsonDensity n β))≤
      Real.exp ((264*SU2WilsonAssembly.Periodic.partitionCost+
        256/206695301120)*S.card) := by
  have h:=wilson_noise_source_le n hβ hs (S.image (rootLink n))
  simp_rw [Finset.sum_image (rootLink_injective n).injOn] at h
  rw [Finset.card_image_of_injective S (rootLink_injective n),initial_sourceRate_eq] at h
  simpa only [noiseEnergy,mul_one_div] using h

/-- The actual first-step root pattern has a fixed thermal birth cost.
The amplitude and all constants precede the spatial volume. -/
theorem wilson_thermal_bad_root_pattern_le (n : ℕ) {β s : ℝ}
    (hβ : 0<β) (hs : 4*β≤s) (S : Finset (RootIndex n)) (p : ℝ) :
    (jointLaw n s (wilsonDensity n β)).real
      {z | ∀i∈S,p^2≤β*potential (noise z.1 z.2 (rootLink n i))}≤
      Real.exp ((264*SU2WilsonAssembly.Periodic.partitionCost+
        256/206695301120-p^2/206695301120)*S.card) := by
  have h:=wilson_bad_noise_pattern_le n hβ hs (S.image (rootLink n)) (p^2/β)
  have he : {z : Field n × Field (doubleIndex n) |
        ∀e∈S.image (rootLink n),p^2/β≤noiseEnergy z.1 z.2 e}=
      {z | ∀i∈S,p^2≤β*potential (noise z.1 z.2 (rootLink n i))} := by
    ext z
    simp only [Finset.forall_mem_image,noiseEnergy,div_le_iff₀ hβ,mul_comm β]
  rw [he,Finset.card_image_of_injective S (rootLink_injective n),initial_sourceRate_eq] at h
  apply h.trans_eq
  congr 2
  field_simp

/-- An explicit positive thermal threshold for the actual starting law. -/
def birthThreshold : ℝ :=
  Real.sqrt (528*206695301120*SU2WilsonAssembly.Periodic.partitionCost+512)

lemma birthThreshold_pos : 0<birthThreshold := by
  unfold birthThreshold
  positivity [SU2WilsonAssembly.Periodic.partitionCost_pos]

/-- Above this fixed threshold the birth cost is strictly negative per
selected independent root. No volume, retained-background or depth constant
is chosen after the volume quantifier. -/
theorem wilson_thermal_birth_le (n : ℕ) {β s p : ℝ} (hβ : 0<β) (hs : 4*β≤s)
    (hp : birthThreshold≤p) (S : Finset (RootIndex n)) :
    (jointLaw n s (wilsonDensity n β)).real
      {z | ∀i∈S,p^2≤β*potential (noise z.1 z.2 (rootLink n i))}≤
      Real.exp (-(p^2/413390602240)*S.card) := by
  apply (wilson_thermal_bad_root_pattern_le n hβ hs S p).trans
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg S.card)
  have hp0 : 0≤p := birthThreshold_pos.le.trans hp
  have hsq:=(sq_le_sq₀ birthThreshold_pos.le hp0).mpr hp
  have he : birthThreshold^2=528*206695301120*SU2WilsonAssembly.Periodic.partitionCost+512 :=
    Real.sq_sqrt (by positivity [SU2WilsonAssembly.Periodic.partitionCost_pos])
  rw [he] at hsq
  nlinarith only [hsq]

/-- The full group chart complement has positive potential. In particular
this does not discard the exceptional logarithm point by an almost-everywhere
convention. -/
lemma chart_complement_potential_lower {r : ℝ} (hr : 0<r) (hr1 : r≤1)
    (u : SU2) (hu : u∉chartBall r) : r^2/8≤potential u := by
  by_contra hn
  have hp : potential u<r^2/8 := lt_of_not_ge hn
  have hr2 : r^2≤1 := by nlinarith only [hr,hr1]
  have hscalar : -1<SU2WilsonBlockIntegration.Thermal.scalar u := by
    rw [SU2WilsonBlockIntegration.Thermal.potential_eq] at hp
    nlinarith only [hp,hr2]
  have hlog:=norm_logChart_sq_le_potential u
  have hnorm : ‖logChart u‖<r := by nlinarith only [hlog,hp,hr,norm_nonneg (logChart u)]
  exact hu ⟨logChart u,by simpa only [Metric.mem_ball,dist_zero_right] using hnorm,
    expChart_logChart u hscalar⟩

/-- A full chart-complement pattern under the actual original-Wilson joint
law. The retained field is integrated with its generated marginal. -/
theorem wilson_bad_chart_pattern_le (n : ℕ) {β s r : ℝ} (hβ : 0<β) (hs : 4*β≤s)
    (hr : 0<r) (hr1 : r≤1) (S : Finset (RootIndex n)) :
    (jointLaw n s (wilsonDensity n β)).real
      {z | ∀i∈S,noise z.1 z.2 (rootLink n i)∉chartBall r}≤
      Real.exp ((264*SU2WilsonAssembly.Periodic.partitionCost+
        256/206695301120-β*r^2/1653562408960)*S.card) := by
  let : IsProbabilityMeasure (jointLaw n s (wilsonDensity n β)):=
    jointLaw_probability n s _ (wilsonDensity_pos n β)
  have h:=wilson_bad_noise_pattern_le n hβ hs (S.image (rootLink n)) (r^2/8)
  have hsub : {z : Field n × Field (doubleIndex n) |
        ∀i∈S,noise z.1 z.2 (rootLink n i)∉chartBall r}⊆
      {z | ∀e∈S.image (rootLink n),r^2/8≤noiseEnergy z.1 z.2 e} := by
    intro z hz e he
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp he
    exact chart_complement_potential_lower hr hr1 _ (hz i hi)
  apply (measureReal_mono hsub).trans (h.trans_eq ?_)
  rw [Finset.card_image_of_injective S (rootLink_injective n),initial_sourceRate_eq]
  congr 2
  ring

end Mettapedia.QuantumTheory.YangMills.WilsonRootNoiseBirth
