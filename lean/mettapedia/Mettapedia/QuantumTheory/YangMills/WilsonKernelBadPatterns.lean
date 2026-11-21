import Mettapedia.QuantumTheory.YangMills.WilsonKernelSourceComparison

/-!
# Physical bad-pattern prices under the actual adjacent Wilson kernels

The positive action on selected cells and exact four-dimensional link incidence
turn a physical half-radius witness into relative root mass:

  relativeMass(u,w) >= theta^2*card(B)/384 - selectedAction(B,U(w))/24.

The center debit is local and is never dropped. Every nonzero physical cutoff
contact through order four has the same witnesses. Combined with the complete
winding-source envelope for the two actual normalized kernels, the bound keeps
half the displacement penalty and a bad-cell price. At the frozen width
`s=4*betaStart`, the jointly continuous core ratio obeys

  Gamma <= exp(sourceRate*beta*(2*F(U(w))-F(U_erased))
               + betaStart*selectedAction(B,U(w))/288
               - betaStart*theta^2*card(B)/4608).

The incoming physical means must have norm at least `3/4` on the varied core.
The unsourced center is chosen before source data, mask, threshold and contacts.
If its selected action is at most `theta^2*card(B)/32`, the remaining bad-cell
price is `exp(-betaStart*theta^2*card(B)/9216)`. The physical chord condition
`theta/16` suffices for that center-action budget. At `theta=p/sqrt(beta)` and
`0<beta<=betaStart`, the upper bound contains `exp(-p^2*card(B)/9216)`.
The full source-center and erasure terms remain.

The actual older/current joint-law comparison and its SAME completed-reference
partition are those of `WilsonKernelSourceComparison`. No measurable center
selector is assumed or integrated. The large-center debit, nonannular old
fields, source/reference quotient and full signed marginal reserve remain open.
The contact theorem differentiates ONLY the physical cutoff: source, kernel
and reference factors still need their separate product-rule estimates. No
normalized C4 interface bound, iterated source-rate control or RG gain follows.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
open Finset MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonKernelBadPatterns
open WilsonBlockGauge
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedBlock SU2WilsonAveragedRooted SU2WilsonAveragedRegional
open WilsonKineticWinding
open WilsonRegionalMinimum WilsonBlockElimination WilsonKernelConditionalCoercivity
open WilsonKernelSourceComparison WilsonKineticCompletion WilsonKineticReference
open WilsonRegionalSourceErasure WilsonWindingEnergyAllocation WilsonFieldPartition
open SU2WilsonAveragedHaarFrames SU2WilsonAveragedSmallFieldHessian SU2WilsonBlockIntegration

/-- Actual positive plaquette action on the selected cells. -/
def selectedAction {n : ℕ} (B : Finset (Site 4 n)) (U : Field n) : ℝ :=
  ∑p∈B ×ˢ (univ : Finset (Plane 4)),action U p

lemma selectedAction_nonneg {n : ℕ} (B : Finset (Site 4 n)) (U : Field n) :
    0≤selectedAction B U := sum_nonneg (fun _ _=>(potential_bounds _).1)

/-- Relative physical root mass, with the common right frame cancelled. -/
def relativeMass {n : ℕ} (u w : RootConfig n) : ℝ :=
  ∑i,potential (u i*(w i)⁻¹)

lemma relativeMass_nonneg {n : ℕ} (u w : RootConfig n) : 0≤relativeMass u w :=
  sum_nonneg (fun _ _=>(potential_bounds _).1)

lemma rooted_displacement (n : ℕ) (V : Field n) (w u : RootConfig n) :
    displacement (rootedSection n V w) (rootedSection n V u)=relativeMass u w := by
  have he (e : Link 4 (doubleIndex n)) :
      linkMove (rootedSection n V w) (rootedSection n V u) e=
        rootedAmplitude n (fun i=>potential (u i*(w i)⁻¹)) e := by
    unfold linkMove
    rw [rootedSection_eq_extendNoise,rootedSection_eq_extendNoise]
    simp only [Pi.mul_apply]
    have hc : (extendNoise n u e*referenceLift V e)*(extendNoise n w e*referenceLift V e)⁻¹=
        extendNoise n u e*(extendNoise n w e)⁻¹ := by group
    rw [hc]
    obtain ⟨x,rfl⟩ := (blockIndexEquiv 4 n).surjective e
    rcases x with (k|k)|k
    all_goals simp only [extendNoise_index,rootedAmplitude,Equiv.symm_apply_apply]
    all_goals first | rfl | (split_ifs <;> simp [SU2WilsonAssembly.Periodic.potential_one]) |
      simp [SU2WilsonAssembly.Periodic.potential_one]
  change (∑e,linkMove (rootedSection n V w) (rootedSection n V u) e)=_
  simp_rw [he]
  exact WilsonConditionalCenter.rootedAmplitude_sum n _

/-- Exact four-dimensional plaquette incidence, including every ordered position. -/
lemma plaquetteMove_sum (n : ℕ) (W U : Field n) :
    (∑p : Plaquette 4 n,plaquetteMove W U p)=6*displacement W U := by
  have he (p : Plaquette 4 n) : plaquetteMove W U p=∑i : Fin 4,linkMove W U (linkAt p i) :=
    sum_image (fun i _ k _ h=>linkAt_injective p h)
  simp_rw [he]
  exact SU2WilsonAveragedCurvature.sum_linkAt_total _

lemma selectedAction_move {n : ℕ} (B : Finset (Site 4 n)) (W U : Field n) :
    selectedAction B U≤2*selectedAction B W+48*displacement W U := by
  have ha := sum_le_sum (s:=B ×ˢ (univ : Finset (Plane 4))) (fun p _=>plaquette_move W U p)
  simp only [sum_add_distrib,←mul_sum] at ha
  have hm : (∑p∈B ×ˢ (univ : Finset (Plane 4)),plaquetteMove W U p)≤6*displacement W U := by
    rw [←plaquetteMove_sum n W U]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _=>plaquetteMove_nonneg W U p)
  change (∑p∈B ×ˢ (univ : Finset (Plane 4)),action U p)≤_
  dsimp only [selectedAction]
  change (∑p∈B ×ˢ (univ : Finset (Plane 4)),plaquetteMove W U p)≤6*displacement W U at hm
  change (∑p∈B ×ˢ (univ : Finset (Plane 4)),action U p)≤2*(∑p∈B ×ˢ (univ : Finset (Plane 4)),action W p)+8*(∑p∈B ×ˢ (univ : Finset (Plane 4)),plaquetteMove W U p) at ha
  linarith only [ha,hm]

lemma witness_selectedAction {n : ℕ} {θ : ℝ} (hθ : 0<θ) (B : Finset (Site 4 n))
    (U : Field n) (hw : ∀x∈B,∃a : Plane 4,θ/2<‖chord (basedPlaquette U x (x,a))‖) :
    θ^2/8*B.card≤selectedAction B U := witness_energy_lower hθ B U hw

lemma badMask_witness {n : ℕ} {θ : ℝ} (hθ : 0<θ) (B : Finset (Site 4 n))
    (U : Field n) (hne : badMask θ B U≠0) :
    ∀x∈B,∃a : Plane 4,θ/2<‖chord (basedPlaquette U x (x,a))‖ := by
  intro x hx
  apply cellBad_witness hθ x U
  have hn : 1-cellGood θ x U≠0 := fun hz=>hne (prod_eq_zero hx hz)
  exact lt_of_le_of_ne (sub_nonneg.mpr (cellGood_bounds θ x U).2) (Ne.symm hn)

lemma badMask_selectedAction {n : ℕ} {θ : ℝ} (hθ : 0<θ) (B : Finset (Site 4 n))
    (U : Field n) (hne : badMask θ B U≠0) : θ^2/8*B.card≤selectedAction B U := by
  exact witness_selectedAction hθ B U (badMask_witness hθ B U hne)

/-- The center curvature debit stays local to the selected physical cells. -/
lemma witness_relativeMass {n : ℕ} {θ : ℝ} (hθ : 0<θ)
    (B : Finset (Site 4 (doubleIndex n))) (V : Field n) (w u : RootConfig n)
    (hw : ∀x∈B,∃a : Plane 4,θ/2<‖chord (basedPlaquette (rootedSection n V u) x (x,a))‖) :
    θ^2/384*B.card-selectedAction B (rootedSection n V w)/24≤relativeMass u w := by
  have ha := witness_selectedAction hθ B (rootedSection n V u) hw
  have hm := selectedAction_move B (rootedSection n V w) (rootedSection n V u)
  rw [rooted_displacement] at hm
  linarith only [ha,hm]

lemma badMask_relativeMass {n : ℕ} {θ : ℝ} (hθ : 0<θ)
    (B : Finset (Site 4 (doubleIndex n))) (V : Field n) (w u : RootConfig n)
    (hne : badMask θ B (rootedSection n V u)≠0) :
    θ^2/384*B.card-selectedAction B (rootedSection n V w)/24≤relativeMass u w := by
  exact witness_relativeMass hθ B V w u (badMask_witness hθ B _ hne)

/-- Every nonzero physical cutoff contact through order four keeps the same local debit. -/
lemma badMask_jet_relativeMass {n : ℕ} {θ : ℝ} (hθ : 0<θ)
    (B : Finset (Site 4 (doubleIndex n))) (V : Field n) (w u : RootConfig n)
    (k : ℕ) (hk : k≤4)
    (hne : iteratedFDeriv ℝ k (fun A=>badMask θ B (WilsonKineticResponse.rotate (rootedSection n V u) A)) 0≠0) :
    θ^2/384*B.card-selectedAction B (rootedSection n V w)/24≤relativeMass u w :=
  witness_relativeMass hθ B V w u (badMask_jet_witness hθ B _ k hk hne)

lemma relativeMass_eq_core {n : ℕ} (D : Finset (RootIndex n)) (ξ w u : RootConfig n)
    (hw : ∀i∉D,w i=ξ i) (hu : ∀i∉D,u i=ξ i) :
    relativeMass u w=∑i∈D,potential (u i*(w i)⁻¹) := by
  symm
  apply sum_subset (subset_univ D)
  intro i _ hi
  rw [hu i hi,hw i hi,mul_inv_cancel,SU2WilsonAssembly.Periodic.potential_one]

/-- A local center debit, a bad-cell price and half the Gaussian displacement
penalty coexist under the literal two normalized kernels. -/
theorem exists_twoKernel_witness_growth {s : ℝ} (hs : 0<s) (n : ℕ)
    (X : Field (doubleIndex (doubleIndex n))) (V : Field n) (D : Finset (RootIndex n))
    (ξ : RootConfig n) (hX : ∀i∈D,(3/4:ℝ)≤‖SU2WilsonAveragedPaths.mean X (rootLink n i)‖) :
    ∃w : RootConfig n,(∀i∉D,w i=ξ i) ∧
      ∀(j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (β t θ : ℝ)
        (B : Finset (Site 4 (doubleIndex n))),
      0≤β→4*β≤s→0≤t→t≤WilsonKineticResponse.sourceRate→0<θ→
      ∀u : RootConfig n,(∀i∉D,u i=ξ i)→
      (∀x∈B,∃a : Plane 4,θ/2<‖chord (basedPlaquette (rootedSection n V u) x (x,a))‖)→
        Real.log (twoKernel n s X V u)+t*β*integerEnergy j T (rootedSection n V u)≤
        Real.log (twoKernel n s X V w)+2*t*β*integerEnergy j T (rootedSection n V w)+
          s*selectedAction B (rootedSection n V w)/1152-s*θ^2*B.card/18432-
          (s/48)*relativeMass u w := by
  obtain ⟨w,hw,hgrow⟩ := exists_twoKernel_source_growth hs n X V D ξ hX
  refine ⟨w,hw,fun j T β t θ B hβ hsβ ht htmax hθ u hu hbad=>?_⟩
  have h := hgrow j T β t hβ hsβ ht htmax u hu
  rw [←relativeMass_eq_core D ξ w u hw hu] at h
  have hb := witness_relativeMass hθ B V w u hbad
  have hd := mul_le_mul_of_nonneg_left hb (show 0≤s/48 by positivity)
  nlinarith only [h,hd]

/-- A maximum ratio needs only a pointwise domination by one positive
fiber value; the insertion may be signed or vanish. -/
theorem coreRatio_le_of_fiber_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (D : Finset ι)
    (F G : C(Field (doubleIndex (doubleIndex n))×(ι→SU2),ℝ)) (hF : ∀p,0<F p)
    (X : Field (doubleIndex (doubleIndex n))) (ζ : ι→SU2) (w : D→SU2)
    {C : ℝ} (hC : 0≤C)
    (hbound : ∀u : D→SU2,|coreFiber n D G (X,ζ) u|≤C*coreFiber n D F (X,ζ) w) :
    coreRatio n D F G hF (X,ζ)≤C := by
  have hpos : 0<coreFiber n D F (X,ζ) w := hF _
  have hpeak : corePeak n D G (X,ζ)≤C*coreFiber n D F (X,ζ) w := by
    change ‖coreFiber n D G (X,ζ)‖≤_
    apply (ContinuousMap.norm_le _ (mul_nonneg hC hpos.le)).mpr
    intro u
    rw [Real.norm_eq_abs]
    exact hbound u
  have hbase : coreFiber n D F (X,ζ) w≤corePeak n D F (X,ζ) := by
    have h := ContinuousMap.norm_coe_le_norm (coreFiber n D F (X,ζ)) w
    rw [Real.norm_eq_abs,abs_of_pos hpos] at h
    exact h
  change corePeak n D G (X,ζ)/corePeak n D F (X,ζ)≤C
  apply (div_le_iff₀ (corePeak_pos n D F hF X ζ)).mpr
  exact hpeak.trans (mul_le_mul_of_nonneg_left hbase hC)

/-- Physical full-field cutoff contacts through order four retain their bad-cell
price and half of the conditional displacement penalty. No derivative of a
peak ratio or of a reference normalizer is taken here. -/
theorem exists_twoKernel_cutoff_contact {s : ℝ} (hs : 0<s) (n : ℕ)
    (X : Field (doubleIndex (doubleIndex n))) (V : Field n) (D : Finset (RootIndex n))
    (ξ : RootConfig n) (hX : ∀i∈D,(3/4:ℝ)≤‖SU2WilsonAveragedPaths.mean X (rootLink n i)‖) :
    ∃w : RootConfig n,(∀i∉D,w i=ξ i) ∧
      ∀(j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (β t θ : ℝ)
        (B : Finset (Site 4 (doubleIndex n))) (k : ℕ),
      0≤β→4*β≤s→0≤t→t≤WilsonKineticResponse.sourceRate→0<θ→θ≤1→k≤4→
      ∀u : RootConfig n,(∀i∉D,u i=ξ i)→
        ‖iteratedFDeriv ℝ k (fun A=>badMask θ B (WilsonKineticResponse.rotate (rootedSection n V u) A)) 0‖*
          (twoKernel n s X V u*Real.exp (t*β*integerEnergy j T (rootedSection n V u)))≤
        ((B.card:ℝ)*(221184000000/θ))^k*
          (twoKernel n s X V w*Real.exp (2*t*β*integerEnergy j T (rootedSection n V w)+
            s*selectedAction B (rootedSection n V w)/1152-s*θ^2*B.card/18432-
            (s/48)*relativeMass u w)) := by
  obtain ⟨w,hw,hgrow⟩ := exists_twoKernel_witness_growth hs n X V D ξ hX
  refine ⟨w,hw,fun j T β t θ B k hβ hsβ ht htmax hθ hθ1 hk u hu=>?_⟩
  by_cases hz : iteratedFDeriv ℝ k (fun A=>badMask θ B (WilsonKineticResponse.rotate (rootedSection n V u) A)) 0=0
  · rw [hz,norm_zero,zero_mul]
    exact mul_nonneg (by positivity) (mul_pos (twoKernel_pos n s X V w) (Real.exp_pos _)).le
  · have h := hgrow j T β t θ B hβ hsβ ht htmax hθ u hu
      (badMask_jet_witness hθ B _ k hk hz)
    have hl : Real.log (twoKernel n s X V u)+t*β*integerEnergy j T (rootedSection n V u)≤
        Real.log (twoKernel n s X V w)+(2*t*β*integerEnergy j T (rootedSection n V w)+
          s*selectedAction B (rootedSection n V w)/1152-s*θ^2*B.card/18432-
          (s/48)*relativeMass u w) := by linarith only [h]
    have he := Real.exp_le_exp.mpr hl
    rw [Real.exp_add,Real.exp_add,Real.exp_log (twoKernel_pos n s X V u),
      Real.exp_log (twoKernel_pos n s X V w)] at he
    exact mul_le_mul (badMask_jet_bound hθ hθ1 B _ k hk) he
      (mul_pos (twoKernel_pos n s X V u) (Real.exp_pos _)).le (by positivity)

/-- The actual erased source and physical mask retain a bad-cell price with
an explicit LOCAL center-curvature debit. The jointly continuous core ratio,
not a selected center, is the object integrated by the joint-law theorem. -/
theorem exists_coreRatio_bad_bound {s : ℝ} (hs : 0<s) (n : ℕ)
    (X : Field (doubleIndex (doubleIndex n))) (V : Field n)
    (S : Finset (RootIndex n)) (ξ : RootConfig n) (D : Finset S) (ζ : S→SU2)
    (hX : ∀i∈physicalCore D,(3/4:ℝ)≤‖SU2WilsonAveragedPaths.mean X (rootLink n i)‖) :
    ∃w : RootConfig n,(∀i∉physicalCore D,w i=Function.updateFinset ξ S ζ i) ∧
      ∀(j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (β θ : ℝ)
        (B : Finset (Site 4 (doubleIndex n))),0≤β→4*β≤s→0<θ→
      coreRatio n D (regionalKernel n s V S ξ)
        (markedKernel n s V S ξ (erasedBadInsertion n j β θ T B V S ξ))
        (regionalKernel_pos n s V S ξ) (X,ζ)≤
      Real.exp (WilsonKineticResponse.sourceRate*β*
        (2*integerEnergy j T (rootedSection n V w)-
          integerEnergy j T (rootedSection n V (erase S ξ)))+
        s*selectedAction B (rootedSection n V w)/1152-s*θ^2*B.card/18432) := by
  obtain ⟨w,hw,hgrow⟩ := exists_twoKernel_witness_growth hs n X V (physicalCore D)
    (Function.updateFinset ξ S ζ) hX
  refine ⟨w,hw,fun j T β θ B hβ hsβ hθ=>?_⟩
  let ws : S→SU2 := fun i=>w i
  have hws (i : S) (hi : i∉D) : ws i=ζ i := by
    have hp : i.val∉physicalCore D := by simpa only [mem_physicalCore] using hi
    rw [show ws i=w i from rfl,hw i hp]
    simp only [Function.updateFinset,dite_eq_left i.property]
  have hfull : Function.updateFinset ξ S ws=w := by
    funext i
    by_cases hi : i∈S
    · simp only [Function.updateFinset,dite_eq_left hi,ws]
    · have hp : i∉physicalCore D := fun h=>(hi ((physicalCore_sub D) h)).elim
      rw [hw i hp]
      simp only [Function.updateFinset,dite_eq_right hi]
  let z0 : D→SU2 := fun i=>ws i
  have hz0 : Function.updateFinset ζ D z0=ws := by
    funext i
    by_cases hi : i∈D
    · simp only [Function.updateFinset,dite_eq_left hi,z0]
    · simp only [Function.updateFinset,dite_eq_right hi,hws i hi]
  have hvalue : coreFiber n D (regionalKernel n s V S ξ) (X,ζ) z0=twoKernel n s X V w := by
    change twoKernel n s X V (Function.updateFinset ξ S (Function.updateFinset ζ D z0))=_
    rw [hz0,hfull]
  apply coreRatio_le_of_fiber_bound n D _ _ (regionalKernel_pos n s V S ξ) X ζ z0 (Real.exp_pos _).le
  intro z
  let u := Function.updateFinset ζ D z
  let v := Function.updateFinset ξ S u
  have hv : ∀i∉physicalCore D,v i=Function.updateFinset ξ S ζ i := nested_update_agree S D ξ ζ z
  by_cases hz : badMask θ B (rootedSection n V v)=0
  · change |(Real.exp (sourceExponent β j T V S ξ u)*badMask θ B (rootedSection n V v))*
      twoKernel n s X V v|≤_
    rw [hz,mul_zero,zero_mul,abs_zero]
    exact mul_nonneg (Real.exp_pos _).le (hvalue.symm ▸ (twoKernel_pos n s X V w).le)
  · have h := hgrow j T β WilsonKineticResponse.sourceRate θ B hβ hsβ
      WilsonKineticResponse.sourceRate_pos.le le_rfl hθ v hv (badMask_witness hθ B _ hz)
    have hm : 0≤(s/48)*relativeMass v w := mul_nonneg (by positivity) (relativeMass_nonneg v w)
    let b := integerEnergy j T (rootedSection n V (erase S ξ))
    have hl : Real.log (twoKernel n s X V v)+WilsonKineticResponse.sourceRate*β*
        (integerEnergy j T (rootedSection n V v)-b)≤Real.log (twoKernel n s X V w)+
        (WilsonKineticResponse.sourceRate*β*(2*integerEnergy j T (rootedSection n V w)-b)+
          s*selectedAction B (rootedSection n V w)/1152-s*θ^2*B.card/18432) := by nlinarith only [h,hm]
    have he := Real.exp_le_exp.mpr hl
    rw [Real.exp_add,Real.exp_add,Real.exp_log (twoKernel_pos n s X V v),
      Real.exp_log (twoKernel_pos n s X V w)] at he
    have hh := mul_le_mul_of_nonneg_right
      (erasedBadInsertion_source_upper n j β θ T B V S ξ u) (twoKernel_pos n s X V v).le
    change |erasedBadInsertion n j β θ T B V S ξ u*twoKernel n s X V v|≤_
    rw [abs_mul,abs_of_pos (twoKernel_pos n s X V v),hvalue]
    rw [mul_comm (twoKernel n s X V v),mul_comm (twoKernel n s X V w)] at he
    exact hh.trans he

/-- A direct physical chord hypothesis supplies a local selected-action budget. -/
lemma selectedAction_le_of_chords {n : ℕ} {r : ℝ} (hr : 0≤r)
    (B : Finset (Site 4 n)) (W : Field n)
    (hW : ∀x∈B,∀a : Plane 4,‖chord (basedPlaquette W x (x,a))‖≤r) :
    selectedAction B W≤3*r^2*B.card := by
  have hp (p : Plaquette 4 n) (h : p∈B ×ˢ (univ : Finset (Plane 4))) : action W p≤r^2/2 := by
    have hw := hW p.1 (mem_product.mp h).1 p.2
    rw [basedPlaquette_at_base] at hw
    change ‖quaternion (holonomy (fun i=>W (linkAt p i)))-1‖≤r at hw
    have hs := (sq_le_sq₀ (norm_nonneg _) hr).mpr hw
    have he := norm_quaternion_sub_one_sq (holonomy (fun i=>W (linkAt p i)))
    change potential (holonomy (fun i=>W (linkAt p i)))≤_
    nlinarith only [hs,he]
  calc
    _≤∑p∈B ×ˢ (univ : Finset (Plane 4)),r^2/2 := sum_le_sum hp
    _=3*r^2*B.card := by
      have hc : Fintype.card (Plane 4)=6 := by decide
      simp only [sum_const,card_product,card_univ,hc,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
      ring

lemma regular_center_action {n : ℕ} {θ : ℝ} (hθ : 0≤θ)
    (B : Finset (Site 4 n)) (W : Field n)
    (hW : ∀x∈B,∀a : Plane 4,‖chord (basedPlaquette W x (x,a))‖≤θ/16) :
    selectedAction B W≤θ^2/32*B.card := by
  have h := selectedAction_le_of_chords (show 0≤θ/16 by positivity) B W hW
  have hn := mul_nonneg (sq_nonneg θ) (Nat.cast_nonneg B.card : (0:ℝ)≤B.card)
  nlinarith only [h,hn]

/-- Frozen calibration. The positive bad-cell coefficient and local center
curvature debit are explicit; small center action gives a genuine negative
price. This does not pay the probability of a large center under the joint law. -/
theorem wilson_coreRatio_bad_bound {βStart : ℝ} (hβStart : 0<βStart) (n : ℕ)
    (X : Field (doubleIndex (doubleIndex n))) (V : Field n)
    (S : Finset (RootIndex n)) (ξ : RootConfig n) (D : Finset S) (ζ : S→SU2)
    (hX : ∀i∈physicalCore D,(3/4:ℝ)≤‖SU2WilsonAveragedPaths.mean X (rootLink n i)‖) :
    ∃w : RootConfig n,(∀i∉physicalCore D,w i=Function.updateFinset ξ S ζ i) ∧
      ∀(j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (β θ : ℝ)
        (B : Finset (Site 4 (doubleIndex n))),0≤β→β≤βStart→0<θ→
      let Γ:=coreRatio n D (regionalKernel n (4*βStart) V S ξ)
        (markedKernel n (4*βStart) V S ξ (erasedBadInsertion n j β θ T B V S ξ))
        (regionalKernel_pos n (4*βStart) V S ξ) (X,ζ)
      let M:=WilsonKineticResponse.sourceRate*β*
        (2*integerEnergy j T (rootedSection n V w)-integerEnergy j T (rootedSection n V (erase S ξ)))
      Γ≤Real.exp (M+βStart*selectedAction B (rootedSection n V w)/288-βStart*θ^2*B.card/4608) ∧
      (selectedAction B (rootedSection n V w)≤θ^2/32*B.card→
        Γ≤Real.exp (M-βStart*θ^2*B.card/9216)) := by
  obtain ⟨w,hw,hbound⟩ := exists_coreRatio_bad_bound (show 0<4*βStart by positivity) n X V S ξ D ζ hX
  refine ⟨w,hw,fun j T β θ B hβ hβmax hθ=>?_⟩
  dsimp only
  have h := hbound j T β θ B hβ (by linarith only [hβmax]) hθ
  have hc : (4*βStart)*selectedAction B (rootedSection n V w)/1152=
      βStart*selectedAction B (rootedSection n V w)/288 := by ring
  have hc' : (4*βStart)*θ^2*B.card/18432=βStart*θ^2*B.card/4608 := by ring
  rw [hc,hc'] at h
  refine ⟨h,fun hsmall=>?_⟩
  have hd := mul_le_mul_of_nonneg_left hsmall hβStart.le
  exact h.trans (Real.exp_le_exp.mpr (by nlinarith only [hd]))

lemma thermal_price_scale {βStart β p : ℝ} (hβ : 0<β) (hβmax : β≤βStart) :
    p^2≤βStart*(p/Real.sqrt β)^2 := by
  have h := mul_le_mul_of_nonneg_right hβmax (sq_nonneg p)
  rw [div_pow,Real.sq_sqrt hβ.le,←mul_div_assoc]
  exact (le_div_iff₀ hβ).mpr (by nlinarith only [h])

/-- At the actual thermal radius the regular-center price is independent of
coupling, volume and prefix depth. The regular-center premise is NOT asserted
under the joint law. -/
theorem wilson_coreRatio_thermal_regular_center {βStart : ℝ} (hβStart : 0<βStart) (n : ℕ)
    (X : Field (doubleIndex (doubleIndex n))) (V : Field n)
    (S : Finset (RootIndex n)) (ξ : RootConfig n) (D : Finset S) (ζ : S→SU2)
    (hX : ∀i∈physicalCore D,(3/4:ℝ)≤‖SU2WilsonAveragedPaths.mean X (rootLink n i)‖) :
    ∃w : RootConfig n,(∀i∉physicalCore D,w i=Function.updateFinset ξ S ζ i) ∧
      ∀(j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (β p : ℝ)
        (B : Finset (Site 4 (doubleIndex n))),0<β→β≤βStart→0<p→
      selectedAction B (rootedSection n V w)≤(p/Real.sqrt β)^2/32*B.card→
      coreRatio n D (regionalKernel n (4*βStart) V S ξ)
        (markedKernel n (4*βStart) V S ξ (erasedBadInsertion n j β (p/Real.sqrt β) T B V S ξ))
        (regionalKernel_pos n (4*βStart) V S ξ) (X,ζ)≤
      Real.exp (WilsonKineticResponse.sourceRate*β*
        (2*integerEnergy j T (rootedSection n V w)-integerEnergy j T (rootedSection n V (erase S ξ)))-
        p^2*B.card/9216) := by
  obtain ⟨w,hw,hbound⟩ := wilson_coreRatio_bad_bound hβStart n X V S ξ D ζ hX
  refine ⟨w,hw,fun j T β p B hβ hβmax hp hcenter=>?_⟩
  have h := (hbound j T β (p/Real.sqrt β) B hβ.le hβmax
    (div_pos hp (Real.sqrt_pos.mpr hβ))).2 hcenter
  have hc := mul_le_mul_of_nonneg_right (thermal_price_scale (p:=p) hβ hβmax)
    (Nat.cast_nonneg B.card : (0:ℝ)≤B.card)
  exact h.trans (Real.exp_le_exp.mpr (by nlinarith only [hc]))

end Mettapedia.QuantumTheory.YangMills.WilsonKernelBadPatterns
