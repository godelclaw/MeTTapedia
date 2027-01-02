import Mettapedia.QuantumTheory.YangMills.WilsonRegionalBoundaryPayment
import Mettapedia.QuantumTheory.YangMills.WilsonRootNoiseBirth

/-!
# Local Wilson cost and physical bad-cell payment

For the actual Wilson starting action and the normalized averaged SU(2)
kernel, retain all factors touching the integrated rooted coordinates, the
local noise-reconstruction witnesses, and the selected physical bad-cell
witnesses. The complementary cost is independent of the integrated variables
and cancels exactly from their conditional law.

The retained factors have cardinality at most `332*card(S)+16*card(B)`;
their rooted support has cardinality at most `10957*card(S)+528*card(B)`.
Their cost controls the selected noise mass with constant `25231360`.
Coercivity is proved locally; it is not obtained by subtracting a remote
vacuum from a global coercivity estimate.

For `0 < beta`, `4 <= alpha <= 8`, `t <= 1/2`, `p > 0`, the local source
and physical bad-mask insertion divided by the identity-exterior local
partition is bounded by

  exp(2*beta*retainedAction + localEntropy*card(S) - p^2*card(B)/32),

where `localEntropy = 8*log(4*514*25231360)` and the cutoff is
`p/sqrt(beta)`. Equivalently, this bounds the actual conditional insertion
multiplied by the exact local boundary/reference partition ratio.

All retained fields and exteriors are allowed, with the displayed retained
background debit. That debit vanishes for every flat retained field,
including nontrivial flat holonomy. It is not paid in the nonflat case.
Entropy counts every integrated coordinate. Boundary witness factors must
still be allocated compatibly when assembling multiple regions. Neither
later generated priors nor the complete integer-path kinetic reference are
identified with this local Wilson law.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open Finset MeasureTheory
open scoped Classical Quaternion Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonRegionalLocalCost
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration
open SU2WilsonAveragedBlock SU2WilsonAveragedPaths SU2WilsonAveragedKernel
open SU2WilsonAveragedClassical SU2WilsonAveragedEntropy SU2WilsonAveragedRooted
open SU2WilsonAveragedCurvature SU2WilsonAveragedSmallFieldVariance
open SU2WilsonAveragedRootedHistory SU2WilsonAveragedFixedRoot SU2WilsonAveragedRegional
open WilsonRegionalBoundaryPayment
open WilsonRegionalNormalization (mass mass_nonneg)
open WilsonFieldPartition (badMask cellGood cellGood_bounds cellBad_witness witness_energy_lower)
open WilsonKineticCompletion (chord)

abbrev Factors (n : ℕ):=FactorIndex n 0

def localFactors {n : ℕ} (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) :
    Finset (Factors n) :=
  touching n 0 S ∪
    (WilsonRootNoiseBirth.curvatureSupport (S.image (rootLink n))).image Sum.inl ∪
    ((S.image (rootLink n)).image WilsonRootNoiseBirth.coarseLink).image Sum.inr ∪
    (B ×ˢ (univ : Finset (Plane 4))).image Sum.inl

abbrev localFactorSupport (n : ℕ) (f : Factors n) : Finset (RootIndex n) := factorSupport n 0 f

def localSupport {n : ℕ} (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) :
    Finset (RootIndex n) := S ∪ (localFactors S B).biUnion (localFactorSupport n)

lemma touching_subset {n : ℕ} (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) :
    touching n 0 S⊆localFactors S B := by
  intro f hf
  exact mem_union_left _ (mem_union_left _ (mem_union_left _ hf))

lemma curvature_in {n : ℕ} (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n)))
    (p : Plaquette 4 (doubleIndex n)) (hp : p∈WilsonRootNoiseBirth.curvatureSupport (S.image (rootLink n))) :
    Sum.inl p∈localFactors S B :=
  mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨p,hp,rfl⟩)))

lemma kernel_in {n : ℕ} (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n)))
    (l : Link 4 n) (hl : l∈(S.image (rootLink n)).image WilsonRootNoiseBirth.coarseLink) :
    Sum.inr l∈localFactors S B :=
  mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨l,hl,rfl⟩))

lemma bad_in {n : ℕ} (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n)))
    (p : Plaquette 4 (doubleIndex n)) (hp : p∈B ×ˢ (univ : Finset (Plane 4))) :
    Sum.inl p∈localFactors S B := mem_union_right _ (mem_image.mpr ⟨p,hp,rfl⟩)

lemma card_localFactors {n : ℕ} (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) :
    (localFactors S B).card≤332*S.card+16*B.card := by
  have ht:=card_touching_le n 0 S
  have hc:=(card_image_le (s:=WilsonRootNoiseBirth.curvatureSupport (S.image (rootLink n))) (f:=@Sum.inl _ (Link 4 n))).trans
    (WilsonRootNoiseBirth.curvatureSupport_card_le _)
  have hs : (S.image (rootLink n)).card≤S.card:=card_image_le
  have hk : (((S.image (rootLink n)).image WilsonRootNoiseBirth.coarseLink).image
      (@Sum.inr (Plaquette 4 (doubleIndex n)) _)).card≤S.card := card_image_le.trans (card_image_le.trans hs)
  have hp : Fintype.card (Plane 4)≤16 := by
    simpa using Fintype.card_le_of_injective (fun a : Plane 4=>a.val) Subtype.val_injective
  have hb : ((B ×ˢ (univ : Finset (Plane 4))).image (@Sum.inl _ (Link 4 n))).card≤16*B.card := by
    apply card_image_le.trans
    rw [card_product,card_univ]
    nlinarith only [hp]
  have hu₁:=card_union_le (touching n 0 S)
    ((WilsonRootNoiseBirth.curvatureSupport (S.image (rootLink n))).image (@Sum.inl _ (Link 4 n)))
  have hu₂:=card_union_le
    (touching n 0 S ∪ (WilsonRootNoiseBirth.curvatureSupport (S.image (rootLink n))).image (@Sum.inl _ (Link 4 n)))
    (((S.image (rootLink n)).image WilsonRootNoiseBirth.coarseLink).image (@Sum.inr (Plaquette 4 (doubleIndex n)) _))
  have hu₃:=card_union_le
    (touching n 0 S ∪ (WilsonRootNoiseBirth.curvatureSupport (S.image (rootLink n))).image (@Sum.inl _ (Link 4 n)) ∪
      (((S.image (rootLink n)).image WilsonRootNoiseBirth.coarseLink).image (@Sum.inr (Plaquette 4 (doubleIndex n)) _)))
    ((B ×ˢ (univ : Finset (Plane 4))).image (@Sum.inl _ (Link 4 n)))
  unfold localFactors
  omega

lemma card_localSupport {n : ℕ} (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) :
    (localSupport S B).card≤10957*S.card+528*B.card := by
  unfold localSupport
  calc
    _≤S.card+((localFactors S B).biUnion (localFactorSupport n)).card:=card_union_le _ _
    _≤S.card+(localFactors S B).card*33:=Nat.add_le_add_left
      (card_biUnion_le_card_mul (localFactors S B) (localFactorSupport n) 33
        (fun f _=>card_factorSupport_le n 0 f)) _
    _≤_:=by have h:=card_localFactors S B;omega

lemma factor_inl {n : ℕ} (β α : ℝ) (V : Field n) (u : RootConfig n)
    (p : Plaquette 4 (doubleIndex n)) : factorValue n 0 β α V (.inl p) u=
      β*potential (holonomy (fun i=>rootedSection n V u (linkAt p i))) := by
  simp only [factorValue,groupFinePlaquetteMark,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
  rfl

lemma factor_nonneg {n : ℕ} {β α : ℝ} (hβ : 0≤β) (hα : 0≤α)
    (V : Field n) (u : RootConfig n) (f : Factors n) : 0≤factorValue n 0 β α V f u := by
  cases f with
  | inl p=>
    rw [factor_inl]
    exact mul_nonneg hβ (potential_bounds _).1
  | inr l=>
    exact (mul_nonneg (mul_nonneg hα hβ) (softGap_nonneg V (rootedSection n V u) l)).trans
      (relativeKernelCost_ge (mul_nonneg hα hβ) (norm_mean_le _ _) _)

def localCost {n : ℕ} (β α : ℝ) (V : Field n) (S : Finset (RootIndex n))
    (B : Finset (Site 4 (doubleIndex n))) (u : RootConfig n) : ℝ :=
  ∑f∈localFactors S B,factorValue n 0 β α V f u

lemma localCost_nonneg {n : ℕ} {β α : ℝ} (hβ : 0≤β) (hα : 0≤α)
    (V : Field n) (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n)))
    (u : RootConfig n) : 0≤localCost β α V S B u :=
  sum_nonneg (fun f _=>factor_nonneg hβ hα V u f)

lemma localCost_le_full {n : ℕ} {β α : ℝ} (hβ : 0≤β) (hα : 0≤α)
    (V : Field n) (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n)))
    (u : RootConfig n) : localCost β α V S B u≤fixedCost n 0 β α V u := by
  rw [fixedCost_eq_sum_factorValue]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _=>factor_nonneg hβ hα V u f)

/-- Coercivity uses only the declared local witnesses, including boundary
factors that may be independent of the integrated coordinates. -/
theorem localCost_coercive {n : ℕ} {β α : ℝ} (hβ : 0≤β) (hα : 4≤α)
    (V : Field n) (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n)))
    (u : RootConfig n) :
    β*(∑i∈S,potential (u i))≤25231360*localCost β α V S B u := by
  let U:=rootedSection n V u
  let T:=WilsonRootNoiseBirth.curvatureSupport (S.image (rootLink n))
  let L:=(S.image (rootLink n)).image WilsonRootNoiseBirth.coarseLink
  have hn:=WilsonRootNoiseBirth.noiseEnergy_set_le V U (S.image (rootLink n))
  rw [sum_image (fun i _ k _ h=>rootLink_injective n h)] at hn
  simp only [U,WilsonRootNoiseBirth.noiseEnergy_rootLink] at hn
  have ha : β*(∑p∈T,potential (holonomy (fun i=>U (linkAt p i))))+
      ∑l∈L,relativeKernelCost (α*β) (mean U l) (V l)≤localCost β α V S B u := by
    let D:=T.disjSum L
    have hD : D⊆localFactors S B := by
      intro f hf
      cases f with
      | inl p=>exact curvature_in S B p (inl_mem_disjSum.mp hf)
      | inr l=>exact kernel_in S B l (inr_mem_disjSum.mp hf)
    have h:=sum_le_sum_of_subset_of_nonneg hD (fun f _ _=>factor_nonneg hβ (by linarith only [hα]) V u f)
    rw [show (∑f∈D,factorValue n 0 β α V f u)=
      (∑p∈T,β*potential (holonomy (fun i=>U (linkAt p i))))+
        ∑l∈L,relativeKernelCost (α*β) (mean U l) (V l) by
          rw [sum_disjSum]
          apply congrArg₂ (fun x y : ℝ=>x+y)
          · exact sum_congr rfl (fun p _=>factor_inl β α V u p)
          · rfl,←mul_sum] at h
    exact h
  have hk:=sum_le_sum (fun l (_ : l∈L)=>
    relativeKernelCost_ge (mul_nonneg (by linarith only [hα]) hβ) (norm_mean_le U l) (V l))
  rw [←mul_sum] at hk
  change α*β*(∑l∈L,softGap V U l)≤_ at hk
  have hg : 0≤∑l∈L,softGap V U l:=sum_nonneg (fun l _=>softGap_nonneg V U l)
  have hkg : 0≤∑l∈L,relativeKernelCost (α*β) (mean U l) (V l) :=
    (mul_nonneg (mul_nonneg (by linarith only [hα]) hβ) hg).trans hk
  have hαβ:=mul_le_mul_of_nonneg_right hα hβ
  have hmul:=mul_le_mul_of_nonneg_right hαβ hg
  have hnoise:=mul_le_mul_of_nonneg_left hn hβ
  change β*(∑i∈S,potential (u i))≤25231360*localCost β α V S B u
  change β*(∑i∈S,potential (u i))≤β*(25231360*(∑p∈T,potential (holonomy (fun i=>U (linkAt p i))))+
    64*∑l∈L,softGap V U l) at hnoise
  nlinarith only [ha,hk,hkg,hmul,hnoise]


lemma factor_untouched {n : ℕ} (β α : ℝ) (V : Field n)
    (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n)))
    (ξ : RootConfig n) (u : S→SU2) (f : Factors n) (hf : f∉localFactors S B) :
    factorValue n 0 β α V f (Function.updateFinset ξ S u : RootConfig n)=factorValue n 0 β α V f ξ := by
  apply factorValue_depends
  intro i hi
  have his : i∉S := by
    intro his
    exact hf (touching_subset S B (mem_filter.mpr ⟨mem_univ _,⟨i,mem_inter.mpr ⟨hi,his⟩⟩⟩))
  simp only [Function.updateFinset,dite_eq_right his]

def remoteCost {n : ℕ} (β α : ℝ) (V : Field n) (S : Finset (RootIndex n))
    (B : Finset (Site 4 (doubleIndex n))) (ξ : RootConfig n) : ℝ :=
  ∑f∈(localFactors S B)ᶜ,factorValue n 0 β α V f ξ

/-- Exact separation of the remote vacuum. Boundary witnesses stay in localCost. -/
theorem fixedCost_split {n : ℕ} (β α : ℝ) (V : Field n)
    (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n)))
    (ξ : RootConfig n) (u : S→SU2) :
    fixedCost n 0 β α V (Function.updateFinset ξ S u : RootConfig n)=
      localCost β α V S B (Function.updateFinset ξ S u : RootConfig n)+remoteCost β α V S B ξ := by
  rw [fixedCost_eq_sum_factorValue,←sum_add_sum_compl (localFactors S B)]
  unfold localCost remoteCost
  apply congrArg₂ (fun x y : ℝ=>x+y) rfl
  exact sum_congr rfl (fun f hf=>factor_untouched β α V S B ξ u f (mem_compl.mp hf))

lemma localCost_depends {n : ℕ} (β α : ℝ) (V : Field n)
    (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n)))
    (u v : RootConfig n) (h : ∀i∈localSupport S B,u i=v i) :
    localCost β α V S B u=localCost β α V S B v := by
  apply sum_congr rfl
  intro f hf
  apply factorValue_depends
  intro i hi
  exact h i (mem_union_right _ (mem_biUnion.mpr ⟨f,hf,hi⟩))

@[fun_prop] lemma continuous_localCost {n : ℕ} (β α : ℝ) (V : Field n)
    (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) :
    Continuous (localCost β α V S B) := by
  apply continuous_finsetSum
  intro f _
  cases f with
  | inl p=>exact continuous_const.mul (groupFinePlaquetteMark n 0 V p).continuous
  | inr l=>
    change Continuous (fun u : RootConfig n=>relativeKernelCost (α*β) (mean (rootedSection n V u) l) (V l))
    unfold relativeKernelCost
    have hp : Continuous (fun u : RootConfig n => ((α*β, mean (rootedSection n V u) l), V l)) :=
      (continuous_const.prodMk ((continuous_mean l).comp (continuous_rootedSection n V))).prodMk continuous_const
    have hc := continuous_rho.comp hp
    exact (hc.log (fun u=>(rho_pos _ _ _).ne')).neg.add continuous_const

def localWeight {n : ℕ} (β α : ℝ) (V : Field n)
    (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) (ξ : RootConfig n) : C(S→SU2,ℝ) :=
  ⟨fun u=>Real.exp (-localCost β α V S B (Function.updateFinset ξ S u : RootConfig n)),
    (Real.continuous_exp.comp ((continuous_localCost β α V S B).comp
      (WilsonPinnedIntegral.continuous_updateFinset ξ S)).neg)⟩

def localPartition {n : ℕ} (β α : ℝ) (V : Field n)
    (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) (ξ : RootConfig n) : ℝ :=
  ∫u,localWeight β α V S B ξ u

lemma localPartition_pos {n : ℕ} (β α : ℝ) (V : Field n)
    (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) (ξ : RootConfig n) :
    0<localPartition β α V S B ξ :=
  WilsonBlockElimination.partition_pos volume _ (fun _=>Real.exp_pos _)

lemma actualWeight_split {n : ℕ} (β α : ℝ) (V : Field n)
    (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) (ξ : RootConfig n) (u : S→SU2) :
    boundaryWeight β (α*β) (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S ξ u=
      Real.exp (-remoteCost β α V S B ξ)*localWeight β α V S B ξ u := by
  have hh:=fixedCost_split β α V S B ξ u
  rw [fixedCost_eq_factors] at hh
  change WilsonRegionalNormalization.cost β (α*β) (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n))
    V (Function.updateFinset ξ S u : RootConfig n)=_ at hh
  change Real.exp (-WilsonRegionalNormalization.cost β (α*β) _ _ _)=_
  rw [hh,neg_add,Real.exp_add,mul_comm]
  rfl

/-- The local law equals the actual full Wilson-plus-kernel conditional law.
No flatness or small-field restriction is needed for this identity. -/
theorem local_expectation_eq_actual {n : ℕ} (β α : ℝ) (V : Field n)
    (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n)))
    (ξ : RootConfig n) (F : (S→SU2)→ℝ) :
    (∫u,F u*localWeight β α V S B ξ u)/localPartition β α V S B ξ=
    (∫u,F u*boundaryWeight β (α*β) (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S ξ u)/
      boundaryPartition β (α*β) (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S ξ := by
  simp only [boundaryPartition,actualWeight_split β α V S B ξ,localPartition,
    show ∀u,F u*(Real.exp (-remoteCost β α V S B ξ)*localWeight β α V S B ξ u)=
      Real.exp (-remoteCost β α V S B ξ)*(F u*localWeight β α V S B ξ u) from fun _=>by ring,
    integral_const_mul]
  field_simp [(Real.exp_pos (-remoteCost β α V S B ξ)).ne']

/-- The supplied boundary affects only a declared finite support. -/
theorem localWeight_collar {n : ℕ} (β α : ℝ) (V : Field n)
    (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n)))
    (ξ ζ : RootConfig n) (h : ∀i∈localSupport S B,i∉S→ξ i=ζ i) :
    localWeight β α V S B ξ=localWeight β α V S B ζ := by
  apply ContinuousMap.ext
  intro u
  apply congrArg (fun x : ℝ=>Real.exp (-x))
  apply localCost_depends
  intro i hi
  by_cases his : i∈S
  · simp only [Function.updateFinset,dite_eq_left his]
  · simp only [Function.updateFinset,dite_eq_right his,h i hi his]


def localPlaquettes {n : ℕ} (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) :
    Finset (Plaquette 4 (doubleIndex n)) := univ.filter (fun p=>Sum.inl p∈localFactors S B)

def localAction {n : ℕ} (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) :
    C(Field (doubleIndex n),ℝ) := ∑p∈localPlaquettes S B,SU2WilsonAssembly.ScaleTwo.plaquetteAction p

lemma localAction_apply {n : ℕ} (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n)))
    (U : Field (doubleIndex n)) :
    localAction S B U=∑p∈localPlaquettes S B,potential (holonomy (fun i=>U (linkAt p i))) := by
  simp only [localAction,ContinuousMap.sum_apply,SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]

lemma localCost_action {n : ℕ} {β α : ℝ} (hβ : 0≤β) (hα : 0≤α)
    (V : Field n) (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n)))
    (u : RootConfig n) : β*localAction S B (rootedSection n V u)≤localCost β α V S B u := by
  have hs : (localPlaquettes S B).image (Sum.inl : Plaquette 4 (doubleIndex n)→Factors n)⊆localFactors S B := by
    intro f hf
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hf
    exact (mem_filter.mp hp).2
  have h:=sum_le_sum_of_subset_of_nonneg hs (fun f _ _=>factor_nonneg hβ hα V u f)
  rw [sum_image (fun p _ q _ h=>Sum.inl.inj h)] at h
  have he : (∑p∈localPlaquettes S B,factorValue n 0 β α V (.inl p) u)=
      β*localAction S B (rootedSection n V u) := by
    rw [localAction_apply,mul_sum]
    exact sum_congr rfl (fun p _=>factor_inl β α V u p)
  rw [he] at h
  exact h

lemma badMask_localAction {n : ℕ} {θ : ℝ} (hθ : 0<θ)
    (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n)))
    (U : Field (doubleIndex n)) (hne : badMask θ B U≠0) :
    θ^2/8*B.card≤localAction S B U := by
  have hw (x : Site 4 (doubleIndex n)) (hx : x∈B) :
      ∃a : Plane 4,θ/2<‖chord (WilsonKineticReference.basedPlaquette U x (x,a))‖ := by
    apply cellBad_witness hθ x U
    have hn : 1-cellGood θ x U≠0 := by
      intro hz
      exact hne (prod_eq_zero hx hz)
    exact lt_of_le_of_ne (sub_nonneg.mpr (cellGood_bounds θ x U).2) (Ne.symm hn)
  apply (witness_energy_lower hθ B U hw).trans
  rw [localAction_apply]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _,bad_in S B p hp⟩
  · intro p _ _
    exact (potential_bounds _).1

lemma selected_mass_update {n : ℕ} (S : Finset (RootIndex n)) (ξ : RootConfig n) (u : S→SU2) :
    (∑i∈S,potential (Function.updateFinset ξ S u i))=mass u := by
  rw [←sum_coe_sort]
  exact sum_congr rfl (fun i _=>by simp only [Function.updateFinset,dite_eq_left i.property])

lemma mass_update_one {n : ℕ} (S : Finset (RootIndex n)) (u : S→SU2) :
    mass (Function.updateFinset (1 : RootConfig n) S u)=mass u := by
  rw [mass_update]
  simp [exteriorMass,SU2WilsonAssembly.Periodic.potential_one]

private lemma ci {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {f : X→ℝ} (hf : Continuous f) :
    Integrable f μ := CompactTransferGap.IntegralKernel.integrable_continuous_fun μ hf

def localEntropy : ℝ := 8*Real.log (4*514*25231360)

lemma localEntropy_pos : 0<localEntropy := by
  unfold localEntropy
  positivity [Real.log_pos (by norm_num : (1:ℝ)<4*514*25231360)]

lemma local_laplace_ratio {β : ℝ} (hβ : 0<β) :
    Thermal.laplace (β/(4*25231360))≤Real.exp localEntropy*Thermal.laplace (β*514) := by
  have h:=Thermal.laplace_le_ratio_pow_mul (show 0<β/(4*25231360) from by positivity)
    (show β/(4*25231360)≤β*514 from by linarith only [hβ])
  have hr : β*514/(β/(4*25231360))=(4*514*25231360:ℝ) := by field_simp
  rw [hr] at h
  have he : Real.exp localEntropy=(4*514*25231360:ℝ)^8 := by
    rw [localEntropy,show (8:ℝ)=((8:ℕ):ℝ) by norm_num,Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0:ℝ)<4*514*25231360)]
  rwa [he]


lemma localCost_le_action_kernel {n : ℕ} {β α : ℝ} (hβ : 0≤β) (hα : 0≤α)
    (V : Field n) (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n)))
    (u : RootConfig n) : localCost β α V S B u≤β*localAction S B (rootedSection n V u)+
      ∑l : Link 4 n,relativeKernelCost (α*β) (mean (rootedSection n V u) l) (V l) := by
  have hs : localFactors S B⊆(localPlaquettes S B).disjSum (univ : Finset (Link 4 n)) := by
    intro f hf
    cases f with
    | inl p=>exact inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,hf⟩)
    | inr l=>exact inr_mem_disjSum.mpr (mem_univ _)
  have h:=sum_le_sum_of_subset_of_nonneg hs (fun f _ _=>factor_nonneg hβ hα V u f)
  have hd:=Finset.sum_disjSum (localPlaquettes S B) (univ : Finset (Link 4 n))
    (fun f : Plaquette 4 (doubleIndex n) ⊕ Link 4 n=>factorValue n 0 β α V f u)
  have h' := h.trans_eq hd
  have he : (∑p∈localPlaquettes S B,factorValue n 0 β α V (.inl p) u)=
      β*localAction S B (rootedSection n V u) := by
    rw [localAction_apply,mul_sum]
    exact sum_congr rfl (fun p _=>factor_inl β α V u p)
  rw [he] at h'
  exact h'

lemma localAction_upper {n : ℕ} (V : Field n)
    (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) (u : RootConfig n) :
    localAction S B (rootedSection n V u)≤512*mass u+2*localAction S B (referenceLift V) := by
  let U:=rootedSection n V u
  let R:=referenceLift V
  let f (p : Plaquette 4 (doubleIndex n)):=potential
    (holonomy (fun i=>U (linkAt p i))*(holonomy (fun i=>R (linkAt p i)))⁻¹)
  have hp:=pair_curvatureEnergy_le_linkEnergy length length_conjugate U R
  simp only [length_sq_potential,←mul_sum] at hp
  dsimp only [U,R] at hp
  rw [fullDistance_rootedSection] at hp
  have hfull : (∑p,f p)≤256*mass u := by
    change 4*(∑p,f p)≤256*(4*mass u) at hp
    linarith only [hp]
  have hlocal : (∑p∈localPlaquettes S B,f p)≤∑p,f p :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _=>(potential_bounds _).1)
  have htri : localAction S B U≤2*(∑p∈localPlaquettes S B,f p)+2*localAction S B R := by
    rw [localAction_apply,localAction_apply,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro p _
    let a:=holonomy (fun i=>U (linkAt p i))
    let b:=holonomy (fun i=>R (linkAt p i))
    have hh:=potential_mul_le (a*b⁻¹) b
    rw [inv_mul_cancel_right] at hh
    change potential a≤2*potential (a*b⁻¹)+2*potential b
    linarith only [hh]
  nlinarith only [hfull,hlocal,htri]

/-- A local retained-background debit, with no global exterior energy. -/
def retainedAction {n : ℕ} (V : Field n) (S : Finset (RootIndex n))
    (B : Finset (Site 4 (doubleIndex n))) : ℝ := localAction S B (referenceLift V)

lemma retainedAction_nonneg {n : ℕ} (V : Field n) (S : Finset (RootIndex n))
    (B : Finset (Site 4 (doubleIndex n))) : 0≤retainedAction V S B := by
  rw [retainedAction,localAction_apply]
  exact sum_nonneg (fun p _=>(potential_bounds _).1)

lemma retainedAction_flat {n : ℕ} (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) : retainedAction V S B=0 := by
  apply le_antisymm _ (retainedAction_nonneg V S B)
  have h : retainedAction V S B≤SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (referenceLift V) := by
    rw [retainedAction,localAction_apply,SU2WilsonAssembly.ScaleTwo.totalAction_apply]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>(potential_bounds _).1)
  rwa [SU2WilsonAssembly.ScaleTwo.totalAction_referenceLift,hV,mul_zero] at h

lemma localCost_upper_debit {n : ℕ} {β α : ℝ} (hβ : 0≤β) (hα : 0≤α) (hα8 : α≤8)
    (V : Field n) (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) (u : RootConfig n) :
    localCost β α V S B u≤β*514*mass u+2*β*retainedAction V S B := by
  have h:=localCost_le_action_kernel hβ hα V S B u
  have ha:=mul_le_mul_of_nonneg_left (localAction_upper V S B u) hβ
  have hk:=WilsonRegionalNormalization.kernelCost_sum_upper (mul_nonneg hα hβ) V (rootedSection n V u)
  rw [rootedDistance_rootedSection] at hk
  change _≤α*β/4*mass u at hk
  have hαβ:=mul_le_mul_of_nonneg_right hα8 (mul_nonneg hβ (mass_nonneg u))
  unfold retainedAction
  nlinarith only [h,ha,hk,hαβ]

lemma localPartition_lower_debit {n : ℕ} {β α : ℝ} (hβ : 0≤β) (hα : 0≤α) (hα8 : α≤8)
    (V : Field n) (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) :
    Real.exp (-2*β*retainedAction V S B)*Thermal.laplace (β*514)^S.card≤localPartition β α V S B 1 := by
  rw [show Thermal.laplace (β*514)^S.card=
    ∫u : S→SU2,Real.exp (-(β*514)*mass u) by
      rw [SU2WilsonAveragedRegional.integral_exp_coordinatePotential,Fintype.card_coe],←integral_const_mul]
  apply integral_mono (ci volume (by unfold mass SU2HaarLaplace.coordinatePotential;fun_prop))
    (ci volume (localWeight β α V S B 1).continuous)
  intro u
  change Real.exp _*Real.exp _≤Real.exp _
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h:=localCost_upper_debit hβ hα hα8 V S B (Function.updateFinset (1 : RootConfig n) S u)
  rw [mass_update_one] at h
  linarith only [h]

lemma sourced_bad_cost {n : ℕ} {β α t θ : ℝ} (hβ : 0≤β) (hα : 4≤α)
    (ht : t≤1/2) (hθ : 0<θ) (V : Field n)
    (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) (u : RootConfig n)
    (F : ℝ) (hF0 : 0≤F) (hF : F≤localAction S B (rootedSection n V u))
    (hbad : badMask θ B (rootedSection n V u)≠0) :
    β/(4*25231360)*(∑i∈S,potential (u i))+β*θ^2*B.card/32≤localCost β α V S B u-t*β*F := by
  have hc:=localCost_coercive hβ hα V S B u
  have ha:=localCost_action hβ (by linarith only [hα]) V S B u
  have hw:=mul_le_mul_of_nonneg_left (badMask_localAction hθ S B (rootedSection n V u) hbad) hβ
  have hf:=mul_le_mul_of_nonneg_left hF hβ
  have ht':=mul_le_mul_of_nonneg_right ht (mul_nonneg hβ hF0)
  nlinarith only [hc,ha,hw,hf,ht']


/-- Integrate a proved local source debit against the actual full Haar patch.
The reference denominator and retained-background action remain explicit. -/
lemma local_bad_of_debit {n : ℕ} {β α θ : ℝ} (hβ : 0<β) (hα : 4≤α) (hα8 : α≤8)
    (V : Field n) (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n)))
    (ξ : RootConfig n) (F : C(S→SU2,ℝ)) (allowance payment : ℝ)
    (hdebit : ∀u : S→SU2,boundaryBadMask θ B V S ξ u≠0→
      (β/(4*25231360))*SU2HaarLaplace.coordinatePotential u+payment≤
        localCost β α V S B (Function.updateFinset ξ S u)-F u+allowance) :
    (∫u,Real.exp (F u)*boundaryBadMask θ B V S ξ u*localWeight β α V S B ξ u)/
      localPartition β α V S B 1≤
        Real.exp (2*β*retainedAction V S B+localEntropy*(S.card:ℝ)+allowance-payment) := by
  let C:=allowance-payment
  have hp (u : S→SU2) :
      Real.exp (F u)*boundaryBadMask θ B V S ξ u*localWeight β α V S B ξ u≤
        Real.exp C*Real.exp (-(β/(4*25231360))*SU2HaarLaplace.coordinatePotential u) := by
    by_cases hz : boundaryBadMask θ B V S ξ u=0
    · rw [hz,mul_zero,zero_mul]
      positivity
    · have hb:=(WilsonRegionalBoundaryPayment.badMask_bounds θ B (rootedSection n V (Function.updateFinset ξ S u))).2
      have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (Real.exp_pos (F u)).le)
        (show 0≤localWeight β α V S B ξ u from (Real.exp_pos _).le)
      simp only [mul_one] at hm
      apply hm.trans
      change Real.exp _*Real.exp _≤Real.exp _*Real.exp _
      rw [←Real.exp_add,←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hc:=hdebit u hz
      dsimp only [C]
      linarith only [hc]
  have hn : (∫u,Real.exp (F u)*boundaryBadMask θ B V S ξ u*localWeight β α V S B ξ u)≤
      Real.exp C*Thermal.laplace (β/(4*25231360))^S.card := by
    rw [show Thermal.laplace (β/(4*25231360))^S.card=
      ∫u : S→SU2,Real.exp (-(β/(4*25231360))*SU2HaarLaplace.coordinatePotential u) by
        rw [SU2WilsonAveragedRegional.integral_exp_coordinatePotential,Fintype.card_coe],←integral_const_mul]
    exact integral_mono (ci volume (by fun_prop))
      (ci volume (by unfold SU2HaarLaplace.coordinatePotential;fun_prop)) hp
  have hpow:=pow_le_pow_left₀ (Thermal.laplace_pos _).le (local_laplace_ratio hβ) S.card
  rw [mul_pow,←Real.exp_nat_mul] at hpow
  have he : Real.exp C*Real.exp ((S.card:ℝ)*localEntropy)=
      Real.exp (2*β*retainedAction V S B+localEntropy*(S.card:ℝ)+allowance-payment)*
        Real.exp (-2*β*retainedAction V S B) := by
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    dsimp only [C]
    ring
  apply (div_le_iff₀ (localPartition_pos β α V S B 1)).mpr
  calc
    _≤Real.exp C*Thermal.laplace (β/(4*25231360))^S.card:=hn
    _≤Real.exp C*(Real.exp ((S.card:ℝ)*localEntropy)*Thermal.laplace (β*514)^S.card):=
      mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _=Real.exp (2*β*retainedAction V S B+localEntropy*(S.card:ℝ)+allowance-payment)*
        (Real.exp (-2*β*retainedAction V S B)*Thermal.laplace (β*514)^S.card):=by rw [←mul_assoc,he,mul_assoc]
    _≤_:=mul_le_mul_of_nonneg_left (localPartition_lower_debit hβ.le (by linarith only [hα]) hα8 V S B)
      (Real.exp_pos _).le

/-- Local physical bad-cell payment with its retained-background debit. The
reference integrates the same coordinates, without the bad cutoff. -/
theorem local_bad_source {n : ℕ} {β α t θ : ℝ} (hβ : 0<β)
    (hα : 4≤α) (hα8 : α≤8) (ht : t≤1/2) (hθ : 0<θ)
    (V : Field n) (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n)))
    (ξ : RootConfig n) (F : C(S→SU2,ℝ))
    (hF : ∀u,0≤F u ∧ F u≤localAction S B (rootedSection n V (Function.updateFinset ξ S u))) :
    (∫u,Real.exp (t*β*F u)*boundaryBadMask θ B V S ξ u*localWeight β α V S B ξ u)/
      localPartition β α V S B 1≤
      Real.exp (2*β*retainedAction V S B+localEntropy*S.card-β*θ^2*B.card/32) := by
  let G : C(S→SU2,ℝ):=(t*β) • F
  have hh:=local_bad_of_debit hβ hα hα8 V S B ξ G 0 (β*θ^2*B.card/32) (fun u hbad=>by
    have hc:=sourced_bad_cost hβ.le hα ht hθ V S B (Function.updateFinset ξ S u : RootConfig n)
      (F u) (hF u).1 (hF u).2 hbad
    rw [selected_mass_update] at hc
    simpa only [G,ContinuousMap.smul_apply,smul_eq_mul,add_zero,mul_assoc] using hc)
  simpa only [G,ContinuousMap.smul_apply,smul_eq_mul,add_zero,mul_assoc] using hh


/-- Constants precede volume, arbitrary retained fields and arbitrary exteriors.
The local retained action is kept explicitly. -/
theorem local_thermal_bad_source {n : ℕ} {β α t p : ℝ} (hβ : 0<β)
    (hα : 4≤α) (hα8 : α≤8) (ht : t≤1/2) (hp : 0<p)
    (V : Field n) (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n)))
    (ξ : RootConfig n) (F : C(S→SU2,ℝ))
    (hF : ∀u,0≤F u ∧ F u≤localAction S B (rootedSection n V (Function.updateFinset ξ S u))) :
    (∫u,Real.exp (t*β*F u)*boundaryBadMask (p/Real.sqrt β) B V S ξ u*localWeight β α V S B ξ u)/
      localPartition β α V S B 1≤
      Real.exp (2*β*retainedAction V S B+localEntropy*S.card-p^2*B.card/32) := by
  have h:=local_bad_source hβ hα hα8 ht (div_pos hp (Real.sqrt_pos.mpr hβ)) V S B ξ F hF
  have he : β*(p/Real.sqrt β)^2=p^2 := by
    rw [div_pow,Real.sq_sqrt hβ.le]
    field_simp
  rwa [he] at h

/-- At every flat retained field, including nontrivial flat holonomy, the debit vanishes. -/
theorem flat_local_thermal_bad_source {n : ℕ} {β α t p : ℝ} (hβ : 0<β)
    (hα : 4≤α) (hα8 : α≤8) (ht : t≤1/2) (hp : 0<p)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n)))
    (ξ : RootConfig n) (F : C(S→SU2,ℝ))
    (hF : ∀u,0≤F u ∧ F u≤localAction S B (rootedSection n V (Function.updateFinset ξ S u))) :
    (∫u,Real.exp (t*β*F u)*boundaryBadMask (p/Real.sqrt β) B V S ξ u*localWeight β α V S B ξ u)/
      localPartition β α V S B 1≤Real.exp (localEntropy*S.card-p^2*B.card/32) := by
  simpa only [retainedAction_flat V hV S B,mul_zero,zero_add] using
    local_thermal_bad_source hβ hα hα8 ht hp V S B ξ F hF


lemma actualPartition_split {n : ℕ} (β α : ℝ) (V : Field n)
    (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) (ξ : RootConfig n) :
    boundaryPartition β (α*β) (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S ξ=
      Real.exp (-remoteCost β α V S B ξ)*localPartition β α V S B ξ := by
  simp only [boundaryPartition,actualWeight_split β α V S B ξ,integral_const_mul,localPartition]

/-- The local reference ratio multiplies the actual conditional expectation.
It is not replaced by one or by a bad conditional partition. -/
lemma local_ratio_actual {n : ℕ} (β α : ℝ) (V : Field n)
    (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n)))
    (ξ : RootConfig n) (F : (S→SU2)→ℝ) :
    (localPartition β α V S B ξ/localPartition β α V S B 1)*
      ((∫u,F u*boundaryWeight β (α*β) (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S ξ u)/
        boundaryPartition β (α*β) (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S ξ)=
      (∫u,F u*localWeight β α V S B ξ u)/localPartition β α V S B 1 := by
  rw [←local_expectation_eq_actual β α V S B ξ F]
  field_simp [(localPartition_pos β α V S B ξ).ne',(localPartition_pos β α V S B 1).ne']

/-- A concrete maximal local Wilson source under the actual conditional law.
The exact local reference ratio and the retained-background debit both remain. -/
theorem actual_local_thermal_bad_source {n : ℕ} {β α t p : ℝ} (hβ : 0<β)
    (hα : 4≤α) (hα8 : α≤8) (ht : t≤1/2) (hp : 0<p)
    (V : Field n) (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) (ξ : RootConfig n) :
    (localPartition β α V S B ξ/localPartition β α V S B 1)*
      ((∫u,Real.exp (t*β*localAction S B (rootedSection n V (Function.updateFinset ξ S u)))*
        boundaryBadMask (p/Real.sqrt β) B V S ξ u*
        boundaryWeight β (α*β) (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S ξ u)/
        boundaryPartition β (α*β) (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S ξ)≤
      Real.exp (2*β*retainedAction V S B+localEntropy*S.card-p^2*B.card/32) := by
  rw [local_ratio_actual]
  let F : C(S→SU2,ℝ):=(localAction S B).comp
    ⟨fun u=>rootedSection n V (Function.updateFinset ξ S u),
      (continuous_rootedSection n V).comp (WilsonPinnedIntegral.continuous_updateFinset ξ S)⟩
  exact local_thermal_bad_source hβ hα hα8 ht hp V S B ξ F (fun u=>⟨by
    change 0 ≤ localAction S B (rootedSection n V (Function.updateFinset ξ S u))
    rw [localAction_apply]
    exact sum_nonneg (fun p _=>(potential_bounds _).1),le_rfl⟩)

/-- Parameter calibration for the fixed implementing kernel in a comparable
coupling window. This does not identify later generated priors with Wilson laws. -/
lemma fixed_kernel_calibration {βStart β : ℝ} (hβ : 0<β)
    (hlo : βStart/2≤β) (hhi : β≤βStart) :
    4≤4*βStart/β ∧ 4*βStart/β≤8 ∧ (4*βStart/β)*β=4*βStart := by
  refine ⟨(le_div_iff₀ hβ).mpr (by linarith only [hhi]),
    (div_le_iff₀ hβ).mpr (by linarith only [hlo]),?_⟩
  field_simp

end Mettapedia.QuantumTheory.YangMills.WilsonRegionalLocalCost
