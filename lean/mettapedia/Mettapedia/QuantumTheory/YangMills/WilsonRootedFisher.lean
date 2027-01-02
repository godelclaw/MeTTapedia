import Mettapedia.QuantumTheory.YangMills.WilsonConditionalFisher
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRooted

/-!
# Generated-score variance in independent rooted Haar variables

Fixing output coordinates preserves the normalized product-kernel mixture:
the frozen factors become part of the exact hidden input weight. The rooted
Wilson section also permits an exact factorization, with right-translated
centres and all tree factors retained. The fresh centered Ward estimate
therefore applies in the remaining integrated directions. It does not bound
derivatives in coordinates that have been held fixed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory Finset
open scoped Quaternion InnerProductSpace Topology Classical

namespace Mettapedia.QuantumTheory.YangMills.WilsonRootedFisher
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open WilsonKernelOutputResponse WilsonBlockElimination WilsonGeneratedFisher WilsonConditionalFisher

section Restriction
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Only the indicated output coordinates remain integrated. -/
def patch (P : ι→Prop) [DecidablePred P] (v : ι→SU2) (u : {i // P i}→SU2) : ι→SU2 :=
  fun i=>if hi : P i then u ⟨i,hi⟩ else v i

omit [Fintype ι] [DecidableEq ι] in
@[fun_prop] lemma continuous_patch (P : ι→Prop) [DecidablePred P] (v : ι→SU2) : Continuous (patch P v) :=by
  apply continuous_pi
  intro i
  by_cases hi : P i
  · simpa only [patch,dite_eq_left hi] using continuous_apply (⟨i,hi⟩ : {i // P i})
  · simpa only [patch,dite_eq_right hi] using (continuous_const : Continuous (fun _ : ({i // P i}→SU2)=>v i))

omit [DecidableEq ι] in
lemma productDensity_patch (s : ℝ) (q : ι→ℍ) (P : ι→Prop) [DecidablePred P]
    (v : ι→SU2) (u : {i // P i}→SU2) :
    productDensity s q (patch P v u)=
      productDensity s (fun i : {i // P i}=>q i) u*(∏i : {i // ¬P i},rho s (q i) (v i)) :=by
  unfold productDensity
  rw [←Fintype.prod_subtype_mul_prod_subtype P]
  refine congrArg₂ (fun x y : ℝ => x * y) ?_ ?_
  · apply Finset.prod_congr rfl
    intro i _
    simp only [patch,dite_eq_left i.property]
  · apply Finset.prod_congr rfl
    intro i _
    simp only [patch,dite_eq_right i.property]

/-- Extend an integrated rotation by zero on the frozen exterior. -/
def zeroExtend (P : ι→Prop) [DecidablePred P] (c : {i // P i}→ℝ) : ι→ℝ :=
  fun i=>if hi : P i then c ⟨i,hi⟩ else 0

omit [Fintype ι] [DecidableEq ι] in
lemma patch_rotation (P : ι→Prop) [DecidablePred P] (v : ι→SU2)
    (a : ι→Frame) (c : {i // P i}→ℝ) (t : ℝ) (u : {i // P i}→SU2) :
    patch P v (rotation (fun i : {i // P i}=>a i) c t u)=rotation a (zeroExtend P c) t (patch P v u) :=by
  funext i
  by_cases hi : P i
  · simp only [patch,zeroExtend,rotation,dite_eq_left hi]
  · simp only [patch,zeroExtend,rotation,dite_eq_right hi,zero_mul,flow_zero,one_mul]

omit [Fintype ι] [DecidableEq ι] in
lemma restricted_logDerivative (P : ι→Prop) [DecidablePred P] (v : ι→SU2)
    (a : ι→Frame) (c : {i // P i}→ℝ) (w b : C(ι→SU2,ℝ))
    (hb : LogDerivative a (zeroExtend P c) w b) :
    LogDerivative (fun i : {i // P i}=>a i) c (w.comp ⟨patch P v,continuous_patch P v⟩)
      (b.comp ⟨patch P v,continuous_patch P v⟩) :=by
  intro t u
  have h:=hb t (patch P v u)
  simp_rw [←patch_rotation] at h
  exact h

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [IsProbabilityMeasure μ]

def restrictedCenters (Q : C(X,ι→ℍ)) (P : ι→Prop) : C(X,{i // P i}→ℍ) :=
  ⟨fun x i=>Q x i,by fun_prop⟩

/-- Frozen output factors remain in the actual history weight. -/
def frozenWeight (s : ℝ) (Q : C(X,ι→ℍ)) (W : C(X,ℝ)) (P : ι→Prop) [DecidablePred P]
    (v : ι→SU2) : C(X,ℝ) :=
  W*⟨fun x=>∏i : {i // ¬P i},rho s (Q x i) (v i),by
    apply continuous_finsetProd
    intro i _
    have hp : Continuous (fun x : X => ((s,Q x i),v i)) := by fun_prop
    have h := SU2WilsonAveragedKernel.continuous_rho.comp hp
    exact h⟩

omit [DecidableEq ι] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma frozenWeight_pos (s : ℝ) (Q : C(X,ι→ℍ)) (W : C(X,ℝ)) (hW : ∀x,0<W x)
    (P : ι→Prop) [DecidablePred P] (v : ι→SU2) : ∀x,0<frozenWeight s Q W P v x :=
  fun x=>mul_pos (hW x) (Finset.prod_pos (fun _ _=>rho_pos _ _ _))

omit [DecidableEq ι] [Nonempty X] [SecondCountableTopology X] in
/-- Restriction is an equality of unnormalized densities, so no denominator is lost. -/
theorem generatedWeight_patch (s : ℝ) (Q : C(X,ι→ℍ)) (W : C(X,ℝ))
    (P : ι→Prop) [DecidablePred P] (v : ι→SU2) :
    (generatedWeight μ s Q W).comp ⟨patch P v,continuous_patch P v⟩=
      generatedWeight μ s (restrictedCenters Q P) (frozenWeight s Q W P v) :=by
  ext u
  change (∫x,W x*productDensity s (Q x) (patch P v u) ∂μ)=
    ∫x,frozenWeight s Q W P v x*productDensity s (restrictedCenters Q P x) u ∂μ
  simp_rw [productDensity_patch]
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by dsimp only [frozenWeight,restrictedCenters,ContinuousMap.mul_apply,ContinuousMap.coe_mk];ring)

/-- The variance estimate remains fresh after arbitrary exterior output values
are frozen. Its rotations act only on the integrated coordinates. -/
theorem restricted_context_variance_le {s : ℝ} (hs : 0≤s) (Q : C(X,ι→ℍ)) (hQ : ∀x i,‖Q x i‖≤1)
    (W : C(X,ℝ)) (hW : ∀x,0<W x) (P : ι→Prop) [DecidablePred P] (v : ι→SU2)
    (a : {i // P i}→Frame) (c : {i // P i}→ℝ)
    (w b : C({i // P i}→SU2,ℝ)) (hw : ∀u,0<w u) (hb : LogDerivative a c w b) :
    let F:=(generatedWeight μ s Q W).comp ⟨patch P v,continuous_patch P v⟩
    contextScoreVariance F w a c≤2*s*(∑i,c i^2)+covariance volume (F*w) b b :=by
  dsimp only
  rw [generatedWeight_patch]
  exact generated_context_variance_le μ hs (restrictedCenters Q P) (fun x i=>hQ x i)
    (frozenWeight s Q W P v) (frozenWeight_pos s Q W hW P v) a c w b hw hb
end Restriction

open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonAveragedRooted
open SU2WilsonAveragedBlock SU2WilsonAveragedPaths

/-- Each independent root is represented by exactly one non-tree fine link. -/
def freeLink (n : ℕ) : RootIndex n→Link 4 (doubleIndex n)
  | .inl l=>blockEdge l 1
  | .inr l=>l.val.val

def rootReference (n : ℕ) (V : Field n) : RootConfig n
  | .inl l=>V l
  | .inr l=>SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n V l

lemma rootedSection_freeLink (n : ℕ) (V : Field n) (u : RootConfig n) (i : RootIndex n) :
    rootedSection n V u (freeLink n i)=u i*rootReference n V i :=by
  rcases i with l|l
  · simp only [rootedSection,freeLink,rootReference,SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,
      SU2WilsonAssembly.ScaleTwo.chart_second,SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first,
      Pi.one_apply,inv_one,one_mul,Pi.mul_apply]
  · simp only [rootedSection,freeLink,rootReference,SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,
      SU2WilsonAssembly.ScaleTwo.chart_unused,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_cotree n (1,1) _ l.val l.property,Pi.mul_apply]

lemma rho_right_reference (s : ℝ) (q : ℍ) (r u : SU2) :
    rho s q (u*r)=rho s (frame 1 r q) u :=by
  simpa only [one_mul,mul_inv_cancel_right] using (rho_frame s 1 r (u*r) q).symm

/-- The exact fixed tree factors, retained in the hidden prior. -/
def treeFactor (n : ℕ) (s : ℝ) (q : Link 4 (doubleIndex n)→ℍ) : ℝ :=
  (∏l : Link 4 n,rho s (q (blockEdge l 0)) 1)*
    (∏l : SU2WilsonAssembly.ScaleTwo.TreeGauge.TreeUnusedLink n,rho s (q l.val.val) 1)

def rootedCenters (n : ℕ) (V : Field n) (q : Link 4 (doubleIndex n)→ℍ) : RootIndex n→ℍ :=
  fun i=>frame 1 (rootReference n V i) (q (freeLink n i))

lemma norm_rootedCenters (n : ℕ) (V : Field n) (q : Link 4 (doubleIndex n)→ℍ) (i : RootIndex n) :
    ‖rootedCenters n V q i‖=‖q (freeLink n i)‖ :=(frame 1 (rootReference n V i)).norm_map _

@[fun_prop] lemma continuous_treeFactor (n : ℕ) (s : ℝ) : Continuous (treeFactor n s) :=by
  have hh (e : Link 4 (doubleIndex n)) : Continuous (fun q : Link 4 (doubleIndex n)→ℍ=>rho s (q e) 1):=by
    have hp : Continuous (fun q : Link 4 (doubleIndex n)→ℍ=>((s,q e),(1 : SU2))):=by fun_prop
    convert! SU2WilsonAveragedKernel.continuous_rho.comp hp using 1
  apply Continuous.mul
  · exact continuous_finsetProd _ (fun l _=>hh (blockEdge l 0))
  · exact continuous_finsetProd _ (fun l _=>hh l.val.val)

@[fun_prop] lemma continuous_rootedCenters (n : ℕ) (V : Field n) : Continuous (rootedCenters n V) :=by
  apply continuous_pi
  intro i
  exact (frame 1 (rootReference n V i)).continuous.comp (continuous_apply (freeLink n i))

lemma treeFactor_pos (n : ℕ) (s : ℝ) (q : Link 4 (doubleIndex n)→ℍ) : 0<treeFactor n s q :=
  mul_pos (Finset.prod_pos (fun _ _=>rho_pos _ _ _)) (Finset.prod_pos (fun _ _=>rho_pos _ _ _))

/-- The rooted section preserves an exact product-kernel mixture, including
all fixed tree factors and all right-frame normalizers. -/
theorem productDensity_rootedSection (n : ℕ) (s : ℝ) (q : Link 4 (doubleIndex n)→ℍ)
    (V : Field n) (u : RootConfig n) :
    productDensity s q (rootedSection n V u)=treeFactor n s q*productDensity s (rootedCenters n V q) u :=by
  unfold productDensity
  rw [←(blockIndexEquiv 4 n).prod_comp]
  simp only [Fintype.prod_sum_type,blockIndexEquiv_first,blockIndexEquiv_second,blockIndexEquiv_unused]
  rw [←Fintype.prod_subtype_mul_prod_subtype (fun l : UnusedLink 4 n=>IsTree l.val)]
  have h1 (l : Link 4 n) : rootedSection n V u (blockEdge l 0)=1:=by
    simp only [rootedSection,SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,
      SU2WilsonAssembly.ScaleTwo.chart_first,SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first,Pi.one_apply]
  have hT (l : SU2WilsonAssembly.ScaleTwo.TreeGauge.TreeUnusedLink n) : rootedSection n V u l.val.val=1:=
    SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField_tree n _ _ _ l.property
  have h2 (l : Link 4 n) : rho s (q (blockEdge l 1)) (rootedSection n V u (blockEdge l 1))=
      rho s (rootedCenters n V q (.inl l)) (u (.inl l)):=by
    rw [show blockEdge l 1=freeLink n (.inl l) from rfl,rootedSection_freeLink,rho_right_reference];rfl
  have hC (l : SU2WilsonAssembly.ScaleTwo.TreeGauge.CoTreeLink n) : rho s (q l.val.val) (rootedSection n V u l.val.val)=
      rho s (rootedCenters n V q (.inr l)) (u (.inr l)):=by
    rw [show l.val.val=freeLink n (.inr l) from rfl,rootedSection_freeLink,rho_right_reference];rfl
  simp_rw [h1,hT,h2,hC]
  unfold treeFactor
  ring

section RootMixtures
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [IsProbabilityMeasure μ]

def rootedCentersMap (n : ℕ) (V : Field n) (Q : C(X,Link 4 (doubleIndex n)→ℍ)) : C(X,RootIndex n→ℍ) :=
  ⟨fun x=>rootedCenters n V (Q x),(continuous_rootedCenters n V).comp Q.continuous⟩

def rootedInputWeight (n : ℕ) (s : ℝ) (Q : C(X,Link 4 (doubleIndex n)→ℍ)) (W : C(X,ℝ)) : C(X,ℝ) :=
  W*⟨fun x=>treeFactor n s (Q x),(continuous_treeFactor n s).comp Q.continuous⟩

omit [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma rootedInputWeight_pos (n : ℕ) (s : ℝ) (Q : C(X,Link 4 (doubleIndex n)→ℍ))
    (W : C(X,ℝ)) (hW : ∀x,0<W x) : ∀x,0<rootedInputWeight n s Q W x :=
  fun x=>mul_pos (hW x) (treeFactor_pos n s (Q x))

omit [Nonempty X] [SecondCountableTopology X] in
/-- The root restriction is the exact previous generated density, with all
fixed tree factors absorbed into the actual earlier-history weight. -/
theorem generatedWeight_rootedSection (n : ℕ) (s : ℝ) (Q : C(X,Link 4 (doubleIndex n)→ℍ))
    (W : C(X,ℝ)) (V : Field n) :
    (generatedWeight μ s Q W).comp ⟨rootedSection n V,continuous_rootedSection n V⟩=
      generatedWeight μ s (rootedCentersMap n V Q) (rootedInputWeight n s Q W) :=by
  ext u
  change (∫x,W x*productDensity s (Q x) (rootedSection n V u) ∂μ)=
    ∫x,rootedInputWeight n s Q W x*productDensity s (rootedCentersMap n V Q x) u ∂μ
  simp_rw [productDensity_rootedSection]
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by
    dsimp only [rootedInputWeight,rootedCentersMap,ContinuousMap.mul_apply,ContinuousMap.coe_mk]
    ring)

/-- A fresh root-score estimate, before any assertion about fixed-direction
responses or a positive signed Hessian reserve. -/
theorem rooted_context_variance_le {s : ℝ} (hs : 0≤s) (n : ℕ)
    (Q : C(X,Link 4 (doubleIndex n)→ℍ)) (hQ : ∀x l,‖Q x l‖≤1)
    (W : C(X,ℝ)) (hW : ∀x,0<W x) (V : Field n)
    (a : RootIndex n→Frame) (c : RootIndex n→ℝ)
    (w b : C(RootConfig n,ℝ)) (hw : ∀u,0<w u) (hb : LogDerivative a c w b) :
    let F:=(generatedWeight μ s Q W).comp ⟨rootedSection n V,continuous_rootedSection n V⟩
    contextScoreVariance F w a c≤2*s*(∑i,c i^2)+covariance volume (F*w) b b :=by
  dsimp only
  rw [generatedWeight_rootedSection]
  exact generated_context_variance_le μ hs (rootedCentersMap n V Q)
    (fun x i=>(norm_rootedCenters n V (Q x) i).trans_le (hQ x (freeLink n i)))
    (rootedInputWeight n s Q W) (rootedInputWeight_pos n s Q W hW) a c w b hw hb

/-- Arbitrary exterior rooted values are frozen in the hidden weight, while
only the selected integrated roots are differentiated. -/
theorem rooted_restricted_variance_le {s : ℝ} (hs : 0≤s) (n : ℕ)
    (Q : C(X,Link 4 (doubleIndex n)→ℍ)) (hQ : ∀x l,‖Q x l‖≤1)
    (W : C(X,ℝ)) (hW : ∀x,0<W x) (V : Field n)
    (P : RootIndex n→Prop) [DecidablePred P] (v : RootConfig n)
    (a : {i // P i}→Frame) (c : {i // P i}→ℝ)
    (w b : C({i // P i}→SU2,ℝ)) (hw : ∀u,0<w u) (hb : LogDerivative a c w b) :
    let F:=((generatedWeight μ s Q W).comp ⟨rootedSection n V,continuous_rootedSection n V⟩).comp
      ⟨patch P v,continuous_patch P v⟩
    contextScoreVariance F w a c≤2*s*(∑i,c i^2)+covariance volume (F*w) b b :=by
  dsimp only
  rw [generatedWeight_rootedSection]
  exact restricted_context_variance_le μ hs (rootedCentersMap n V Q)
    (fun x i=>(norm_rootedCenters n V (Q x) i).trans_le (hQ x (freeLink n i)))
    (rootedInputWeight n s Q W) (rootedInputWeight_pos n s Q W hW) P v a c w b hw hb
end RootMixtures

/-- Root frames on free fine links. The values on fixed tree links are irrelevant. -/
def fineFrames (n : ℕ) (a : RootIndex n→Frame) (e : Link 4 (doubleIndex n)) : Frame :=
  match (blockIndexEquiv 4 n).symm e with
  | .inl (.inl l)=>a (.inl l)
  | .inl (.inr l)=>a (.inl l)
  | .inr l=>if hl : IsTree l.val then a (.inl (0,0)) else a (.inr ⟨l,hl⟩)

/-- Tree links are held fixed; each free coefficient occurs exactly once. -/
def fineCoefficients (n : ℕ) (c : RootIndex n→ℝ) (e : Link 4 (doubleIndex n)) : ℝ :=
  match (blockIndexEquiv 4 n).symm e with
  | .inl (.inl _)=>0
  | .inl (.inr l)=>c (.inl l)
  | .inr l=>if hl : IsTree l.val then 0 else c (.inr ⟨l,hl⟩)

/-- Root rotations are literal fine-link rotations with zero tree coefficients. -/
theorem rootedSection_rotation (n : ℕ) (V : Field n) (a : RootIndex n→Frame) (c : RootIndex n→ℝ)
    (t : ℝ) (u : RootConfig n) :
    rootedSection n V (rotation a c t u)=rotation (fineFrames n a) (fineCoefficients n c) t (rootedSection n V u) :=by
  funext e
  obtain ⟨z,rfl⟩:=(blockIndexEquiv 4 n).surjective e
  simp only [rotation,fineFrames,fineCoefficients,Equiv.symm_apply_apply]
  rcases z with (l|l)|l
  · simp only [zero_mul,flow_zero,one_mul,
      blockIndexEquiv_first,rootedSection,SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,
      SU2WilsonAssembly.ScaleTwo.chart_first,SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first,Pi.one_apply]
  · simp only [blockIndexEquiv_second,
      rootedSection,SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_second,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first,Pi.one_apply,inv_one,one_mul,Pi.mul_apply,rotation,mul_assoc]
  · by_cases hl : IsTree l.val
    · simp only [dite_eq_left hl,zero_mul,flow_zero,
        one_mul,blockIndexEquiv_unused,rootedSection,SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,
        SU2WilsonAssembly.ScaleTwo.chart_unused,SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_tree n (1,1) _ l hl,Pi.one_apply]
    · simp only [dite_eq_right hl,
        blockIndexEquiv_unused,rootedSection,SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,
        SU2WilsonAssembly.ScaleTwo.chart_unused,SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_cotree n (1,1) _ l hl,
        Pi.mul_apply,rotation,mul_assoc]

open WilsonKernelInputResponse

def rootedRowWeight (n : ℕ) (s : ℝ) (V : Field n) : C(RootConfig n,ℝ) :=
  (rowWeight n s V).comp ⟨rootedSection n V,continuous_rootedSection n V⟩

def rootedInputScore (n : ℕ) (s : ℝ) (V : Field n) (a : RootIndex n→Frame) (c : RootIndex n→ℝ) : C(RootConfig n,ℝ) :=
  (inputScore n s V (fineFrames n a) (fineCoefficients n c)).comp ⟨rootedSection n V,continuous_rootedSection n V⟩

lemma rooted_logDerivative (n : ℕ) (s : ℝ) (V : Field n) (a : RootIndex n→Frame) (c : RootIndex n→ℝ) :
    LogDerivative a c (rootedRowWeight n s V) (rootedInputScore n s V a c) :=by
  intro t u
  have h:=hasDerivAt_rowWeight n s V (fineFrames n a) (fineCoefficients n c) (rootedSection n V u) t
  simp_rw [←rootedSection_rotation] at h
  exact h

/-- The next context and its derivative are the actual ordered-path kernel,
including the derivative of each Haar normalizer. -/
theorem actual_rooted_variance_le {s : ℝ} (hs : 0≤s) (n : ℕ)
    (W : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hW : ∀U,0<W U)
    (V : Field n) (a : RootIndex n→Frame) (c : RootIndex n→ℝ) :
    let F:=(coarseDensity (doubleIndex n) s W).comp ⟨rootedSection n V,continuous_rootedSection n V⟩
    contextScoreVariance F (rootedRowWeight n s V) a c≤2*s*(∑i,c i^2)+
      covariance volume (F*rootedRowWeight n s V) (rootedInputScore n s V a c) (rootedInputScore n s V a c) :=
  rooted_context_variance_le volume hs n (actualCenters (doubleIndex n)) (fun U l=>norm_mean_le U l)
    W hW V a c (rootedRowWeight n s V) (rootedInputScore n s V a c)
    (fun _=>rowWeight_pos n s V _) (rooted_logDerivative n s V a c)

/-- The root variance reduction uses only the last preceding kernel at every
nonempty actual depth, with the same uncharged next-kernel forcing. -/
theorem chain_rooted_variance_le {s : ℝ} (hs : 0≤s) (n : ℕ) : ∀j
    (W : C(Field (scaleIndex (doubleIndex n) (j+1)),ℝ)) (_hW : ∀U,0<W U)
    (V : Field n) (a : RootIndex n→Frame) (c : RootIndex n→ℝ),
    let F:=(SU2WilsonAveragedChain.density (doubleIndex n) s (j+1) W).comp
      ⟨rootedSection n V,continuous_rootedSection n V⟩
    contextScoreVariance F (rootedRowWeight n s V) a c≤2*s*(∑i,c i^2)+
      covariance volume (F*rootedRowWeight n s V) (rootedInputScore n s V a c) (rootedInputScore n s V a c) :=by
  intro j
  induction j with
  | zero=>intro W hW V a c;exact actual_rooted_variance_le hs n W hW V a c
  | succ j ih=>
    intro W hW V a c
    exact ih (coarseDensity (scaleIndex (doubleIndex n) (j+1)) s W) (coarseDensity_pos _ _ W hW) V a c

/-- Arbitrarily frozen exterior roots retain the actual next context and its
actual input derivative. Only the remaining Haar variables are rotated. -/
theorem actual_rooted_restricted_variance_le {s : ℝ} (hs : 0≤s) (n : ℕ)
    (W : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hW : ∀U,0<W U)
    (V : Field n) (P : RootIndex n→Prop) [DecidablePred P] (v : RootConfig n)
    (a : RootIndex n→Frame) (c : {i // P i}→ℝ) :
    let e : C({i // P i}→SU2,RootConfig n):=⟨patch P v,continuous_patch P v⟩
    let F:=((coarseDensity (doubleIndex n) s W).comp ⟨rootedSection n V,continuous_rootedSection n V⟩).comp e
    let w:=(rootedRowWeight n s V).comp e
    let b:=(rootedInputScore n s V a (zeroExtend P c)).comp e
    contextScoreVariance F w (fun i : {i // P i}=>a i) c≤2*s*(∑i,c i^2)+covariance volume (F*w) b b :=by
  dsimp only
  exact rooted_restricted_variance_le volume hs n (actualCenters (doubleIndex n)) (fun U l=>norm_mean_le U l)
    W hW V P v (fun i : {i // P i}=>a i) c _ _ (fun _=>rowWeight_pos n s V _)
    (restricted_logDerivative P v a c _ _ (rooted_logDerivative n s V a (zeroExtend P c)))

/-- Restriction commutes with every actual finite earlier chain. The fresh
coefficient depends on s, not on the depth or the frozen exterior values. -/
theorem chain_rooted_restricted_variance_le {s : ℝ} (hs : 0≤s) (n : ℕ) : ∀j
    (W : C(Field (scaleIndex (doubleIndex n) (j+1)),ℝ)) (_hW : ∀U,0<W U)
    (V : Field n) (P : RootIndex n→Prop) [DecidablePred P] (v : RootConfig n)
    (a : RootIndex n→Frame) (c : {i // P i}→ℝ),
    let e : C({i // P i}→SU2,RootConfig n):=⟨patch P v,continuous_patch P v⟩
    let F:=((SU2WilsonAveragedChain.density (doubleIndex n) s (j+1) W).comp
      ⟨rootedSection n V,continuous_rootedSection n V⟩).comp e
    let w:=(rootedRowWeight n s V).comp e
    let b:=(rootedInputScore n s V a (zeroExtend P c)).comp e
    contextScoreVariance F w (fun i : {i // P i}=>a i) c≤2*s*(∑i,c i^2)+covariance volume (F*w) b b :=by
  intro j
  induction j with
  | zero=>intro W hW V P _ v a c;exact actual_rooted_restricted_variance_le hs n W hW V P v a c
  | succ j ih=>
    intro W hW V P _ v a c
    exact ih (coarseDensity (scaleIndex (doubleIndex n) (j+1)) s W) (coarseDensity_pos _ _ W hW) V P v a c

/-- The actual Wilson family has the same fresh thermal coefficient after
arbitrary roots are frozen. The forcing variance is still explicit. -/
theorem wilson_rooted_restricted_variance_thermal {β₀ β : ℝ} (hβ₀ : 0≤β₀) (hβ : β₀/2≤β)
    (n j : ℕ) (V : Field n) (P : RootIndex n→Prop) [DecidablePred P] (v : RootConfig n)
    (a : RootIndex n→Frame) (c : {i // P i}→ℝ) :
    let e : C({i // P i}→SU2,RootConfig n):=⟨patch P v,continuous_patch P v⟩
    let F:=((SU2WilsonAveragedChain.density (doubleIndex n) (4*β₀) (j+1)
      (SU2WilsonAveragedBlock.wilsonDensity (scaleIndex (doubleIndex n) j) β₀)).comp
        ⟨rootedSection n V,continuous_rootedSection n V⟩).comp e
    let w:=(rootedRowWeight n (4*β₀) V).comp e
    let b:=(rootedInputScore n (4*β₀) V a (zeroExtend P c)).comp e
    contextScoreVariance F w (fun i : {i // P i}=>a i) c≤16*β*(∑i,c i^2)+covariance volume (F*w) b b :=by
  dsimp only
  have h:=chain_rooted_restricted_variance_le (s:=4*β₀) (by positivity) n j
    (SU2WilsonAveragedBlock.wilsonDensity (scaleIndex (doubleIndex n) j) β₀)
    (SU2WilsonAveragedBlock.wilsonDensity_pos _ _) V P v a c
  have hc : 2*(4*β₀)≤16*β:=by linarith only [hβ]
  have hm : 2*(4*β₀)*(∑i,c i^2)≤16*β*(∑i,c i^2):=
    mul_le_mul_of_nonneg_right hc (sum_nonneg (fun _ _=>sq_nonneg _))
  linarith only [h,hm]

/-- Exact normalization of the rooted conditional law for gauge-fixed marks.
The context is the actual next kernel, with every normalizer retained. -/
theorem conditional_expectation_rooted (n : ℕ) (s : ℝ) (F H : C(Field (doubleIndex n),ℝ))
    (hF : ∀U,F (gaugeFix U)=F U) (hH : ∀U,H (gaugeFix U)=H U) (V : Field n) :
    expectation volume (F*rowWeight n s V) H=
      expectation volume ((F.comp ⟨rootedSection n V,continuous_rootedSection n V⟩)*rootedRowWeight n s V)
        (H.comp ⟨rootedSection n V,continuous_rootedSection n V⟩) :=by
  have hw (U : Field (doubleIndex n)) : rowWeight n s V (gaugeFix U)=rowWeight n s V U:=
    SU2WilsonAveragedGauge.density_gaugeFix n s V U
  have hD (U : Field (doubleIndex n)) : (F*rowWeight n s V) (gaugeFix U)=(F*rowWeight n s V) U:=by
    simp only [ContinuousMap.mul_apply,hF,hw]
  have hDH (U : Field (doubleIndex n)) : ((F*rowWeight n s V)*H) (gaugeFix U)=((F*rowWeight n s V)*H) U:=by
    rw [ContinuousMap.mul_apply,hD,hH];rfl
  exact congrArg₂ (fun x y : ℝ=>x/y) (integral_rootedSection n V _ hDH) (integral_rootedSection n V _ hD)

end Mettapedia.QuantumTheory.YangMills.WilsonRootedFisher
