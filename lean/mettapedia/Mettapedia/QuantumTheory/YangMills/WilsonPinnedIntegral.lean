import Mettapedia.QuantumTheory.YangMills.WilsonSeparatedBoundaryResponse
import Mettapedia.ProbabilityTheory.ConditionalMoments

/-!
# Fixed-boundary integrals without dummy variables

Replacing held coordinates inside the plaquette potentials is exactly
integration over the complementary link variables. The unused held-coordinate
probability factors integrate to one. This identifies the boundary response
with the original interior-only partition function.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped Topology Classical

namespace Mettapedia.QuantumTheory.YangMills.WilsonPinnedIntegral
open StrongCouplingCrossing InhomogeneousWilsonCrossing WilsonLocalResponse
open WilsonSeparatedBoundaryResponse WilsonBoundaryResponse

variable {X E : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace E]

/-- Assemble prescribed boundary values with the remaining interior variables. -/
def fill (held : Finset X) (b : X → E) (i : {x // x ∉ held} → E) : X → E :=
  fun x => if h : x ∈ held then b x else i ⟨x, h⟩

def pin (held : Finset X) (b ω : X → E) : X → E :=
  fun x => if x ∈ held then b x else ω x

@[simp] theorem pin_pin (held : Finset X) (b ω : X → E) :
    pin held b (pin held b ω) = pin held b ω := by
  funext x
  by_cases hx : x ∈ held <;> simp [pin, hx]

omit [Fintype X] [MeasurableSpace E] in
lemma pin_inter (S T : Finset X) (b v w : X → E) :
    pin S (pin T b v) w=pin (S∩T) b (pin S v w) := by
  funext x
  by_cases hs : x∈S <;> by_cases ht : x∈T <;> simp [pin,hs,ht]


lemma pin_insert_zero {X E : Type*} [DecidableEq X] [AddZeroClass E]
    (K : Finset X) (b : X → E) {j : X} (hj : j∉K) :
    pin (insert j K) b 0=pin K b 0+Pi.single j (b j) := by
  funext l
  by_cases hl : l=j
  · subst l;simp [pin,hj]
  · by_cases hk : l∈K <;> simp [pin,hl,hk]


/-- Coordinate masks associated with an explicit finite ordering. -/
def orderedPrefix {X : Type*} [Fintype X] (e : X ≃ Fin (Fintype.card X)) (i : ℕ) : Finset X :=
  Finset.univ.filter (fun x => (e x).val < i)

@[simp] lemma orderedPrefix_zero {X : Type*} [Fintype X]
    (e : X ≃ Fin (Fintype.card X)) : orderedPrefix e 0=∅ := by
  simp [orderedPrefix]
@[simp] lemma orderedPrefix_card {X : Type*} [Fintype X]
    (e : X ≃ Fin (Fintype.card X)) : orderedPrefix e (Fintype.card X)=Finset.univ := by
  ext x
  simp [orderedPrefix]
lemma orderedPrefix_succ {X : Type*} [Fintype X] [DecidableEq X]
    (e : X ≃ Fin (Fintype.card X)) (i : Fin (Fintype.card X)) :
    orderedPrefix e (i.val+1)=insert (e.symm i) (orderedPrefix e i.val) := by
  ext x
  have he : x=e.symm i ↔ (e x).val=i.val := by
    rw [Equiv.eq_symm_apply]
    exact Fin.ext_iff
  simp only [orderedPrefix,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,he]
  omega
lemma orderedPrefix_not_mem {X : Type*} [Fintype X]
    (e : X ≃ Fin (Fintype.card X)) (i : Fin (Fintype.card X)) :
    e.symm i∉orderedPrefix e i.val := by simp [orderedPrefix]

/-- Exact finite telescoping; no approximation or interaction truncation. -/
theorem sum_ordered_increments {X : Type*} [Fintype X] [DecidableEq X]
    (e : X ≃ Fin (Fintype.card X)) (F : Finset X → ℝ) :
    (∑i : Fin (Fintype.card X), (F (insert (e.symm i) (orderedPrefix e i.val)) - F (orderedPrefix e i.val)))=
      F Finset.univ-F ∅ := by
  have h : (∑i : Fin (Fintype.card X), (F (orderedPrefix e (i.val+1)) - F (orderedPrefix e i.val)))=
      F (orderedPrefix e (Fintype.card X))-F (orderedPrefix e 0) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => F (orderedPrefix e (k+1))-F (orderedPrefix e k))]
    exact Finset.sum_range_sub (fun k => F (orderedPrefix e k)) _
  simpa only [orderedPrefix_succ,orderedPrefix_card,orderedPrefix_zero] using h


/-- A smaller prescribed boundary can be imposed before or after selecting
the random coordinates of a larger boundary. -/
theorem pin_nested {S T : Finset X} (hTS : T ⊆ S) (b ω ω' : X → E) :
    pin S (pin T b ω) ω' = pin T b (pin S ω ω') := by
  funext x
  by_cases hx : x ∈ T
  · simp [pin, hx, hTS hx]
  · by_cases hs : x ∈ S <;> simp [pin, hx, hs]

/-- Selecting coordinates from two independent product laws retains the
specified reference law at each coordinate. -/
theorem measurePreserving_pin_pi (μ ν : X → Measure E)
    [∀x,IsProbabilityMeasure (μ x)] [∀x,IsProbabilityMeasure (ν x)] (held : Finset X) :
    MeasurePreserving (fun p : (X → E) × (X → E) => pin held p.1 p.2)
      ((Measure.pi μ).prod (Measure.pi ν))
      (Measure.pi fun x : X => if x∈held then μ x else ν x) := by
  let f : X → E × E → E := fun x p => if x∈held then p.1 else p.2
  have hf (x : X) : MeasurePreserving (f x) ((μ x).prod (ν x)) (if x∈held then μ x else ν x) := by
    by_cases hx : x∈held
    · simpa only [f,hx,↓reduceIte] using (measurePreserving_fst (μ := μ x) (ν := ν x))
    · simpa only [f,hx,↓reduceIte] using (measurePreserving_snd (μ := μ x) (ν := ν x))
  have hp := measurePreserving_pi (fun x : X => (μ x).prod (ν x))
    (fun x : X => if x∈held then μ x else ν x) hf
  exact hp.comp (measurePreserving_arrowProdEquivProdArrow E E X μ ν).symm
theorem measurePreserving_pin_mixed (μ₀ ν₀ : Measure E)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀] (held : Finset X) :
    MeasurePreserving (fun p : (X → E) × (X → E) ↦ pin held p.1 p.2)
      ((Measure.pi fun _ : X ↦ μ₀).prod (Measure.pi fun _ : X ↦ ν₀))
      (Measure.pi fun x : X ↦ if x∈held then μ₀ else ν₀) := by
  exact measurePreserving_pin_pi (fun _ : X => μ₀) (fun _ : X => ν₀) held

/-- Selecting each coordinate from one of two independent product fields
preserves the product probability law. No group structure is needed. -/
theorem measurePreserving_pin (ν₀ : Measure E) [IsProbabilityMeasure ν₀] (held : Finset X) :
    MeasurePreserving (fun p : (X → E) × (X → E) ↦ pin held p.1 p.2)
      ((Measure.pi fun _ : X ↦ ν₀).prod (Measure.pi fun _ : X ↦ ν₀))
      (Measure.pi fun _ : X ↦ ν₀) := by
  simpa only [ite_self] using measurePreserving_pin_mixed ν₀ ν₀ held

/-- Exact equality of the two integration conventions, for an arbitrary
integrand and any probability law on each link. -/
theorem integral_pin (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (held : Finset X) (b : X → E) (F : (X → E) → ℝ) :
    (∫ ω, F (pin held b ω) ∂Measure.pi (fun _ : X => ν₀)) =
      ∫ i, F (fill held b i) ∂Measure.pi (fun _ : {x // x ∉ held} => ν₀) := by
  letI : Fintype {x : X // x ∈ held} := Subtype.fintype (fun x => x ∈ held)
  have h := (measurePreserving_piEquivPiSubtypeProd (fun _ : X => ν₀)
    (fun x => x ∈ held)).symm.integral_comp' (fun ω => F (pin held b ω))
  rw [← h]
  have heq : (fun p : (held → E) × ({x // x ∉ held} → E) =>
      F (pin held b ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : X => E)
        (fun x => x ∈ held)).symm p))) = fun p => F (fill held b p.2) := by
    funext p
    apply congrArg F
    funext x
    by_cases hx : x ∈ held <;>
      simp [pin, fill, MeasurableEquiv.piEquivPiSubtypeProd,
        Equiv.piEquivPiSubtypeProd_symm_apply, hx]
  rw [heq]
  simpa using (integral_fun_snd
    (μ := Measure.pi (fun _ : {x : X // x ∈ held} => ν₀))
    (ν := Measure.pi (fun _ : {x // x ∉ held} => ν₀))
    (fun i => F (fill held b i)))

omit [Fintype X] [MeasurableSpace E] in
lemma dependsOn_updateFinset (s S : Finset X) (b : X → E) (F : (X → E) → ℝ)
    (hF : WilsonLocalResponse.DependsOn S F) :
    _root_.DependsOn (fun A : s → E => F (Function.updateFinset b s A))
      ((Finset.univ.filter (fun j : s => j.val∈S) : Finset s) : Set s) := by
  intro A A' hA
  apply hF
  intro i hi
  by_cases hs : i∈s
  · simp only [Function.updateFinset,dite_eq_left hs]
    exact hA ⟨i,hs⟩ (by simp [hi] : (⟨i,hs⟩ : s)∈(Finset.univ.filter (fun j : s => j.val∈S) : Finset s))
  · simp only [Function.updateFinset,dite_eq_right hs]


section ReplicaExchange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open WilsonLocalResponse

/-- Exchange the two replicas only on a prescribed coordinate set. -/
def replicaSwapMap (S : Finset X) (p : (X → E) × (X → E)) : (X → E) × (X → E) :=
  (pin S p.2 p.1,pin S p.1 p.2)
omit [Fintype X] [MeasurableSpace E] in
lemma replicaSwapMap_involutive (S : Finset X) : Function.Involutive (replicaSwapMap (E := E) S) := by
  intro p
  apply Prod.ext <;> funext x <;> by_cases h : x∈S <;> simp [replicaSwapMap,pin,h]
omit [Fintype X] in
lemma measurable_replicaSwapMap (S : Finset X) : Measurable (replicaSwapMap (E := E) S) := by
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro x
    by_cases h : x∈S
    · simpa only [replicaSwapMap,pin,ite_eq_left h,Function.comp_def] using (measurable_pi_apply x).comp measurable_snd
    · simpa only [replicaSwapMap,pin,ite_eq_right h,Function.comp_def] using (measurable_pi_apply x).comp measurable_fst
  · apply measurable_pi_lambda
    intro x
    by_cases h : x∈S
    · simpa only [replicaSwapMap,pin,ite_eq_left h,Function.comp_def] using (measurable_pi_apply x).comp measurable_fst
    · simpa only [replicaSwapMap,pin,ite_eq_right h,Function.comp_def] using (measurable_pi_apply x).comp measurable_snd

def replicaSwap (S : Finset X) : ((X → E) × (X → E)) ≃ᵐ ((X → E) × (X → E)) where
  toFun := replicaSwapMap S
  invFun := replicaSwapMap S
  left_inv := replicaSwapMap_involutive S
  right_inv := replicaSwapMap_involutive S
  measurable_toFun := measurable_replicaSwapMap S
  measurable_invFun := measurable_replicaSwapMap S

/-- The exchange preserves the exact product reference measure. -/
theorem measurePreserving_replicaSwap (ν : Measure E) [IsProbabilityMeasure ν] (S : Finset X) :
    MeasurePreserving (replicaSwap (E := E) S)
      ((Measure.pi (fun _ : X => ν)).prod (Measure.pi (fun _ : X => ν)))
      ((Measure.pi (fun _ : X => ν)).prod (Measure.pi (fun _ : X => ν))) := by
  let f : X → E × E → E × E := fun x p => if x∈S then p.swap else p
  have hf (x : X) : MeasurePreserving (f x) (ν.prod ν) (ν.prod ν) := by
    by_cases h : x∈S
    · simpa only [f,ite_eq_left h] using Measure.measurePreserving_swap (μ := ν) (ν := ν)
    · change MeasurePreserving (fun p : E × E => if x∈S then p.swap else p) _ _
      simp only [ite_eq_right h]
      set_option backward.isDefEq.respectTransparency true in
        exact MeasurePreserving.id (ν.prod ν)
  have hp := measurePreserving_pi (fun _ : X => ν.prod ν) (fun _ : X => ν.prod ν) hf
  have he := measurePreserving_arrowProdEquivProdArrow E E X (fun _ => ν) (fun _ => ν)
  have h := he.comp (hp.comp he.symm)
  convert h using 1
  funext p
  apply Prod.ext <;> funext x <;> by_cases hx : x∈S <;>
    simp [replicaSwap,replicaSwapMap,pin,f,hx,MeasurableEquiv.arrowProdEquivProdArrow,Equiv.arrowProdEquivProdArrow]

omit [Fintype X] [MeasurableSpace E] in
lemma dependsOn_pin_of_subset {S T : Finset X} {F : (X → E) → ℝ}
    (hF : DependsOn T F) (hTS : T⊆S) (b u : X → E) : F (pin S b u)=F b :=
  hF _ _ (fun x hx => by simp only [pin,ite_eq_left (hTS hx)])
omit [Fintype X] [MeasurableSpace E] in
lemma dependsOn_pin_of_disjoint {S T : Finset X} {F : (X → E) → ℝ}
    (hF : DependsOn T F) (hTS : Disjoint T S) (b u : X → E) : F (pin S b u)=F u :=
  hF _ _ (fun x hx => by simp only [pin,ite_eq_right (Finset.disjoint_left.mp hTS hx)])

/-- A supported replica-pair factor is unchanged by a cut that does not
split its support. -/
lemma replica_factor_swap {S T : Finset X} {W : (X → E) → ℝ}
    (hW : DependsOn T W) (hcut : T⊆S ∨ Disjoint T S) (p : (X → E) × (X → E)) :
    W (replicaSwap S p).1*W (replicaSwap S p).2=W p.1*W p.2 := by
  change W (pin S p.2 p.1)*W (pin S p.1 p.2)=_
  rcases hcut with h|h
  · rw [dependsOn_pin_of_subset hW h,dependsOn_pin_of_subset hW h,mul_comm]
  · rw [dependsOn_pin_of_disjoint hW h,dependsOn_pin_of_disjoint hW h]

/-- Every cut that separates the observable supports and splits no selected
factor cancels exactly in the two-replica numerator. -/
theorem replica_factor_cancellation {I : Type*} [Fintype I]
    (ν : Measure E) [IsProbabilityMeasure ν] (S A B : Finset X)
    (F G : (X → E) → ℝ) (hF : DependsOn A F) (hG : DependsOn B G)
    (hAS : A⊆S) (hBS : Disjoint B S)
    (T : I → Finset X) (W : I → (X → E) → ℝ)
    (hW : ∀i,DependsOn (T i) (W i)) (hcut : ∀i,T i⊆S ∨ Disjoint (T i) S)
    (_hi : Integrable (fun p : (X → E) × (X → E) =>
      (F p.1-F p.2)*(G p.1-G p.2)*(∏i : I,W i p.1*W i p.2))
      ((Measure.pi (fun _ : X => ν)).prod (Measure.pi (fun _ : X => ν)))) :
    (∫p : (X → E) × (X → E),
      (F p.1-F p.2)*(G p.1-G p.2)*(∏i : I,W i p.1*W i p.2)
      ∂(Measure.pi (fun _ : X => ν)).prod (Measure.pi (fun _ : X => ν)))=0 := by
  let H := fun p : (X → E) × (X → E) =>
    (F p.1-F p.2)*(G p.1-G p.2)*(∏i : I,W i p.1*W i p.2)
  have hneg (p : (X → E) × (X → E)) : H (replicaSwap S p)=-H p := by
    have hprod : (∏i : I,W i (replicaSwap S p).1*W i (replicaSwap S p).2)=
        ∏i : I,W i p.1*W i p.2 := Finset.prod_congr rfl (fun i _ => replica_factor_swap (hW i) (hcut i) p)
    dsimp only [H]
    rw [hprod]
    change (F (pin S p.2 p.1)-F (pin S p.1 p.2))*
      (G (pin S p.2 p.1)-G (pin S p.1 p.2))*(∏i : I,W i p.1*W i p.2)=-_
    rw [dependsOn_pin_of_subset hF hAS,dependsOn_pin_of_subset hF hAS,
      dependsOn_pin_of_disjoint hG hBS,dependsOn_pin_of_disjoint hG hBS]
    ring
  have h := (measurePreserving_replicaSwap ν S).integral_comp' H
  simp_rw [hneg] at h
  rw [integral_neg] at h
  change (∫p,H p ∂(Measure.pi (fun _ : X => ν)).prod (Measure.pi (fun _ : X => ν)))=0
  linarith

end ReplicaExchange

section LocalActionDifferences
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open WilsonLocalResponse
omit [MeasurableSpace E] in
/-- A local action difference is unchanged by integration coordinates that
cannot share a supported interaction with a changed boundary coordinate. -/
theorem sum_local_difference_pin {I : Type*} [Fintype I]
    (s B : Finset X) (T : I → Finset X) (F : I → (X → E) → ℝ)
    (hF : ∀i,DependsOn (T i) (F i))
    (hcut : ∀i,(∃k∈T i,k∈B) → Disjoint (T i) s)
    (b c u : X → E) (he : ∀l,l∉B → b l=c l) :
    (∑i,F i (pin sᶜ b u))-(∑i,F i (pin sᶜ c u))=(∑i,F i b)-(∑i,F i c) := by
  rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : ∃k∈T i,k∈B
  · have hs : T i⊆sᶜ := fun l hl => Finset.mem_compl.mpr (Finset.disjoint_left.mp (hcut i h) hl)
    rw [dependsOn_pin_of_subset (hF i) hs,dependsOn_pin_of_subset (hF i) hs]
  · have hsame : ∀l∈T i,b l=c l := fun l hl => he l (fun hb => h ⟨l,hl,hb⟩)
    have hpin : F i (pin sᶜ b u)=F i (pin sᶜ c u) := by
      apply hF i
      intro l hl
      by_cases hs : l∈sᶜ <;> simp [pin,hs,hsame l hl]
    rw [hpin,hF i b c hsame,sub_self,sub_self]

end LocalActionDifferences

section Continuous
variable [TopologicalSpace E] [CompactSpace E] [BorelSpace E] [SecondCountableTopology E]
  {d : ℕ}

/-- The common continuous assembly map for arbitrary finite held sets. -/
def pinMap (held : Finset X) : C((X → E) × (X → E), X → E) :=
  ⟨fun p ↦ pin held p.1 p.2, by
    apply continuous_pi
    intro x
    dsimp [pin]
    split_ifs <;> fun_prop⟩

/-- The unnormalized partial integral, kept on the original coordinates.
Coordinates outside `held` in its argument are dummy coordinates. -/
def average (ν₀ : Measure E) [IsProbabilityMeasure ν₀] (held : Finset X)
    (F : C(X → E, ℝ)) : C(X → E, ℝ) :=
  WilsonBlockElimination.marginal (Measure.pi fun _ : X ↦ ν₀) (F.comp (pinMap held))

@[simp] theorem average_apply (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (held : Finset X) (F : C(X → E, ℝ)) (b : X → E) :
    average ν₀ held F b = ∫ ω, F (pin held b ω) ∂Measure.pi (fun _ : X ↦ ν₀) := rfl

theorem average_pos (ν₀ : Measure E) [IsProbabilityMeasure ν₀] (held : Finset X)
    (W : C(X → E, ℝ)) (hW : ∀ ω, 0 < W ω) : ∀ b, 0 < average ν₀ held W b :=
  WilsonBlockElimination.marginal_pos _ _ (fun p ↦ hW _)

theorem average_local (ν₀ : Measure E) [IsProbabilityMeasure ν₀] (held : Finset X)
    (F : C(X → E, ℝ)) : DependsOn held (average ν₀ held F) := by
  intro b b' hb
  apply integral_congr_ae
  filter_upwards [] with ω
  apply congrArg F
  funext x
  change pin held b ω x = pin held b' ω x
  by_cases hx : x ∈ held
  · simpa only [pin, hx, ↓reduceIte] using hb x hx
  · simp only [pin, hx, ↓reduceIte]

/-- Integrating the generated marginal gives the original normalization. -/
theorem integral_average (ν₀ : Measure E) [IsProbabilityMeasure ν₀] (held : Finset X)
    (F : C(X → E, ℝ)) :
    (∫ b, average ν₀ held F b ∂Measure.pi (fun _ : X ↦ ν₀)) =
      ∫ ω, F ω ∂Measure.pi (fun _ : X ↦ ν₀) := by
  let μ := Measure.pi (fun _ : X ↦ ν₀)
  have hp := measurePreserving_pin ν₀ held
  have hi := integral_map_of_stronglyMeasurable (μ := μ.prod μ)
    hp.measurable F.continuous.stronglyMeasurable
  rw [hp.map_eq] at hi
  change (∫ b, ∫ ω, F (pin held b ω) ∂μ ∂μ) = _
  rw [← integral_prod (fun p : (X → E) × (X → E) ↦ F (pin held p.1 p.2))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun (μ.prod μ)
      (F.continuous.comp (pinMap held).continuous))]
  exact hi.symm

theorem average_inter (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (S T : Finset X) (F : C(X → E,ℝ)) :
    average ν₀ T (average ν₀ S F)=average ν₀ (S∩T) F := by
  ext b
  let G : C(X → E,ℝ) :=
    ⟨fun v => F (pin (S∩T) b v), F.continuous.comp ((pinMap (S∩T)).continuous.comp
      (continuous_const.prodMk continuous_id))⟩
  have h := integral_average ν₀ S G
  change (∫v,∫w,F (pin S (pin T b v) w) ∂Measure.pi (fun _ : X => ν₀)
    ∂Measure.pi (fun _ : X => ν₀))=_
  simp_rw [pin_inter]
  exact h

/-- Arbitrary nested held sets give an exact tower for unnormalized
integrals. The source density need not have Wilson form. -/
theorem average_nested (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    {S T : Finset X} (hTS : T ⊆ S) (F : C(X → E, ℝ)) :
    average ν₀ T (average ν₀ S F) = average ν₀ T F := by
  rw [average_inter,Finset.inter_eq_right.mpr hTS]

/-- Normalized integration against the actual supplied positive density. -/
def weightedProject (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (W : C(X → E, ℝ)) (hW : ∀ ω, 0 < W ω) (held : Finset X)
    (F : C(X → E, ℝ)) : C(X → E, ℝ) :=
  WilsonBlockElimination.project (Measure.pi fun _ : X ↦ ν₀)
    (W.comp (pinMap held)) (fun p ↦ hW _) (F.comp (pinMap held))

theorem weightedProject_congr_density (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    {W V : C(X → E, ℝ)} (hWV : W = V) (hW : ∀ ω, 0 < W ω) (hV : ∀ ω, 0 < V ω)
    (held : Finset X) (F : C(X → E, ℝ)) :
    weightedProject ν₀ W hW held F = weightedProject ν₀ V hV held F := by
  cases hWV
  rfl

def weightedProjectLinear (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (W : C(X → E, ℝ)) (hW : ∀ ω, 0 < W ω) (held : Finset X) :
    C(X → E, ℝ) →ₗ[ℝ] C(X → E, ℝ) where
  toFun := weightedProject ν₀ W hW held
  map_add' F G := by
    ext b
    exact WilsonBlockElimination.expectation_add (Measure.pi fun _ : X ↦ ν₀)
      ((W.comp (pinMap held)).curry b)
      ((F.comp (pinMap held)).curry b) ((G.comp (pinMap held)).curry b)
  map_smul' c F := by
    ext b
    exact WilsonBlockElimination.expectation_const_mul (Measure.pi fun _ : X ↦ ν₀)
      ((W.comp (pinMap held)).curry b) ((F.comp (pinMap held)).curry b) c

theorem abs_weightedProject_le (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (W : C(X → E, ℝ)) (hW : ∀ ω, 0 < W ω) (held : Finset X)
    (F : C(X → E, ℝ)) {B : ℝ} (hF : ∀ ω, |F ω| ≤ B) :
    ∀ b, |weightedProject ν₀ W hW held F b| ≤ B :=
  WilsonBlockElimination.abs_project_le _ _ _ _ (fun p ↦ hF _)

theorem weightedProject_local (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (W : C(X → E, ℝ)) (hW : ∀ ω, 0 < W ω) (held : Finset X)
    (F : C(X → E, ℝ)) : DependsOn held (weightedProject ν₀ W hW held F) := by
  intro b b' hb
  change average ν₀ held (W * F) b / average ν₀ held W b =
    average ν₀ held (W * F) b' / average ν₀ held W b'
  rw [average_local ν₀ held (W * F) b b' hb, average_local ν₀ held W b b' hb]

theorem average_mul_of_local (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (held : Finset X) (W F : C(X → E, ℝ)) (hF : DependsOn held F) :
    average ν₀ held (W * F) = average ν₀ held W * F := by
  ext b
  have hf (ω : X → E) : F (pin held b ω) = F b :=
    hF _ _ (by intro x hx; simp [pin, hx])
  simp only [average_apply, ContinuousMap.mul_apply, hf]
  exact integral_mul_const _ _

theorem average_mul_weightedProject (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (W : C(X → E, ℝ)) (hW : ∀ ω, 0 < W ω) (held : Finset X)
    (F : C(X → E, ℝ)) :
    average ν₀ held W * weightedProject ν₀ W hW held F = average ν₀ held (W * F) := by
  ext b
  change average ν₀ held W b * (average ν₀ held (W * F) b / average ν₀ held W b) = _
  exact mul_div_cancel₀ _ (average_pos ν₀ held W hW b).ne'

/-- Direct and staged weighted integration agree for any two nested
boundaries, with the intermediate generated density explicitly present. -/
theorem weightedProject_nested (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (W : C(X → E, ℝ)) (hW : ∀ ω, 0 < W ω) {S T : Finset X} (hTS : T ⊆ S)
    (F : C(X → E, ℝ)) :
    weightedProject ν₀ (average ν₀ S W) (average_pos ν₀ S W hW) T
      (weightedProject ν₀ W hW S F) = weightedProject ν₀ W hW T F := by
  ext b
  change average ν₀ T (average ν₀ S W * weightedProject ν₀ W hW S F) b /
    average ν₀ T (average ν₀ S W) b = _
  rw [average_mul_weightedProject, average_nested ν₀ hTS, average_nested ν₀ hTS]
  rfl

/-- The same tower expressed as conditional expectations of the original
law. The generated-weight tower above supplies its exact interpretation. -/
theorem weightedProject_nested_original (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (W : C(X → E, ℝ)) (hW : ∀ ω, 0 < W ω) {S T : Finset X} (hTS : T ⊆ S)
    (F : C(X → E, ℝ)) :
    weightedProject ν₀ W hW T (weightedProject ν₀ W hW S F) =
      weightedProject ν₀ W hW T F := by
  have hnum : average ν₀ T (W * weightedProject ν₀ W hW S F) = average ν₀ T (W * F) := by
    rw [← average_nested ν₀ hTS (W * weightedProject ν₀ W hW S F),
      average_mul_of_local ν₀ S W _ (weightedProject_local ν₀ W hW S F),
      average_mul_weightedProject, average_nested ν₀ hTS]
  ext b
  change average ν₀ T (W * weightedProject ν₀ W hW S F) b / average ν₀ T W b = _
  rw [hnum]
  rfl

theorem expectation_weightedProject (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (W : C(X → E, ℝ)) (hW : ∀ ω, 0 < W ω) (held : Finset X)
    (F : C(X → E, ℝ)) :
    WilsonBlockElimination.expectation (Measure.pi fun _ : X ↦ ν₀) (average ν₀ held W)
      (weightedProject ν₀ W hW held F) =
      WilsonBlockElimination.expectation (Measure.pi fun _ : X ↦ ν₀) W F := by
  unfold WilsonBlockElimination.expectation
  change (∫ b, (average ν₀ held W * weightedProject ν₀ W hW held F) b
    ∂Measure.pi (fun _ : X ↦ ν₀)) / (∫ b, average ν₀ held W b ∂Measure.pi (fun _ : X ↦ ν₀)) = _
  rw [average_mul_weightedProject, integral_average, integral_average]
  rfl

open WilsonBlockElimination in
lemma project_pin_eq_weightedProject (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (W : C(X → E,ℝ)) (hW : ∀v,0<W v) (held : Finset X) (F : C(X → E,ℝ)) :
    project (Measure.pi (fun _ : X => ν₀)) (W.comp (pinMap held))
      (fun p => hW (pin held p.1 p.2)) (F.comp (pinMap held))=
      weightedProject ν₀ W hW held F := by
  ext b
  rfl

open Mettapedia.ProbabilityTheory.ConditionalMoments in
/-- The route's normalized weighted projection is an actual conditional
expectation under the original interacting law. -/
theorem weightedProject_ae_condExp_tilted (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (W : C(X → E,ℝ)) (hW : ∀b,0<W b) (held : Finset X) (F : C(X → E,ℝ)) :
    let μ := (Measure.pi (fun _ : X => ν₀)).tilted (fun b => Real.log (W b))
    (weightedProject ν₀ W hW held F : (X → E) → ℝ)=ᵐ[μ]
      μ[F | MeasurableSpace.comap (fun b (i : held) => b i) inferInstance] := by
  let : Fintype held := Subtype.fintype (fun i => i∈held)
  let μ := (Measure.pi (fun _ : X => ν₀)).tilted (fun b => Real.log (W b))
  let out : (X → E) → (held → E) := fun b i => b i
  let m₀ : MeasurableSpace (X → E) := inferInstance
  let m := MeasurableSpace.comap out inferInstance
  let : MeasurableSpace (X → E) := m₀
  have hm : m≤m₀ := (show Measurable out by fun_prop).comap_le
  let P := weightedProject ν₀ W hW held F
  have hlog : Continuous (fun b => Real.log (W b)) := W.continuous.log (fun b => (hW b).ne')
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_tilted
    (integrable_continuous (Measure.pi fun _ : X => ν₀) ⟨_,hlog.rexp⟩)
  have : Nonempty E := nonempty_of_isProbabilityMeasure ν₀
  let base : E := Classical.choice this
  let ins : (held → E) → (X → E) := Function.updateFinset (fun _ => base) held
  have hins : Continuous ins := by
    apply continuous_pi
    intro i
    by_cases hi : i∈held
    · simpa only [ins,Function.updateFinset,dite_eq_left hi] using continuous_apply (⟨i,hi⟩ : held)
    · simpa only [ins,Function.updateFinset,dite_eq_right hi] using
        (continuous_const : Continuous (fun _ : held → E => base))
  have heP (b : X → E) : P (ins (out b))=P b := by
    apply weightedProject_local ν₀ W hW held F
    intro i hi
    simp [ins,out,Function.updateFinset,hi]
  have hPm : StronglyMeasurable[m] (P : (X → E) → ℝ) := by
    have h : Measurable[m] ((P ∘ ins) ∘ out) :=
      (P.continuous.comp hins).measurable.comp (comap_measurable out)
    have he : (P ∘ ins) ∘ out=(P : (X → E) → ℝ) := funext heP
    rw [he] at h
    exact h.stronglyMeasurable
  let B := held → E
  let I := {i : X // i∉held} → E
  let e : B × I ≃ᵐ (X → E) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : X => E) (fun i => i∈held)).symm
  have he_apply (p : B × I) (i : X) : e p i=
      if h : i∈held then p.1 ⟨i,h⟩ else p.2 ⟨i,h⟩ := rfl
  have hec : Continuous e := by
    apply continuous_pi
    intro i
    simp_rw [he_apply]
    split_ifs <;> fun_prop
  let νB : Measure B := Measure.pi (fun _ => ν₀)
  let νI : Measure I := Measure.pi (fun _ => ν₀)
  let J : B × I → ℝ := fun p => Real.log (W (e p))
  let f : B × I → ℝ := fun p => F (e p)
  let ν := (νB.prod νI).tilted J
  have hJ : Continuous J := hlog.comp hec
  have hf : Continuous f := F.continuous.comp hec
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_tilted
    (integrable_continuous (νB.prod νI) ⟨_,hJ.rexp⟩)
  have hebase : MeasurePreserving e (νB.prod νI) (Measure.pi fun _ : X => ν₀) :=
    (measurePreserving_piEquivPiSubtypeProd (fun _ : X => ν₀) (fun i => i∈held)).symm
  have he : MeasurePreserving e ν μ := by
    simpa only [neg_neg] using measurePreserving_tilted_equiv e hebase (fun b => -Real.log (W b))
  have heM : Measurable[MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace B),m] e := by
    apply measurable_comap_iff.mpr
    convert comap_measurable (Prod.fst : B × I → B) using 1
    funext p i
    change e p i = p.1 i
    simp only [he_apply,dite_eq_left i.property]
  apply ae_condExp_of_comp_ae_condExp he e.measurableEmbedding
    measurable_fst.comap_le hm heM (integrable_continuous μ F) (integrable_continuous μ P) hPm
  have h := integral_tilted_fiber_ae_condExp νB νI J f hJ hf
  apply Filter.EventuallyEq.trans ?_ h
  apply ae_of_all
  rintro ⟨b,A⟩
  change P (e (b,A))=_
  change average ν₀ held (W*F) (e (b,A))/average ν₀ held W (e (b,A))=_
  simp only [average_apply,ContinuousMap.mul_apply]
  rw [integral_pin ν₀ held (e (b,A)) (fun ω => W ω*F ω),
    integral_pin ν₀ held (e (b,A)) W]
  rw [integral_tilted]
  simp only [smul_eq_mul,div_mul_eq_mul_div]
  rw [integral_div]
  have hfill (x : I) : fill held (e (b,A)) x=e (b,x) := by
    funext i
    by_cases hi : i∈held <;>
      simp [fill,he_apply,hi]
  simp only [hfill,J,f,Real.exp_log (hW _)]
  rfl

/-- Successive unnormalized integrations. Each term is the actual generated
density used in the following step. The sequence stays on one fixed lattice. -/
def densitySequence (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (W : C(X → E, ℝ)) (held : ℕ → Finset X) : ℕ → C(X → E, ℝ)
  | 0 => W
  | j + 1 => average ν₀ (held j) (densitySequence ν₀ W held j)

theorem densitySequence_pos (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (W : C(X → E, ℝ)) (hW : ∀ ω, 0 < W ω) (held : ℕ → Finset X) :
    ∀ j b, 0 < densitySequence ν₀ W held j b := by
  intro j
  induction j with
  | zero => exact hW
  | succ j ih => exact average_pos ν₀ (held j) _ ih

theorem densitySequence_eq_direct (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (W : C(X → E, ℝ)) (held : ℕ → Finset X)
    (hnested : ∀ j, held (j + 1) ⊆ held j) :
    ∀ j, densitySequence ν₀ W held (j + 1) = average ν₀ (held j) W := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    change average ν₀ (held (j + 1)) (densitySequence ν₀ W held (j + 1)) = _
    rw [ih, average_nested ν₀ (hnested j)]

/-- Mark transport under the successive generated densities, without
replacing an effective interaction by a Wilson-form approximation. -/
def markSequence (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (W : C(X → E, ℝ)) (hW : ∀ ω, 0 < W ω) (held : ℕ → Finset X)
    (F : C(X → E, ℝ)) : ℕ → C(X → E, ℝ)
  | 0 => F
  | j + 1 => weightedProject ν₀ (densitySequence ν₀ W held j)
      (densitySequence_pos ν₀ W hW held j) (held j) (markSequence ν₀ W hW held F j)

/-- Every finite nested sequence equals the direct normalized integral.
This applies to every continuous mark, hence to products of any finite
number of original marks, without an assumption on higher cumulant bounds. -/
theorem markSequence_eq_direct (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (W : C(X → E, ℝ)) (hW : ∀ ω, 0 < W ω) (held : ℕ → Finset X)
    (hnested : ∀ j, held (j + 1) ⊆ held j) (F : C(X → E, ℝ)) :
    ∀ j, markSequence ν₀ W hW held F (j + 1) = weightedProject ν₀ W hW (held j) F := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    change weightedProject ν₀ (densitySequence ν₀ W held (j + 1))
      (densitySequence_pos ν₀ W hW held (j + 1)) (held (j + 1))
      (markSequence ν₀ W hW held F (j + 1)) = _
    rw [ih]
    exact (weightedProject_congr_density ν₀ (densitySequence_eq_direct ν₀ W held hnested j)
      _ (average_pos ν₀ (held j) W hW) _ _).trans
      (weightedProject_nested ν₀ W hW (hnested j) F)

theorem expectation_markSequence (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (W : C(X → E, ℝ)) (hW : ∀ ω, 0 < W ω) (held : ℕ → Finset X)
    (F : C(X → E, ℝ)) :
    ∀ j, WilsonBlockElimination.expectation (Measure.pi fun _ : X ↦ ν₀)
      (densitySequence ν₀ W held j) (markSequence ν₀ W hW held F j) =
      WilsonBlockElimination.expectation (Measure.pi fun _ : X ↦ ν₀) W F := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    exact (expectation_weightedProject ν₀ _ (densitySequence_pos ν₀ W hW held j)
      (held j) _).trans ih

theorem realDensity_pinned_apply (M : Model d E) (hφ : ∀ p, Continuous (M.φ p))
    (β : ℝ) (held : Finset (Link d M.n)) (b ω : Link d M.n → E) :
    realDensity (M.pinned held b) (continuous_pinned M hφ held b) β ω =
      realDensity M hφ β (pin held b ω) := rfl

/-- The partition function used in the spatial response theorem is exactly
the partition function integrating only the unheld links. -/
theorem boundaryLogPartition_eq_interior (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (M : Model d E) (hφ : ∀ p, Continuous (M.φ p)) (β : ℝ)
    (held : Finset (Link d M.n)) (b : Link d M.n → E) :
    boundaryLogPartition ν₀ M hφ β held b =
      Real.log (∫ i, realDensity M hφ β (fill held b i)
        ∂Measure.pi (fun _ : {l : Link d M.n // l ∉ held} => ν₀)) := by
  unfold boundaryLogPartition logPartition
  simp_rw [realDensity_pinned_apply M hφ β held b]
  rw [integral_pin]

section ProductConditionalLaws
open Mettapedia.ProbabilityTheory.ConditionalMoments
omit [Fintype X] [MeasurableSpace E] [CompactSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma continuous_updateFinset (b : X → E) (s : Finset X) :
    Continuous (Function.updateFinset b s) := by
  apply continuous_pi
  intro i
  by_cases hi : i∈s
  · simpa only [Function.updateFinset,dite_eq_left hi] using continuous_apply (⟨i,hi⟩ : s)
  · simpa only [Function.updateFinset,dite_eq_right hi] using
      (continuous_const : Continuous (fun _ : s → E => b i))

omit [CompactSpace E] in
lemma integral_pin_compl_of_measurable (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (s : Finset X) (b : X → E) (F : (X → E) → ℝ) (hF : Measurable F) :
    (∫ω,F (pin sᶜ b ω) ∂Measure.pi (fun _ : X => ν₀))=
      ∫A,F (Function.updateFinset b s A) ∂Measure.pi (fun _ : s => ν₀) := by
  have h := integral_map (μ := Measure.pi (fun _ : X => ν₀))
    (measurePreserving_pi_restrict (fun _ : X => ν₀) s).measurable.aemeasurable
    ((hF.comp (continuous_updateFinset b s).measurable).aestronglyMeasurable)
  rw [(measurePreserving_pi_restrict (fun _ : X => ν₀) s).map_eq] at h
  convert h.symm using 1
  · congr 1
    funext ω
    congr 1
    funext i
    by_cases hi : i∈s <;> simp [Function.updateFinset,pin,hi]
  all_goals congr!

omit [CompactSpace E] in
lemma integral_tilted_pin_compl (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (W : C(X → E,ℝ)) (hW : ∀b,0<W b) (s : Finset X) (b : X → E)
    (F : (X → E) → ℝ) (hF : Measurable F) :
    (∫ω,F (pin sᶜ b ω) ∂(Measure.pi (fun _ : X => ν₀)).tilted
      (fun ω => Real.log (W (pin sᶜ b ω))))=
      ∫A,F (Function.updateFinset b s A) ∂(Measure.pi (fun _ : s => ν₀)).tilted
        (fun A => Real.log (W (Function.updateFinset b s A))) := by
  rw [integral_tilted,integral_tilted]
  simp only [Real.exp_log (hW _),smul_eq_mul,div_mul_eq_mul_div]
  rw [integral_div,integral_div,
    integral_pin_compl_of_measurable ν₀ s b (fun v => W v*F v) (W.continuous.measurable.mul hF),
    integral_pin_compl_of_measurable ν₀ s b W W.continuous.measurable]
omit [CompactSpace E] in
lemma integral_pin_compl (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (s : Finset X) (b : X → E) (F : C(X → E,ℝ)) :
    (∫ω,F (pin sᶜ b ω) ∂Measure.pi (fun _ : X => ν₀))=
      ∫A,F (Function.updateFinset b s A) ∂Measure.pi (fun _ : s => ν₀) :=
  integral_pin_compl_of_measurable ν₀ s b F F.continuous.measurable

/-- Integrating a complementary held set is exactly the normalized law of
its remaining coordinates. -/
theorem weightedProject_eq_integral_updateFinset (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (W : C(X → E,ℝ)) (hW : ∀b,0<W b) (s : Finset X) (F : C(X → E,ℝ)) (b : X → E) :
    weightedProject ν₀ W hW sᶜ F b=
      ∫A,F (Function.updateFinset b s A) ∂(Measure.pi (fun _ : s => ν₀)).tilted
        (fun A => Real.log (W (Function.updateFinset b s A))) := by
  change average ν₀ sᶜ (W*F) b/average ν₀ sᶜ W b=_
  simp only [average_apply]
  rw [integral_pin_compl,integral_pin_compl,integral_tilted]
  simp only [Real.exp_log (hW _),smul_eq_mul,div_mul_eq_mul_div,ContinuousMap.mul_apply]
  rw [integral_div]

/-- An additive conditional energy gives a product of one-coordinate laws,
including the exact normalizer of the route projection. -/
theorem weightedProject_eq_pi_of_log_increment (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (W : C(X → E,ℝ)) (hW : ∀b,0<W b) (s : Finset X) (F : C(X → E,ℝ)) (b : X → E)
    (H : (j : s) → E → ℝ) (a : ℝ)
    (hH : ∀A : s → E,Real.log (W (Function.updateFinset b s A))=a+∑j,H j (A j)) :
    weightedProject ν₀ W hW sᶜ F b=
      ∫A,F (Function.updateFinset b s A) ∂Measure.pi (fun j : s => ν₀.tilted (H j)) := by
  rw [weightedProject_eq_integral_updateFinset]
  have he : (fun A : s → E => Real.log (W (Function.updateFinset b s A)))=
      fun A => (∑j,H j (A j))+a := by funext A;rw [hH];ring
  rw [he,tilted_add_const,tilted_sum_pi]


/-- The normalized one-coordinate law determined by its actual energy increment. -/
def singleCoordinateLaw (ν₀ : Measure E) (W : C(X → E,ℝ))
    (s : Finset X) (base : E) (b : X → E) (j : s) : Measure E :=
  ν₀.tilted (fun v => Real.log (W (Function.updateFinset b s (Function.update (fun _ => base) j v)))-
    Real.log (W (Function.updateFinset b s (fun _ => base))))

omit [Fintype X] [SecondCountableTopology E] in
lemma singleCoordinateLaw_probability (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (W : C(X → E,ℝ)) (hW : ∀b,0<W b) (s : Finset X) (base : E) (b : X → E) (j : s) :
    IsProbabilityMeasure (singleCoordinateLaw ν₀ W s base b j) := by
  apply isProbabilityMeasure_tilted
  refine integrable_continuous ν₀ ⟨_,?_⟩
  apply Continuous.rexp
  apply Continuous.sub _ continuous_const
  apply Continuous.log _ (fun _ => (hW _).ne')
  exact W.continuous.comp ((continuous_updateFinset b s).comp (continuous_const.update j continuous_id))

/-- Additivity of logarithmic increments identifies the conditional law as
an exact product, with no assumption of independence in the original law. -/
theorem weightedProject_eq_pi_of_increment (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (W : C(X → E,ℝ)) (hW : ∀b,0<W b) (s : Finset X) (base : E)
    (F : C(X → E,ℝ)) (b : X → E)
    (hinc : ∀A : s → E,
      Real.log (W (Function.updateFinset b s A))-Real.log (W (Function.updateFinset b s (fun _ => base)))=
      ∑j : s,(Real.log (W (Function.updateFinset b s (Function.update (fun _ => base) j (A j))))-
        Real.log (W (Function.updateFinset b s (fun _ => base))))) :
    weightedProject ν₀ W hW sᶜ F b=
      ∫A,F (Function.updateFinset b s A) ∂Measure.pi (singleCoordinateLaw ν₀ W s base b) := by
  apply weightedProject_eq_pi_of_log_increment ν₀ W hW s F b
    (fun j v => Real.log (W (Function.updateFinset b s (Function.update (fun _ => base) j v)))-
      Real.log (W (Function.updateFinset b s (fun _ => base))))
    (Real.log (W (Function.updateFinset b s (fun _ => base))))
  intro A
  linarith [hinc A]


end ProductConditionalLaws

/-! ## Normalizers for changing integration regions -/
section PatchNormalizers
open CompactTransferGap WilsonBlockElimination
variable (ν₀ : Measure E) [IsProbabilityMeasure ν₀]

def patchSideWeight (W : C(X → E,ℝ)) (H A : Finset X) (b : X → E) : C(X → E,ℝ) :=
  ⟨fun x => average ν₀ Hᶜ W (pin Aᶜ b x),
    (average ν₀ Hᶜ W).continuous.comp ((pinMap Aᶜ).continuous.comp (continuous_const.prodMk continuous_id))⟩

lemma patchSideWeight_pos (W : C(X → E,ℝ)) (hW : ∀v,0<W v) (H A : Finset X) (b x : X → E) :
    0<patchSideWeight ν₀ W H A b x := average_pos ν₀ Hᶜ W hW _

lemma integral_patchSideWeight (W : C(X → E,ℝ)) (H A : Finset X) (b : X → E) :
    (∫x,patchSideWeight ν₀ W H A b x ∂Measure.pi (fun _ : X => ν₀))=
      average ν₀ (H∪A)ᶜ W b := by
  change average ν₀ Aᶜ (average ν₀ Hᶜ W) b=_
  rw [average_inter,←Finset.compl_union]

def patchPairWeight (W : C(X → E,ℝ)) (H A B : Finset X) (b : X → E) :
    C((X → E) × (X → E),ℝ) :=
  ⟨fun p => average ν₀ Hᶜ W (pin Bᶜ (pin Aᶜ b p.1) p.2),
    (average ν₀ Hᶜ W).continuous.comp ((pinMap Bᶜ).continuous.comp
      (((pinMap Aᶜ).continuous.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd))⟩

lemma patchPairWeight_pos (W : C(X → E,ℝ)) (hW : ∀v,0<W v) (H A B : Finset X) (b : X → E)
    (p : (X → E) × (X → E)) : 0<patchPairWeight ν₀ W H A B b p := average_pos ν₀ Hᶜ W hW _

lemma integral_patchPairWeight (W : C(X → E,ℝ)) (H A B : Finset X) (b : X → E) :
    (∫p,patchPairWeight ν₀ W H A B b p ∂(Measure.pi (fun _ : X => ν₀)).prod (Measure.pi (fun _ : X => ν₀)))=
      average ν₀ (H∪A∪B)ᶜ W b := by
  rw [integral_prod _ (IntegralKernel.integrable_continuous_fun _ (patchPairWeight ν₀ W H A B b).continuous)]
  change average ν₀ Aᶜ (average ν₀ Bᶜ (average ν₀ Hᶜ W)) b=_
  rw [average_inter,average_inter]
  congr 1
  congr 1
  ext x
  simp only [Finset.mem_inter,Finset.mem_compl,Finset.mem_union]
  tauto

lemma patchPairWeight_left (W : C(X → E,ℝ)) (H A B : Finset X) (hAB : Disjoint A B)
    (b x : X → E) : patchPairWeight ν₀ W H A B b (x,b)=average ν₀ Hᶜ W (pin Aᶜ b x) := by
  change average ν₀ Hᶜ W (pin Bᶜ (pin Aᶜ b x) b)=_
  congr 1
  funext l
  by_cases ha : l∈A
  · have hb : l∉B := Finset.disjoint_left.mp hAB ha
    simp [pin,ha,hb]
  · by_cases hb : l∈B <;> simp [pin,ha,hb]

lemma patchPairWeight_right (W : C(X → E,ℝ)) (H A B : Finset X) (b y : X → E) :
    patchPairWeight ν₀ W H A B b (b,y)=average ν₀ Hᶜ W (pin Bᶜ b y) := by
  change average ν₀ Hᶜ W (pin Bᶜ (pin Aᶜ b b) y)=_
  have he : pin Aᶜ b b=b := by funext l;simp [pin]
  rw [he]

lemma patchPairWeight_base (W : C(X → E,ℝ)) (H A B : Finset X) (b : X → E) :
    patchPairWeight ν₀ W H A B b (b,b)=average ν₀ Hᶜ W b := by
  rw [patchPairWeight_right]
  congr 1
  funext l
  simp [pin]

lemma integral_patchPairWeight_left (W : C(X → E,ℝ)) (H A B : Finset X) (hAB : Disjoint A B)
    (b : X → E) :
    (∫x,patchPairWeight ν₀ W H A B b (x,b) ∂Measure.pi (fun _ : X => ν₀))=
      average ν₀ (H∪A)ᶜ W b := by
  simp_rw [patchPairWeight_left ν₀ W H A B hAB b]
  change average ν₀ Aᶜ (average ν₀ Hᶜ W) b=_
  rw [average_inter,←Finset.compl_union]

lemma integral_patchPairWeight_right (W : C(X → E,ℝ)) (H A B : Finset X) (b : X → E) :
    (∫y,patchPairWeight ν₀ W H A B b (b,y) ∂Measure.pi (fun _ : X => ν₀))=
      average ν₀ (H∪B)ᶜ W b := by
  simp_rw [patchPairWeight_right ν₀ W H A B b]
  change average ν₀ Bᶜ (average ν₀ Hᶜ W) b=_
  rw [average_inter,←Finset.compl_union]

/-- Region changes have an exact four-normalizer ratio under the product of
the actual generated one-side laws, with no factorization assumption on W. -/
theorem patch_normalizer_crossRatio (W : C(X → E,ℝ)) (hW : ∀v,0<W v)
    (H A B : Finset X) (hAB : Disjoint A B) (b : X → E) :
    let Q := patchPairWeight ν₀ W H A B b
    let L := patchSideWeight ν₀ W H A b
    let R := patchSideWeight ν₀ W H B b
    average ν₀ (H∪A∪B)ᶜ W b*average ν₀ Hᶜ W b/
      (average ν₀ (H∪A)ᶜ W b*average ν₀ (H∪B)ᶜ W b)=
      ∫p,(Q p*Q (b,b))/(L p.1*R p.2)
        ∂(normalizedLaw (Measure.pi (fun _ : X => ν₀)) L).prod
          (normalizedLaw (Measure.pi (fun _ : X => ν₀)) R) := by
  have h := normalizer_crossRatio_eq_integral
    (Measure.pi (fun _ : X => ν₀)) (Measure.pi (fun _ : X => ν₀))
    (patchPairWeight ν₀ W H A B b) (patchPairWeight_pos ν₀ W hW H A B b) b b
  dsimp only at h ⊢
  have hL : (⟨fun x => patchPairWeight ν₀ W H A B b (x,b),
      (patchPairWeight ν₀ W H A B b).continuous.comp (continuous_id.prodMk continuous_const)⟩ : C(X → E,ℝ))=
      patchSideWeight ν₀ W H A b := by
    ext x
    exact patchPairWeight_left ν₀ W H A B hAB b x
  have hR : (⟨fun y => patchPairWeight ν₀ W H A B b (b,y),
      (patchPairWeight ν₀ W H A B b).continuous.comp (continuous_const.prodMk continuous_id)⟩ : C(X → E,ℝ))=
      patchSideWeight ν₀ W H B b := by
    ext y
    exact patchPairWeight_right ν₀ W H A B b y
  simpa only [hL,hR,ContinuousMap.coe_mk,integral_patchPairWeight,patchPairWeight_base,
    integral_patchSideWeight] using h

/-- An observable on the exposed patch has exactly its original frozen-law
expectation under the generated marginal density. -/
lemma integral_patchSideLaw (W : C(X → E,ℝ)) (hW : ∀v,0<W v) (H A : Finset X)
    (hHA : Disjoint H A) (b : X → E) (F : C(X → E,ℝ)) (hF : DependsOn A F) :
    (∫x,F (pin Aᶜ b x) ∂normalizedLaw (Measure.pi (fun _ : X => ν₀)) (patchSideWeight ν₀ W H A b))=
      weightedProject ν₀ W hW (H∪A)ᶜ F b := by
  let G : C(X → E,ℝ) :=
    ⟨fun x => F (pin Aᶜ b x),F.continuous.comp ((pinMap Aᶜ).continuous.comp (continuous_const.prodMk continuous_id))⟩
  have hG := integral_normalizedLaw (Measure.pi (fun _ : X => ν₀))
    (patchSideWeight ν₀ W H A b) (patchSideWeight_pos ν₀ W hW H A b) G
  have hlocal : DependsOn Hᶜ F := hF.mono (by
    intro l hl
    exact Finset.mem_compl.mpr (fun hh => Finset.disjoint_left.mp hHA hh hl))
  have hm := average_mul_of_local ν₀ Hᶜ W F hlocal
  have hnum : (∫x,patchSideWeight ν₀ W H A b x*G x ∂Measure.pi (fun _ : X => ν₀))=
      average ν₀ (H∪A)ᶜ (W*F) b := by
    change average ν₀ Aᶜ (average ν₀ Hᶜ W*F) b=_
    rw [←hm,average_inter,←Finset.compl_union]
  have hden := integral_patchSideWeight ν₀ W H A b
  change (∫x,G x ∂normalizedLaw (Measure.pi (fun _ : X => ν₀)) (patchSideWeight ν₀ W H A b))=_
  rw [hG]
  change (∫x,patchSideWeight ν₀ W H A b x*G x ∂Measure.pi (fun _ : X => ν₀)) /
    (∫x,patchSideWeight ν₀ W H A b x ∂Measure.pi (fun _ : X => ν₀))=_
  rw [hnum,hden]
  rfl

end PatchNormalizers

end Continuous
#print axioms integral_pin
#print axioms boundaryLogPartition_eq_interior

section AverageNormBound
variable [TopologicalSpace E] [CompactSpace E] [BorelSpace E] [SecondCountableTopology E]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
lemma norm_average_apply_le (ν : Measure E) [IsProbabilityMeasure ν]
    (held : Finset X) (F : C(X → E,ℝ)) (b : X → E) :
    ‖average ν held F b‖≤‖F‖ := by
  rw [average_apply]
  simpa only [probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := Measure.pi (fun _ : X => ν))
      (ae_of_all _ (fun u => F.norm_coe_le_norm (pin held b u)))

end AverageNormBound


section PairAverage
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable [TopologicalSpace E] [CompactSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Two observables evaluated on the two components of paired coordinates. -/
def pairProduct (F G : C(X → E,ℝ)) : C(X → E × E,ℝ) :=
  ⟨fun v => F (fun l => (v l).1)*G (fun l => (v l).2),by fun_prop⟩

lemma average_pairProduct (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (H : Finset X) (F G : C(X → E,ℝ)) (v : X → E × E) :
    average (μ.prod ν) H (pairProduct F G) v=
      average μ H F (fun l => (v l).1)*average ν H G (fun l => (v l).2) := by
  let e:=(MeasurableEquiv.arrowProdEquivProdArrow E E X).symm
  have hm:= (measurePreserving_arrowProdEquivProdArrow E E X (fun _ => μ) (fun _ => ν)).symm
  rw [average_apply,average_apply,average_apply]
  rw [←hm.integral_comp e.measurableEmbedding (fun w => pairProduct F G (pin H v w))]
  have he (w : (X → E) × (X → E)) : pairProduct F G (pin H v (e w))=
      F (pin H (fun l => (v l).1) w.1)*G (pin H (fun l => (v l).2) w.2) := by
    have hfst : (fun l => (pin H v (e w) l).1)=pin H (fun l => (v l).1) w.1 := by
      funext l
      by_cases hl : l∈H <;> simp only [pin,hl,↓reduceIte] <;> rfl
    have hsnd : (fun l => (pin H v (e w) l).2)=pin H (fun l => (v l).2) w.2 := by
      funext l
      by_cases hl : l∈H <;> simp only [pin,hl,↓reduceIte] <;> rfl
    change F (fun l => (pin H v (e w) l).1)*G (fun l => (pin H v (e w) l).2)=_
    rw [hfst,hsnd]
  calc
    _ = ∫w : (X → E) × (X → E),F (pin H (fun l => (v l).1) w.1)*
        G (pin H (fun l => (v l).2) w.2)
        ∂(Measure.pi (fun _ : X => μ)).prod (Measure.pi (fun _ : X => ν)) :=
      integral_congr_ae (ae_of_all _ he)
    _ = _ := integral_prod_mul (μ:=Measure.pi (fun _ : X => μ)) (ν:=Measure.pi (fun _ : X => ν))
      (fun w : X → E => F (pin H (fun l => (v l).1) w))
      (fun w : X → E => G (pin H (fun l => (v l).2) w))

end PairAverage

section EventReplicaExchange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option exponentiation.threshold 4000
open WilsonLocalResponse

omit [Fintype X] in
/-- A cut preserves the sum of two copies of any unsplit supported interaction. -/
lemma replica_sum_swap {S T : Finset X} {W : (X → E) → ℝ}
    (hW : DependsOn T W) (hcut : T⊆S ∨ Disjoint T S) (p : (X → E) × (X → E)) :
    W (replicaSwap S p).1+W (replicaSwap S p).2=W p.1+W p.2 := by
  change W (pin S p.2 p.1)+W (pin S p.1 p.2)=_
  rcases hcut with h|h
  · rw [dependsOn_pin_of_subset hW h,dependsOn_pin_of_subset hW h,add_comm]
  · rw [dependsOn_pin_of_disjoint hW h,dependsOn_pin_of_disjoint hW h]

/-- A union of coordinate bad sets is invariant under every replica exchange,
even when the two individual masks change. -/
lemma replica_bad_union (bad : X → E → Prop) (S : Finset X) (p : (X → E)×(X → E)) :
    (Finset.univ.filter (fun x => bad x ((replicaSwap S p).1 x)))∪
      (Finset.univ.filter (fun x => bad x ((replicaSwap S p).2 x)))=
    (Finset.univ.filter (fun x => bad x (p.1 x)))∪(Finset.univ.filter (fun x => bad x (p.2 x))) := by
  ext x
  by_cases hx : x∈S <;> simp [replicaSwap,replicaSwapMap,pin,hx,or_comm]

/-- The numerator cancels on an invariant event whenever the complete
selected density is invariant. No factorization of the event is assumed. -/
theorem replica_event_cancellation (ν : Measure E) [IsProbabilityMeasure ν]
    (S A B : Finset X) (F G : (X → E) → ℝ) (hF : DependsOn A F) (hG : DependsOn B G)
    (hAS : A⊆S) (hBS : Disjoint B S) (D : Set ((X → E)×(X → E)))
    (hDm : MeasurableSet D) (hD : ∀p,replicaSwap S p∈D ↔ p∈D) (W : ((X → E)×(X → E)) → ℝ)
    (hW : ∀p∈D,W (replicaSwap S p)=W p)
    (_hi : IntegrableOn (fun p => (F p.1-F p.2)*(G p.1-G p.2)*W p) D
      ((Measure.pi (fun _ : X => ν)).prod (Measure.pi (fun _ : X => ν)))) :
    (∫p in D,(F p.1-F p.2)*(G p.1-G p.2)*W p
      ∂(Measure.pi (fun _ : X => ν)).prod (Measure.pi (fun _ : X => ν)))=0 := by
  let H := D.indicator (fun p => (F p.1-F p.2)*(G p.1-G p.2)*W p)
  have hneg (p : (X → E)×(X → E)) : H (replicaSwap S p)=-H p := by
    by_cases hp : p∈D
    · dsimp only [H]
      rw [Set.indicator_of_mem hp,Set.indicator_of_mem ((hD p).mpr hp),hW p hp]
      change (F (pin S p.2 p.1)-F (pin S p.1 p.2))*
        (G (pin S p.2 p.1)-G (pin S p.1 p.2))*W p=-_
      rw [dependsOn_pin_of_subset hF hAS,dependsOn_pin_of_subset hF hAS,
        dependsOn_pin_of_disjoint hG hBS,dependsOn_pin_of_disjoint hG hBS]
      ring
    · have hp' : replicaSwap S p∉D := fun h => hp ((hD p).mp h)
      simp only [H,Set.indicator_of_notMem hp,Set.indicator_of_notMem hp',neg_zero]
  have h := (measurePreserving_replicaSwap ν S).integral_comp' H
  simp_rw [hneg] at h
  rw [integral_neg] at h
  have hz : (∫p,H p ∂(Measure.pi (fun _ : X => ν)).prod (Measure.pi (fun _ : X => ν)))=0 := by linarith
  simpa only [H,integral_indicator hDm] using hz

end EventReplicaExchange


section ActiveReplicaExchange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
open MeasureTheory Finset
open scoped Classical ENNReal BigOperators
open WilsonLocalResponse
/-- A supported summand may be inactive. Only supports active in at least
one replica need be unsplit, provided joint activity is exchange invariant. -/
lemma replica_sum_swap_of_activity {S T : Finset X} {F : (X → E) → ℝ}
    (P : (X → E) → Prop) (hzero : ∀v,¬P v → F v=0) (hF : DependsOn T F)
    (p : (X → E)×(X → E))
    (hactive : (P (replicaSwap S p).1 ∨ P (replicaSwap S p).2) ↔ (P p.1 ∨ P p.2))
    (hcut : P p.1 ∨ P p.2 → T⊆S ∨ Disjoint T S) :
    F (replicaSwap S p).1+F (replicaSwap S p).2=F p.1+F p.2 := by
  by_cases hp : P p.1 ∨ P p.2
  · exact replica_sum_swap hF (hcut hp) p
  · have hq : ¬(P (replicaSwap S p).1 ∨ P (replicaSwap S p).2) := fun h => hp (hactive.mp h)
    rw [hzero _ (fun h => hp (Or.inl h)),hzero _ (fun h => hp (Or.inr h)),
      hzero _ (fun h => hq (Or.inl h)),hzero _ (fun h => hq (Or.inr h))]

end ActiveReplicaExchange

end Mettapedia.QuantumTheory.YangMills.WilsonPinnedIntegral

/-! ## Exact elimination on coordinate patterns

The good set may live in a product coordinate space. Its complementary
conditional law remains joint, while held moments and exact pattern masses
are preserved by integrating only good coordinates.
-/
namespace Mettapedia.QuantumTheory.YangMills.WilsonPinnedIntegral.CoordinatePattern
open scoped BigOperators
open Mettapedia.ProbabilityTheory.ConditionalMoments
open StrongCouplingCrossing WilsonLocalResponse

variable {X E : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace E]

def bad (good : Set E) (v : X → E) : Finset X := univ.filter (fun x => v x∉good)
def event (good : Set E) (B : Finset X) : Set (X → E) :=
  Set.univ.pi (fun x => if x∈B then goodᶜ else good)
omit [MeasurableSpace E] in
lemma event_eq_bad (good : Set E) (B : Finset X) :
    event good B={v : X → E | bad good v=B} := by
  ext v
  simp only [event,Set.mem_pi,Set.mem_univ,true_implies,Set.mem_ofPred_eq,
    Finset.ext_iff,bad,Finset.mem_filter,Finset.mem_univ,true_and]
  apply forall_congr'
  intro x
  by_cases hx : x∈B <;> simp [hx]
lemma measurableSet_event {good : Set E} (hg : MeasurableSet good) (B : Finset X) :
    MeasurableSet (event good B) := by
  apply MeasurableSet.univ_pi
  intro x
  split_ifs
  · exact hg.compl
  · exact hg
lemma measurableSet_bad {good : Set E} (hg : MeasurableSet good) (B : Finset X) :
    MeasurableSet {v : X → E | bad good v=B} :=
  (event_eq_bad good B) ▸ measurableSet_event hg B

def coordinateLaw (μ : Measure E) (good : Set E) (B : Finset X) (x : X) : Measure E :=
  ProbabilityTheory.cond μ (if x∈B then goodᶜ else good)
def referenceLaw (μ : Measure E) (good : Set E) (B : Finset X) : Measure (X → E) :=
  Measure.pi (coordinateLaw μ good B)

variable (μ : Measure E) [IsProbabilityMeasure μ] (good : Set E)
  [IsProbabilityMeasure (ProbabilityTheory.cond μ good)]
  [IsProbabilityMeasure (ProbabilityTheory.cond μ goodᶜ)]

instance coordinateLaw_probability (B : Finset X) (x : X) : IsProbabilityMeasure (coordinateLaw μ good B x) := by
  unfold coordinateLaw
  split_ifs <;> infer_instance
instance referenceLaw_probability (B : Finset X) : IsProbabilityMeasure (referenceLaw μ good B) := by
  unfold referenceLaw
  infer_instance

omit [IsProbabilityMeasure (ProbabilityTheory.cond μ good)]
  [IsProbabilityMeasure (ProbabilityTheory.cond μ goodᶜ)] in
lemma referenceLaw_eq_cond (hg : MeasurableSet good) (B : Finset X) :
    referenceLaw μ good B=ProbabilityTheory.cond (Measure.pi (fun _ : X => μ)) (event good B) := by
  rw [event,cond_pi_rectangle]
  · rfl
  · intro x
    split_ifs
    · exact hg.compl
    · exact hg

omit [IsProbabilityMeasure μ] in
/-- The reference at a bad coordinate is its full conditional law, which may
itself couple several components of the coordinate space. -/
lemma measurePreserving_pin (B s : Finset X) (hs : Disjoint s B) :
    MeasurePreserving (fun p : (X → E) × (X → E) => pin sᶜ p.1 p.2)
      ((referenceLaw μ good B).prod (Measure.pi fun _ : X => ProbabilityTheory.cond μ good))
      (referenceLaw μ good B) := by
  have he : (fun x : X => if x∈sᶜ then coordinateLaw μ good B x else ProbabilityTheory.cond μ good)=
      coordinateLaw μ good B := by
    funext x
    by_cases hx : x∈s
    · have hB : x∉B := fun h => Finset.disjoint_left.mp hs hx h
      simp only [Finset.mem_compl,hx,not_true_eq_false,↓reduceIte,coordinateLaw,hB]
    · simp only [Finset.mem_compl,hx,not_false_eq_true,↓reduceIte]
  have h:=measurePreserving_pin_pi (coordinateLaw μ good B)
    (fun _ : X => ProbabilityTheory.cond μ good) sᶜ
  rw [he] at h
  exact h

variable [TopologicalSpace E] [CompactSpace E] [BorelSpace E] [SecondCountableTopology E]

lemma average_integral_mul (B s : Finset X) (hs : Disjoint s B)
    (W F : C(X → E,ℝ)) (hF : DependsOn sᶜ F) :
    (∫b,average (ProbabilityTheory.cond μ good) sᶜ W b*F b ∂referenceLaw μ good B)=
      ∫v,W v*F v ∂referenceLaw μ good B := by
  let ρ := (referenceLaw μ good B).prod (Measure.pi fun _ : X => ProbabilityTheory.cond μ good)
  have hi : Integrable (fun p : (X → E) × (X → E) => W (pin sᶜ p.1 p.2)*F p.1) ρ :=
    integrable_continuous ρ
      ⟨_,(W.continuous.comp (pinMap sᶜ).continuous).mul (F.continuous.comp continuous_fst)⟩
  have he (p : (X → E) × (X → E)) : W (pin sᶜ p.1 p.2)*F p.1=(W*F) (pin sᶜ p.1 p.2) := by
    change _=W (pin sᶜ p.1 p.2)*F (pin sᶜ p.1 p.2)
    rw [dependsOn_pin_of_subset hF (Finset.Subset.refl _) p.1 p.2]
  have hm:=measurePreserving_pin μ good B s hs
  have hmap:=integral_map (μ:=ρ) hm.measurable.aemeasurable (W*F).continuous.measurable.aestronglyMeasurable
  rw [hm.map_eq] at hmap
  simp_rw [average_apply,←integral_mul_const]
  rw [←integral_prod _ hi]
  simp_rw [he]
  exact hmap.symm

/-- Density obtained by eliminating only coordinates that are good in the
actual configuration. The original reference measure is retained. -/
def eliminatedWeight (s : Finset X → Finset X) (W : C(X → E,ℝ)) (v : X → E) : ℝ :=
  average (ProbabilityTheory.cond μ good) (s (bad good v))ᶜ W v
omit [IsProbabilityMeasure μ] [IsProbabilityMeasure (ProbabilityTheory.cond μ goodᶜ)] in
lemma eliminatedWeight_pos (s : Finset X → Finset X) (W : C(X → E,ℝ)) (hW : ∀v,0<W v) (v : X → E) :
    0<eliminatedWeight μ good s W v := average_pos _ _ _ hW v
omit [IsProbabilityMeasure μ] [IsProbabilityMeasure (ProbabilityTheory.cond μ goodᶜ)] in
lemma measurable_eliminatedWeight (hg : MeasurableSet good) (s : Finset X → Finset X) (W : C(X → E,ℝ)) :
    Measurable (eliminatedWeight μ good s W) :=
  measurable_finite_fiber_select (bad good) (measurableSet_bad hg)
    (fun B => average (ProbabilityTheory.cond μ good) (s B)ᶜ W) (fun _ => (average _ _ _).continuous.measurable)
omit [IsProbabilityMeasure μ] [IsProbabilityMeasure (ProbabilityTheory.cond μ goodᶜ)] in
lemma norm_eliminatedWeight_le (s : Finset X → Finset X) (W : C(X → E,ℝ)) (v : X → E) :
    ‖eliminatedWeight μ good s W v‖≤‖W‖ := norm_average_apply_le _ _ W v
lemma integrable_eliminatedWeight_mul (hg : MeasurableSet good) (s : Finset X → Finset X) (W F : C(X → E,ℝ)) :
    Integrable (fun v => eliminatedWeight μ good s W v*F v) (Measure.pi fun _ : X => μ) := by
  apply (integrable_const (‖W‖*‖F‖)).mono'
    ((measurable_eliminatedWeight μ good hg s W).mul F.continuous.measurable).aestronglyMeasurable
  filter_upwards [] with v
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul (norm_eliminatedWeight_le μ good s W v) (F.norm_coe_le_norm v) (norm_nonneg _) (norm_nonneg _)

/-- Every retained moment agrees pattern by pattern, including the exact
pattern mass. This permits marked costs to be transferred without conditional
tail assumptions. -/
theorem integral_eliminatedWeight_pattern_mul (hg : MeasurableSet good)
    (s : Finset X → Finset X) (hs : ∀B,Disjoint (s B) B)
    (W F : C(X → E,ℝ)) (B : Finset X) (hF : DependsOn (s B)ᶜ F) :
    (∫v in {v : X → E | bad good v=B},eliminatedWeight μ good s W v*F v ∂Measure.pi (fun _ : X => μ))=
      ∫v in {v : X → E | bad good v=B},W v*F v ∂Measure.pi (fun _ : X => μ) := by
  let P := {v : X → E | bad good v=B}
  have hP : MeasurableSet P := measurableSet_bad hg B
  have he : (fun v => eliminatedWeight μ good s W v*F v)=ᵐ[(Measure.pi (fun _ : X => μ)).restrict P]
      (fun v => average (ProbabilityTheory.cond μ good) (s B)ᶜ W v*F v) := by
    filter_upwards [ae_restrict_mem hP] with v hv
    change bad good v=B at hv
    simp only [eliminatedWeight,hv]
  rw [integral_congr_ae he,←integral_cond_mul hP,←integral_cond_mul hP]
  change (Measure.pi (fun _ : X => μ)).real P*(∫v,_ ∂ProbabilityTheory.cond (Measure.pi (fun _ : X => μ)) P)=_
  have hcond : ProbabilityTheory.cond (Measure.pi (fun _ : X => μ)) P=referenceLaw μ good B := by
    rw [referenceLaw_eq_cond μ good hg B,event_eq_bad]
  rw [hcond]
  congr 1
  exact average_integral_mul μ good B (s B) (hs B) W F hF

theorem integral_eliminatedWeight_mul (hg : MeasurableSet good)
    (s : Finset X → Finset X) (hs : ∀B,Disjoint (s B) B)
    (W F : C(X → E,ℝ)) (hF : ∀B,DependsOn (s B)ᶜ F) :
    (∫v,eliminatedWeight μ good s W v*F v ∂Measure.pi (fun _ : X => μ))=
      ∫v,W v*F v ∂Measure.pi (fun _ : X => μ) := by
  rw [setIntegral_finite_fibers (bad good) (measurableSet_bad hg)
    (integrable_eliminatedWeight_mul μ good hg s W F)]
  have hi : Integrable (fun v => W v*F v) (Measure.pi (fun _ : X => μ)) :=
    integrable_continuous _ (W*F)
  rw [setIntegral_finite_fibers (bad good) (measurableSet_bad hg) hi]
  apply Finset.sum_congr rfl
  intro B _
  exact integral_eliminatedWeight_pattern_mul μ good hg s hs W F B (hF B)


lemma integral_eliminatedWeight (hg : MeasurableSet good)
    (s : Finset X → Finset X) (hs : ∀B,Disjoint (s B) B) (W : C(X → E,ℝ)) :
    (∫v,eliminatedWeight μ good s W v ∂Measure.pi (fun _ : X => μ))=
      ∫v,W v ∂Measure.pi (fun _ : X => μ) := by
  have h:=integral_eliminatedWeight_mul μ good hg s hs W (1:C(X → E,ℝ)) (fun _ _ _ _ => rfl)
  simpa only [ContinuousMap.one_apply,mul_one] using h

def eliminatedLaw (s : Finset X → Finset X) (W : C(X → E,ℝ)) : Measure (X → E) :=
  (Measure.pi (fun _ : X => μ)).tilted (fun v => Real.log (eliminatedWeight μ good s W v))

lemma eliminatedLaw_probability (hg : MeasurableSet good)
    (s : Finset X → Finset X) (W : C(X → E,ℝ)) (hW : ∀v,0<W v) :
    IsProbabilityMeasure (eliminatedLaw μ good s W) := by
  apply isProbabilityMeasure_tilted
  have hi:=integrable_eliminatedWeight_mul μ good hg s W (1:C(X → E,ℝ))
  simpa only [Real.exp_log (eliminatedWeight_pos μ good s W hW _),ContinuousMap.one_apply,mul_one] using hi

/-- Exact normalized transport of retained moments, with no conditional
probability estimate assumed. -/
theorem integral_eliminatedLaw (hg : MeasurableSet good)
    (s : Finset X → Finset X) (hs : ∀B,Disjoint (s B) B)
    (W F : C(X → E,ℝ)) (hW : ∀v,0<W v) (hF : ∀B,DependsOn (s B)ᶜ F) :
    (∫v,F v ∂eliminatedLaw μ good s W)=
      ∫v,F v ∂(Measure.pi (fun _ : X => μ)).tilted (fun v => Real.log (W v)) := by
  rw [eliminatedLaw,integral_tilted_eq_ratio,integral_tilted_eq_ratio]
  simp only [Real.exp_log (eliminatedWeight_pos μ good s W hW _),Real.exp_log (hW _)]
  rw [integral_eliminatedWeight μ good hg s hs W,integral_eliminatedWeight_mul μ good hg s hs W F hF]

/-- Retained marked moments agree on each exact defect pattern, before
summing patterns or averaging any external background. -/
theorem setIntegral_eliminatedLaw_pattern (hg : MeasurableSet good)
    (s : Finset X → Finset X) (hs : ∀B,Disjoint (s B) B)
    (W F : C(X → E,ℝ)) (hW : ∀v,0<W v) (B : Finset X) (hF : DependsOn (s B)ᶜ F) :
    (∫v in {v : X → E | bad good v=B},F v ∂eliminatedLaw μ good s W)=
      ∫v in {v : X → E | bad good v=B},F v ∂(Measure.pi (fun _ : X => μ)).tilted (fun v => Real.log (W v)) := by
  have hP:=measurableSet_bad hg B
  rw [eliminatedLaw,setIntegral_tilted' _ _ hP,setIntegral_tilted' _ _ hP]
  simp only [Real.exp_log (eliminatedWeight_pos μ good s W hW _),Real.exp_log (hW _),smul_eq_mul,div_mul_eq_mul_div]
  rw [integral_div,integral_div,integral_eliminatedWeight μ good hg s hs W,
    integral_eliminatedWeight_pattern_mul μ good hg s hs W F B hF]


end Mettapedia.QuantumTheory.YangMills.WilsonPinnedIntegral.CoordinatePattern


/-! Parameter-dependent protected integration preserves the original marginal,
pattern events and every held moment. -/
namespace Mettapedia.QuantumTheory.YangMills.WilsonPinnedIntegral.CoordinatePattern
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
open Mettapedia.ProbabilityTheory.ConditionalMoments
open WilsonLocalResponse
open scoped BigOperators
variable {C X E : Type*} [Fintype X] [DecidableEq X]
  [TopologicalSpace C] [CompactSpace C] [MeasurableSpace C] [BorelSpace C] [SecondCountableTopology C]
  [TopologicalSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (μ : Measure C) (ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (good : Set E) [IsProbabilityMeasure (ProbabilityTheory.cond ν good)]
  [IsProbabilityMeasure (ProbabilityTheory.cond ν goodᶜ)]

def fiberWeight (W : C(C × (X → E),ℝ)) (c : C) : C(X → E,ℝ) :=
  ⟨fun v => W (c,v),W.continuous.comp (continuous_const.prodMk continuous_id)⟩

def jointEliminatedWeight (s : C → Finset X → Finset X) (W : C(C × (X → E),ℝ))
    (p : C × (X → E)) : ℝ := eliminatedWeight ν good (s p.1) (fiberWeight W p.1) p.2

omit [MeasurableSpace C] [BorelSpace C] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure (ProbabilityTheory.cond ν goodᶜ)] in
lemma continuous_jointAverage (D : Finset X) (W : C(C × (X → E),ℝ)) :
    Continuous (fun p : C × (X → E) => average (ProbabilityTheory.cond ν good) D (fiberWeight W p.1) p.2) := by
  change Continuous (fun p : C × (X → E) =>
    ∫v,W (p.1,pin D p.2 v) ∂Measure.pi (fun _ : X => ProbabilityTheory.cond ν good))
  apply continuous_integral_compact (Measure.pi fun _ : X => ProbabilityTheory.cond ν good)
    (fun z : (C × (X → E)) × (X → E) => W (z.1.1,pin D z.1.2 z.2))
  exact W.continuous.comp (continuous_fst.fst.prodMk
    ((pinMap D).continuous.comp (continuous_fst.snd.prodMk continuous_snd)))

lemma measurable_jointEliminatedWeight (hg : MeasurableSet good)
    (s : C → Finset X → Finset X) (hs : ∀B D,MeasurableSet {c | s c B=D})
    (W : C(C × (X → E),ℝ)) : Measurable (jointEliminatedWeight ν good s W) := by
  apply measurable_finite_fiber_select (fun p : C × (X → E) => bad good p.2)
    (fun B => (measurableSet_bad hg B).preimage measurable_snd)
    (fun B p => average (ProbabilityTheory.cond ν good) (s p.1 B)ᶜ (fiberWeight W p.1) p.2)
  intro B
  apply measurable_finite_fiber_select (fun p : C × (X → E) => s p.1 B)
    (fun D => (hs B D).preimage measurable_fst)
    (fun D p => average (ProbabilityTheory.cond ν good) Dᶜ (fiberWeight W p.1) p.2)
  intro D
  exact (continuous_jointAverage ν good Dᶜ W).measurable

omit [CompactSpace C] [MeasurableSpace C] [BorelSpace C] [SecondCountableTopology C]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure (ProbabilityTheory.cond ν goodᶜ)] in
lemma jointEliminatedWeight_pos (s : C → Finset X → Finset X) (W : C(C × (X → E),ℝ))
    (hW : ∀p,0<W p) (p : C × (X → E)) : 0<jointEliminatedWeight ν good s W p :=
  eliminatedWeight_pos ν good (s p.1) (fiberWeight W p.1) (fun v => hW (p.1,v)) p.2

omit [MeasurableSpace C] [BorelSpace C] [SecondCountableTopology C]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure (ProbabilityTheory.cond ν goodᶜ)] in
lemma norm_jointEliminatedWeight_le (s : C → Finset X → Finset X) (W : C(C × (X → E),ℝ))
    (p : C × (X → E)) : ‖jointEliminatedWeight ν good s W p‖≤‖W‖ := by
  unfold jointEliminatedWeight eliminatedWeight
  rw [average_apply]
  simpa only [probReal_univ,mul_one,fiberWeight,ContinuousMap.coe_mk] using
    norm_integral_le_of_norm_le_const (μ:=Measure.pi fun _ : X => ProbabilityTheory.cond ν good)
      (ae_of_all _ (fun v => W.norm_coe_le_norm (p.1,pin (s p.1 (bad good p.2))ᶜ p.2 v)))

lemma integrable_jointEliminatedWeight_mul (hg : MeasurableSet good)
    (s : C → Finset X → Finset X) (hs : ∀B D,MeasurableSet {c | s c B=D})
    (W F : C(C × (X → E),ℝ)) :
    Integrable (fun p => jointEliminatedWeight ν good s W p*F p) (μ.prod (Measure.pi fun _ : X => ν)) := by
  apply (integrable_const (‖W‖*‖F‖)).mono'
    ((measurable_jointEliminatedWeight ν good hg s hs W).mul F.continuous.measurable).aestronglyMeasurable
  filter_upwards [] with p
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul (norm_jointEliminatedWeight_le ν good s W p) (F.norm_coe_le_norm p)
    (norm_nonneg _) (norm_nonneg _)

theorem integral_jointEliminatedWeight_pattern_mul (hg : MeasurableSet good)
    (s : C → Finset X → Finset X) (hs : ∀B D,MeasurableSet {c | s c B=D})
    (hsB : ∀c B,Disjoint (s c B) B) (W F : C(C × (X → E),ℝ))
    (U : Set C) (B : Finset X) (hF : ∀c,DependsOn (s c B)ᶜ (fiberWeight F c)) :
    (∫p in U ×ˢ {v : X → E | bad good v=B},jointEliminatedWeight ν good s W p*F p
      ∂μ.prod (Measure.pi fun _ : X => ν))=
    ∫p in U ×ˢ {v : X → E | bad good v=B},W p*F p ∂μ.prod (Measure.pi fun _ : X => ν) := by
  have hi : Integrable (fun p => W p*F p) (μ.prod (Measure.pi fun _ : X => ν)) :=
    integrable_continuous _ ⟨_,W.continuous.mul F.continuous⟩
  rw [setIntegral_prod _ (integrable_jointEliminatedWeight_mul μ ν good hg s hs W F).integrableOn,
    setIntegral_prod (fun p => W p*F p) hi.integrableOn]
  apply integral_congr_ae
  exact ae_of_all _ (fun c => integral_eliminatedWeight_pattern_mul ν good hg (s c) (hsB c)
    (fiberWeight W c) (fiberWeight F c) B (hF c))

theorem integral_jointEliminatedWeight_mul (hg : MeasurableSet good)
    (s : C → Finset X → Finset X) (hs : ∀B D,MeasurableSet {c | s c B=D})
    (hsB : ∀c B,Disjoint (s c B) B) (W F : C(C × (X → E),ℝ))
    (hF : ∀c B,DependsOn (s c B)ᶜ (fiberWeight F c)) :
    (∫p,jointEliminatedWeight ν good s W p*F p ∂μ.prod (Measure.pi fun _ : X => ν))=
      ∫p,W p*F p ∂μ.prod (Measure.pi fun _ : X => ν) := by
  have hi : Integrable (fun p => W p*F p) (μ.prod (Measure.pi fun _ : X => ν)) :=
    integrable_continuous _ ⟨_,W.continuous.mul F.continuous⟩
  rw [integral_prod _ (integrable_jointEliminatedWeight_mul μ ν good hg s hs W F),
    integral_prod (fun p => W p*F p) hi]
  apply integral_congr_ae
  exact ae_of_all _ (fun c => integral_eliminatedWeight_mul ν good hg (s c) (hsB c)
    (fiberWeight W c) (fiberWeight F c) (hF c))

lemma integral_jointEliminatedWeight (hg : MeasurableSet good)
    (s : C → Finset X → Finset X) (hs : ∀B D,MeasurableSet {c | s c B=D})
    (hsB : ∀c B,Disjoint (s c B) B) (W : C(C × (X → E),ℝ)) :
    (∫p,jointEliminatedWeight ν good s W p ∂μ.prod (Measure.pi fun _ : X => ν))=
      ∫p,W p ∂μ.prod (Measure.pi fun _ : X => ν) := by
  have h:=integral_jointEliminatedWeight_mul μ ν good hg s hs hsB W (1:C(C × (X → E),ℝ))
    (fun c B _ _ _ => rfl)
  simpa only [ContinuousMap.one_apply,mul_one] using h

def jointEliminatedLaw (s : C → Finset X → Finset X) (W : C(C × (X → E),ℝ)) :
    Measure (C × (X → E)) :=
  (μ.prod (Measure.pi fun _ : X => ν)).tilted (fun p => Real.log (jointEliminatedWeight ν good s W p))

lemma jointEliminatedLaw_probability (hg : MeasurableSet good)
    (s : C → Finset X → Finset X) (hs : ∀B D,MeasurableSet {c | s c B=D})
    (W : C(C × (X → E),ℝ)) (hW : ∀p,0<W p) : IsProbabilityMeasure (jointEliminatedLaw μ ν good s W) := by
  apply isProbabilityMeasure_tilted
  have hi:=integrable_jointEliminatedWeight_mul μ ν good hg s hs W (1:C(C × (X → E),ℝ))
  simpa only [Real.exp_log (jointEliminatedWeight_pos ν good s W hW _),ContinuousMap.one_apply,mul_one] using hi

theorem setIntegral_jointEliminatedLaw_pattern (hg : MeasurableSet good)
    (s : C → Finset X → Finset X) (hs : ∀B D,MeasurableSet {c | s c B=D})
    (hsB : ∀c B,Disjoint (s c B) B) (W F : C(C × (X → E),ℝ)) (hW : ∀p,0<W p)
    (U : Set C) (hU : MeasurableSet U) (B : Finset X) (hF : ∀c,DependsOn (s c B)ᶜ (fiberWeight F c)) :
    (∫p in U ×ˢ {v : X → E | bad good v=B},F p ∂jointEliminatedLaw μ ν good s W)=
      ∫p in U ×ˢ {v : X → E | bad good v=B},F p
        ∂(μ.prod (Measure.pi fun _ : X => ν)).tilted (fun p => Real.log (W p)) := by
  have hP:=hU.prod (measurableSet_bad hg B)
  rw [jointEliminatedLaw,setIntegral_tilted' _ _ hP,setIntegral_tilted' _ _ hP]
  simp only [Real.exp_log (jointEliminatedWeight_pos ν good s W hW _),Real.exp_log (hW _),
    smul_eq_mul,div_mul_eq_mul_div]
  rw [integral_div,integral_div,integral_jointEliminatedWeight μ ν good hg s hs hsB W,
    integral_jointEliminatedWeight_pattern_mul μ ν good hg s hs hsB W F U B hF]

lemma integral_jointEliminatedLaw_disintegration_bounded (hg : MeasurableSet good)
    (s : C → Finset X → Finset X) (hs : ∀B D,MeasurableSet {c | s c B=D})
    (hsB : ∀c B,Disjoint (s c B) B) (W : C(C × (X → E),ℝ)) (hW : ∀p,0<W p)
    (F : C × (X → E) → ℝ) (hF : Measurable F) (K : ℝ) (hFK : ∀p,‖F p‖≤K) :
    (∫p,F p ∂jointEliminatedLaw μ ν good s W)=
      ∫c,∫v,F (c,v) ∂eliminatedLaw ν good (s c) (fiberWeight W c)
        ∂fiberMarginal μ (Measure.pi fun _ : X => ν) (fun p => Real.log (W p)) := by
  have hlog : Continuous (fun p => Real.log (W p)) := W.continuous.log (fun p => (hW p).ne')
  have hiQ : Integrable (jointEliminatedWeight ν good s W) (μ.prod (Measure.pi fun _ : X => ν)) := by
    have h:=integrable_jointEliminatedWeight_mul μ ν good hg s hs W (1:C(C × (X → E),ℝ))
    simpa only [ContinuousMap.one_apply,mul_one] using h
  have hi : Integrable (fun p => jointEliminatedWeight ν good s W p*F p)
      (μ.prod (Measure.pi fun _ : X => ν)) :=
    hiQ.mul_bdd hF.aestronglyMeasurable (ae_of_all _ hFK)
  rw [jointEliminatedLaw,integral_tilted_eq_ratio,
    integral_fiberMarginal μ (Measure.pi fun _ : X => ν) _ hlog]
  simp only [Real.exp_log (jointEliminatedWeight_pos ν good s W hW _),Real.exp_log (hW _)]
  rw [integral_jointEliminatedWeight μ ν good hg s hs hsB W]
  congr 1
  rw [integral_prod _ hi]
  apply integral_congr_ae
  apply ae_of_all
  intro c
  have hz : 0<∫v,W (c,v) ∂Measure.pi (fun _ : X => ν) := by
    have h:=integral_exp_pos_compact (Measure.pi fun _ : X => ν)
      (fun v => Real.log (W (c,v))) (hlog.comp (continuous_const.prodMk continuous_id))
    simpa only [Real.exp_log (hW _)] using h
  dsimp only
  rw [eliminatedLaw,integral_tilted_eq_ratio]
  simp only [Real.exp_log (eliminatedWeight_pos ν good (s c) (fiberWeight W c) (fun v => hW (c,v)) _)]
  rw [integral_eliminatedWeight ν good hg (s c) (hsB c) (fiberWeight W c)]
  change (∫v,eliminatedWeight ν good (s c) (fiberWeight W c) v*F (c,v) ∂Measure.pi (fun _ : X => ν))=
    (∫v,W (c,v) ∂Measure.pi (fun _ : X => ν))*
      ((∫v,eliminatedWeight ν good (s c) (fiberWeight W c) v*F (c,v) ∂Measure.pi (fun _ : X => ν))/
        (∫v,W (c,v) ∂Measure.pi (fun _ : X => ν)))
  exact (mul_div_cancel₀ _ hz.ne').symm

theorem integral_jointEliminatedLaw (hg : MeasurableSet good)
    (s : C → Finset X → Finset X) (hs : ∀B D,MeasurableSet {c | s c B=D})
    (hsB : ∀c B,Disjoint (s c B) B) (W F : C(C × (X → E),ℝ)) (hW : ∀p,0<W p)
    (hF : ∀c B,DependsOn (s c B)ᶜ (fiberWeight F c)) :
    (∫p,F p ∂jointEliminatedLaw μ ν good s W)=
      ∫p,F p ∂(μ.prod (Measure.pi fun _ : X => ν)).tilted (fun p => Real.log (W p)) := by
  rw [jointEliminatedLaw,integral_tilted_eq_ratio,integral_tilted_eq_ratio]
  simp only [Real.exp_log (jointEliminatedWeight_pos ν good s W hW _),Real.exp_log (hW _)]
  rw [integral_jointEliminatedWeight μ ν good hg s hs hsB W,
    integral_jointEliminatedWeight_mul μ ν good hg s hs hsB W F hF]


/-- Events of the exact common pattern and the retained parameter keep their
original probabilities under parameter-dependent coordinate elimination. -/
theorem measure_jointEliminatedLaw_event (hg : MeasurableSet good)
    (s : C → Finset X → Finset X) (hs : ∀B D,MeasurableSet {c | s c B=D})
    (hsB : ∀c B,Disjoint (s c B) B) (W : C(C × (X → E),ℝ)) (hW : ∀p,0<W p)
    (U : Set C) (hU : MeasurableSet U) (Q : Finset X → Prop) :
    jointEliminatedLaw μ ν good s W (U ×ˢ {v | Q (bad good v)})=
      (μ.prod (Measure.pi fun _ : X => ν)).tilted (fun p => Real.log (W p)) (U ×ˢ {v | Q (bad good v)}) := by
  let μ₁:=jointEliminatedLaw μ ν good s W
  let μ₀:=(μ.prod (Measure.pi fun _ : X => ν)).tilted (fun p => Real.log (W p))
  have : IsProbabilityMeasure μ₁:=jointEliminatedLaw_probability μ ν good hg s hs W hW
  have : IsProbabilityMeasure μ₀:=by
    apply isProbabilityMeasure_tilted
    simpa only [Real.exp_log (hW _)] using integrable_continuous (μ.prod (Measure.pi fun _ : X => ν)) W
  have hp (B : Finset X) : MeasurableSet {p : C × (X → E) | bad good p.2=B} :=
    (measurableSet_bad hg B).preimage measurable_snd
  have hpat (B : Finset X) : μ₁ (U ×ˢ {v | bad good v=B})=μ₀ (U ×ˢ {v | bad good v=B}) := by
    have h:=setIntegral_jointEliminatedLaw_pattern μ ν good hg s hs hsB W (1:C(C × (X → E),ℝ))
      hW U hU B (fun _ _ _ _ => rfl)
    simp only [ContinuousMap.one_apply,setIntegral_const,smul_eq_mul,mul_one] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ _) (measure_ne_top μ₀ _)).mp h
  have he (B : Finset X) : {p : C × (X → E) | bad good p.2=B}∩(U ×ˢ Set.univ)=U ×ˢ {v | bad good v=B} := by
    ext p
    simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_prod,Set.mem_univ,and_true]
    exact and_comm
  have hh:=measure_predicate_of_finite_fibers (μ₁.restrict (U ×ˢ Set.univ))
    (μ₀.restrict (U ×ˢ Set.univ)) (fun p : C × (X → E) => bad good p.2) hp
    (fun B => by rw [Measure.restrict_apply (hp B),Measure.restrict_apply (hp B),he B];exact hpat B) Q
  have hQ : MeasurableSet {p : C × (X → E) | Q (bad good p.2)} := by
    have hmeas : Measurable (fun p : C × (X → E) => bad good p.2) :=
      measurable_to_countable' hp
    exact (Set.to_countable {B : Finset X | Q B}).measurableSet.preimage hmeas
  rw [Measure.restrict_apply hQ,Measure.restrict_apply hQ] at hh
  have hset : {p : C × (X → E) | Q (bad good p.2)}∩(U ×ˢ Set.univ)=U ×ˢ {v | Q (bad good v)} := by
    ext p
    simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_prod,Set.mem_univ,and_true]
    exact and_comm
  rw [hset] at hh
  exact hh

end Mettapedia.QuantumTheory.YangMills.WilsonPinnedIntegral.CoordinatePattern


open scoped BigOperators
namespace Mettapedia.QuantumTheory.YangMills.WilsonPinnedIntegral
open WilsonLocalResponse Mettapedia.ProbabilityTheory.ConditionalMoments

/-- Matching the exterior on every interaction touching a region preserves
all energy increments inside that region. Distant exterior values are arbitrary. -/
theorem sum_increment_updateFinset_of_collar
    {X E P : Type*} [DecidableEq X] [Fintype P]
    (φ : P → (X → E) → ℝ) (support : P → Finset X)
    (hφ : ∀p,DependsOn (support p) (φ p)) (s : Finset X) (b b' : X → E)
    (hcollar : ∀p,(∃i∈s,i∈support p)→∀j∈support p,j∉s→b j=b' j)
    (A A₀ : s → E) :
    (∑p,φ p (Function.updateFinset b s A))-(∑p,φ p (Function.updateFinset b s A₀))=
      (∑p,φ p (Function.updateFinset b' s A))-(∑p,φ p (Function.updateFinset b' s A₀)) :=by
  simp only [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : ∃i∈s,i∈support p
  · have he (B : s → E) : φ p (Function.updateFinset b s B)=φ p (Function.updateFinset b' s B) :=by
      apply hφ p
      intro j hj
      by_cases hs : j∈s
      · simp only [Function.updateFinset,dite_eq_left hs]
      · simp only [Function.updateFinset,dite_eq_right hs]
        exact hcollar p hp j hj hs
    rw [he A,he A₀]
  · have he (d : X → E) : φ p (Function.updateFinset d s A)=φ p (Function.updateFinset d s A₀) :=by
      apply hφ p
      intro j hj
      have hs : j∉s:=fun hs=>hp ⟨j,hs,hj⟩
      simp only [Function.updateFinset,dite_eq_right hs]
    rw [he b,he b',sub_self,sub_self]

/-- The exact normalized conditional laws agree when their exterior fields
agree on the interaction collar. Every outside-only contribution cancels. -/
theorem tilted_sum_updateFinset_eq_of_collar
    {X E P : Type*} [DecidableEq X] [Fintype P] [MeasurableSpace E]
    (φ : P → (X → E) → ℝ) (support : P → Finset X)
    (hφ : ∀p,DependsOn (support p) (φ p)) (s : Finset X) (b b' : X → E)
    (hcollar : ∀p,(∃i∈s,i∈support p)→∀j∈support p,j∉s→b j=b' j)
    (A₀ : s → E) (μ : Measure (s → E)) :
    μ.tilted (fun A=> -(∑p,φ p (Function.updateFinset b s A)))=
      μ.tilted (fun A=> -(∑p,φ p (Function.updateFinset b' s A))) :=by
  apply tilted_neg_eq_of_sub_eq μ _ _ A₀
  exact ae_of_all _ (fun A=>sum_increment_updateFinset_of_collar φ support hφ s b b' hcollar A A₀)

end Mettapedia.QuantumTheory.YangMills.WilsonPinnedIntegral
