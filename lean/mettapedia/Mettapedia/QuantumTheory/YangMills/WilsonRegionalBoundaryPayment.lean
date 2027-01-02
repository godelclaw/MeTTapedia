import Mettapedia.QuantumTheory.YangMills.WilsonRegionalNormalization
import Mettapedia.QuantumTheory.YangMills.WilsonFieldPartition

/-!
# Physical bad-cell payment with an explicit boundary partition ratio

Fix a flat retained field, allowing nontrivial flat holonomy. The incoming
energy is bounded above and below by the Wilson action; examples are the
actual Wilson starting action and the complete integer-path kinetic reference.
The exact averaged kernel is included, with all of its normalizers.

For a finite set `S` of rooted coordinates, an arbitrary exterior `xi`, and
selected physical bad cells `B`, the thermal source estimate is

  integral exp(t*beta*F) * badMask * W_xi / Z_identity
    <= exp(h*card(S) - a*p^2*card(B)/16384 - beta*a*mass_exterior/4).

Here `0 < beta`, `4*beta <= s <= 8*beta`, `t <= 1/2`, `p > 0`,
`0 <= F <= E`, `a = wilsonReserve/65544`, and
`h = 8*log(4*(512*referenceUpper+2)/a)`. These constants precede volume,
reference index, fields and sets. The physical cutoff is at `p/sqrt(beta)`.

The left side is exactly `(Z_xi/Z_identity)` times the actual conditional
insertion. The boundary ratio is not discarded or assumed to equal one.
Entropy counts every integrated coordinate, not only bad cells. The complete
exterior cost occurs once. Localizing and allocating it among multiple
connected activities, nonflat retained fields, and comparison with later
Wilson-generated priors require separate estimates.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open MeasureTheory Finset
open scoped Classical Quaternion Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonRegionalBoundaryPayment
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonBlockIntegration
open SU2WilsonAveragedBlock SU2WilsonAveragedRooted SU2WilsonAveragedEntropy SU2WilsonAveragedKernel SU2WilsonAveragedPaths
open WilsonRegionalNormalization WilsonFieldPartition WilsonKineticResponse WilsonKineticCompletion StrongCouplingTwist

private lemma ci {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {f : X→ℝ} (hf : Continuous f) :
    Integrable f μ := CompactTransferGap.IntegralKernel.integrable_continuous_fun μ hf

def exteriorMass {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (ξ : ι→SU2) : ℝ :=
  ∑i : {i // i∉S},potential (ξ i)

lemma exteriorMass_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (ξ : ι→SU2) :
    0≤exteriorMass S ξ := sum_nonneg (fun _ _=>(potential_bounds _).1)

lemma mass_update {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (ξ : ι→SU2) (u : S→SU2) :
    mass (Function.updateFinset ξ S u)=mass u+exteriorMass S ξ := by
  let f:=fun i : ι=>potential (Function.updateFinset ξ S u i)
  have h : (∑i : S,f i)+(∑i : {i : ι // i∉S},f i)=∑i : ι,f i := by
    rw [sum_coe_sort S f,←sum_subtype (p:=fun i : ι=>i∉S) Sᶜ (fun i=>mem_compl) f]
    exact sum_add_sum_compl S f
  change (∑i,f i)=_
  rw [←h]
  apply congrArg₂ (fun a b : ℝ=>a+b)
  · apply sum_congr rfl
    intro i _
    simp only [f,Function.updateFinset,dite_eq_left i.property]
  · unfold exteriorMass
    apply sum_congr rfl
    intro i _
    simp only [f,Function.updateFinset,dite_eq_right i.property]

def boundaryWeight {n : ℕ} (β s : ℝ) (E : C(Field (doubleIndex n),ℝ))
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) : C(S→SU2,ℝ) :=
  ⟨fun u=>Real.exp (-cost β s E V (Function.updateFinset ξ S u)),by
    apply Real.continuous_exp.comp
    exact ((continuous_cost β s E V).comp (WilsonPinnedIntegral.continuous_updateFinset ξ S)).neg⟩

def boundaryPartition {n : ℕ} (β s : ℝ) (E : C(Field (doubleIndex n),ℝ))
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) : ℝ :=
  ∫u,boundaryWeight β s E V S ξ u

lemma boundaryPartition_pos {n : ℕ} (β s : ℝ) (E : C(Field (doubleIndex n),ℝ))
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) :
    0<boundaryPartition β s E V S ξ :=
  WilsonBlockElimination.partition_pos volume _ (fun _=>Real.exp_pos _)

def boundaryPartitionRatio {n : ℕ} (β s : ℝ) (E : C(Field (doubleIndex n),ℝ))
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) : ℝ :=
  boundaryPartition β s E V S ξ/regionPartition β s E V S

lemma ratio_mul_conditional {n : ℕ} (β s : ℝ) (E : C(Field (doubleIndex n),ℝ))
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) (F : (S→SU2)→ℝ) :
    boundaryPartitionRatio β s E V S ξ*
      ((∫u,F u*boundaryWeight β s E V S ξ u)/boundaryPartition β s E V S ξ)=
      (∫u,F u*boundaryWeight β s E V S ξ u)/regionPartition β s E V S := by
  unfold boundaryPartitionRatio
  field_simp [(boundaryPartition_pos β s E V S ξ).ne', (regionPartition_pos β s E V S).ne']

/-- The boundary ratio stays in the estimate; the witness can be caused by
interior or exterior coordinates. -/
theorem boundary_bad_source {n : ℕ} {β s t δ : ℝ} (hβ : 0<β)
    (hs : 4*β≤s) (hs8 : s≤8*β) (ht : t≤1/2)
    (E : C(Field (doubleIndex n),ℝ))
    (hElo : ∀U,WilsonKineticReference.wilsonReserve*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U≤E U)
    (hEhi : ∀U,E U≤referenceUpper*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (S : Finset (RootIndex n)) (ξ : RootConfig n) (F B : C(S→SU2,ℝ))
    (hF : ∀u,0≤F u ∧ F u≤E (rootedSection n V (Function.updateFinset ξ S u)))
    (hB : ∀u,0≤B u ∧ B u≤1)
    (hzero : ∀u,mass (Function.updateFinset ξ S u)<δ→B u=0) :
    (∫u,Real.exp (t*β*F u)*B u*boundaryWeight β s E V S ξ u)/regionPartition β s E V S≤
      Real.exp (entropyPerCoordinate*S.card-β*lowerRate*δ/4-β*lowerRate*exteriorMass S ξ/4) := by
  let C:= -β*lowerRate*δ/4-β*lowerRate*exteriorMass S ξ/4
  have hp (u : S→SU2) :
      Real.exp (t*β*F u)*B u*boundaryWeight β s E V S ξ u≤
        Real.exp C*Real.exp (-(β*lowerRate/4)*mass u) := by
    by_cases hu : δ≤mass (Function.updateFinset ξ S u)
    · have hm:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hB u).2 (Real.exp_pos (t*β*F u)).le)
        (show 0≤boundaryWeight β s E V S ξ u from (Real.exp_pos _).le)
      simp only [mul_one] at hm
      apply hm.trans
      change Real.exp _*Real.exp _≤_
      rw [←Real.exp_add,←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hc:=sourced_cost_lower hβ.le hs ht E hElo V (Function.updateFinset ξ S u)
        (F u) (hF u).1 (hF u).2
      have hd:=mul_le_mul_of_nonneg_left hu (show 0≤β*lowerRate from mul_nonneg hβ.le lowerRate_pos.le)
      rw [mass_update S ξ u] at hc hd
      dsimp only [C]
      nlinarith only [hc,hd]
    · rw [hzero u (lt_of_not_ge hu),mul_zero,zero_mul]
      positivity
  have hn : (∫u,Real.exp (t*β*F u)*B u*boundaryWeight β s E V S ξ u)≤
      Real.exp C*Thermal.laplace (β*lowerRate/4)^S.card := by
    rw [show Thermal.laplace (β*lowerRate/4)^S.card=
      ∫u : S→SU2,Real.exp (-(β*lowerRate/4)*mass u) by
        rw [SU2WilsonAveragedRegional.integral_exp_coordinatePotential,Fintype.card_coe],
      ←integral_const_mul]
    exact integral_mono (ci volume (by fun_prop))
      (ci volume (by dsimp only [mass];unfold SU2HaarLaplace.coordinatePotential;fun_prop)) hp
  have hpow:=pow_le_pow_left₀ (Thermal.laplace_pos _).le (laplace_ratio hβ) S.card
  rw [mul_pow,←Real.exp_nat_mul] at hpow
  have he : Real.exp C*Real.exp ((S.card:ℝ)*entropyPerCoordinate)=
      Real.exp (entropyPerCoordinate*S.card-β*lowerRate*δ/4-β*lowerRate*exteriorMass S ξ/4) := by
    rw [←Real.exp_add]
    congr 1
    dsimp only [C]
    ring
  apply (div_le_iff₀ (regionPartition_pos β s E V S)).mpr
  calc
    _≤Real.exp C*Thermal.laplace (β*lowerRate/4)^S.card:=hn
    _≤Real.exp C*(Real.exp ((S.card:ℝ)*entropyPerCoordinate)*Thermal.laplace (β*upperRate)^S.card):=
      mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _=Real.exp (entropyPerCoordinate*S.card-β*lowerRate*δ/4-β*lowerRate*exteriorMass S ξ/4)*
        Thermal.laplace (β*upperRate)^S.card:=by rw [←mul_assoc,he]
    _≤_:=mul_le_mul_of_nonneg_left
      (regionPartition_lower hβ.le (by linarith only [hs,hβ]) hs8 E hEhi V hV S) (Real.exp_pos _).le

lemma badMask_bounds {n : ℕ} (θ : ℝ) (B : Finset (Site 4 n)) (U : Field n) :
    0≤badMask θ B U ∧ badMask θ B U≤1 := by
  have hn (x : Site 4 n) : 0≤1-cellGood θ x U:=sub_nonneg.mpr (cellGood_bounds θ x U).2
  exact ⟨prod_nonneg (fun x _=>hn x),prod_le_one₀ (fun x _=>hn x)
    (fun x _=>by have h:=(cellGood_bounds θ x U).1;linarith only [h])⟩

lemma badMask_action {n : ℕ} {θ : ℝ} (hθ : 0<θ) (B : Finset (Site 4 n)) (U : Field n)
    (hne : badMask θ B U≠0) :
    θ^2/8*B.card≤SU2WilsonAssembly.ScaleTwo.totalAction n U := by
  have hw (x : Site 4 n) (hx : x∈B) : ∃a : Plane 4,θ/2<‖chord (WilsonKineticReference.basedPlaquette U x (x,a))‖ := by
    apply cellBad_witness hθ x U
    have hn : 1-cellGood θ x U≠0 := by
      intro hz
      exact hne (prod_eq_zero hx hz)
    exact lt_of_le_of_ne (sub_nonneg.mpr (cellGood_bounds θ x U).2) (Ne.symm hn)
  apply (witness_energy_lower hθ B U hw).trans
  change (∑p∈B ×ˢ (univ : Finset (Plane 4)),potential (holonomy (fun i=>U (linkAt p i))))≤_
  rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>(potential_bounds _).1)

lemma badMask_mass {n : ℕ} {θ : ℝ} (hθ : 0<θ) (B : Finset (Site 4 (doubleIndex n)))
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (u : RootConfig n) (hne : badMask θ B (rootedSection n V u)≠0) :
    θ^2/4096*B.card≤mass u := by
  have h:=badMask_action hθ B (rootedSection n V u) hne
  have h':=action_le_rootedDistance V (rootedSection n V u)
  rw [hV,mul_zero,add_zero,rootedDistance_rootedSection] at h'
  change _≤512*mass u at h'
  nlinarith only [h,h']


/-- The physical selected-cell cutoff on a fixed rooted fiber. -/
def boundaryBadMask {n : ℕ} (θ : ℝ) (B : Finset (Site 4 (doubleIndex n)))
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) : C(S→SU2,ℝ) :=
  ⟨fun u=>badMask θ B (rootedSection n V (Function.updateFinset ξ S u)),by
    unfold badMask
    apply continuous_finsetProd
    intro x _
    apply continuous_const.sub
    exact (continuous_cellGood θ x).comp ((continuous_rootedSection n V).comp
      (WilsonPinnedIntegral.continuous_updateFinset ξ S))⟩

/-- Each selected physical bad cell pays its witness cost. This estimate is
relative to the identity-exterior partition, with arbitrary actual exterior. -/
theorem physical_bad_source {n : ℕ} {β s t θ : ℝ} (hβ : 0<β)
    (hs : 4*β≤s) (hs8 : s≤8*β) (ht : t≤1/2) (hθ : 0<θ)
    (E : C(Field (doubleIndex n),ℝ))
    (hElo : ∀U,WilsonKineticReference.wilsonReserve*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U≤E U)
    (hEhi : ∀U,E U≤referenceUpper*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (S : Finset (RootIndex n)) (ξ : RootConfig n) (F : C(S→SU2,ℝ))
    (hF : ∀u,0≤F u ∧ F u≤E (rootedSection n V (Function.updateFinset ξ S u)))
    (B : Finset (Site 4 (doubleIndex n))) :
    (∫u,Real.exp (t*β*F u)*boundaryBadMask θ B V S ξ u*boundaryWeight β s E V S ξ u)/
      regionPartition β s E V S≤
      Real.exp (entropyPerCoordinate*S.card-β*lowerRate*θ^2*B.card/16384-
        β*lowerRate*exteriorMass S ξ/4) := by
  have h:=boundary_bad_source (δ:=θ^2/4096*B.card) hβ hs hs8 ht E hElo hEhi V hV S ξ F
    (boundaryBadMask θ B V S ξ) (hF) (fun u=>badMask_bounds θ B _)
    (fun u hu=>by
      by_contra hn
      exact not_lt_of_ge (badMask_mass hθ B V hV _ hn) hu)
  refine h.trans_eq (congrArg Real.exp ?_)
  ring

/-- Thermal witness payment with constants chosen before volume, flat retained
field, boundary and selected cells. -/
theorem thermal_bad_source {n : ℕ} {β s t p : ℝ} (hβ : 0<β)
    (hs : 4*β≤s) (hs8 : s≤8*β) (ht : t≤1/2) (hp : 0<p)
    (E : C(Field (doubleIndex n),ℝ))
    (hElo : ∀U,WilsonKineticReference.wilsonReserve*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U≤E U)
    (hEhi : ∀U,E U≤referenceUpper*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (S : Finset (RootIndex n)) (ξ : RootConfig n) (F : C(S→SU2,ℝ))
    (hF : ∀u,0≤F u ∧ F u≤E (rootedSection n V (Function.updateFinset ξ S u)))
    (B : Finset (Site 4 (doubleIndex n))) :
    (∫u,Real.exp (t*β*F u)*boundaryBadMask (p/Real.sqrt β) B V S ξ u*boundaryWeight β s E V S ξ u)/
      regionPartition β s E V S≤
      Real.exp (entropyPerCoordinate*S.card-lowerRate*p^2*B.card/16384-
        β*lowerRate*exteriorMass S ξ/4) := by
  have h:=physical_bad_source hβ hs hs8 ht (div_pos hp (Real.sqrt_pos.mpr hβ)) E hElo hEhi V hV S ξ F hF B
  have he : β*(p/Real.sqrt β)^2=p^2 := by
    rw [div_pow,Real.sq_sqrt hβ.le]
    field_simp
  convert! h using 1
  congr 1
  rw [show β*lowerRate*(p/Real.sqrt β)^2*B.card=
    lowerRate*(β*(p/Real.sqrt β)^2)*B.card by ring,he]

/-- Full integer-path source, including all winding connectors. The reference
index is arbitrary; it is not identified with a generated prior. -/
theorem completed_thermal_bad_source {n : ℕ} (j : ℕ) {β s t p : ℝ} (hβ : 0<β)
    (hs : 4*β≤s) (hs8 : s≤8*β) (ht : t≤1/2) (hp : 0<p)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (S : Finset (RootIndex n)) (ξ : RootConfig n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : Finset (Site 4 (doubleIndex n))) :
    (∫u,Real.exp (t*β*WilsonKineticWinding.integerEnergy j T (rootedSection n V (Function.updateFinset ξ S u)))*
      boundaryBadMask (p/Real.sqrt β) B V S ξ u*boundaryWeight β s (completedReference j) V S ξ u)/
      regionPartition β s (completedReference j) V S≤
      Real.exp (entropyPerCoordinate*S.card-lowerRate*p^2*B.card/16384-
        β*lowerRate*exteriorMass S ξ/4) := by
  let F : C(S→SU2,ℝ):=⟨fun u=>WilsonKineticWinding.integerEnergy j T (rootedSection n V (Function.updateFinset ξ S u)),by
    exact (WilsonKineticWinding.continuous_integerEnergy j T).comp
      ((continuous_rootedSection n V).comp (WilsonPinnedIntegral.continuous_updateFinset ξ S))⟩
  exact thermal_bad_source hβ hs hs8 ht hp (completedReference j)
    (fun U=>(completedReference_bounds j U).1) (fun U=>(completedReference_bounds j U).2)
    V hV S ξ F (fun u=>⟨WilsonKineticWinding.integerEnergy_nonneg j T _,
      WilsonKineticWinding.integerEnergy_mono j (subset_univ T) _⟩) B

/-- The actual Wilson starting action satisfies the same physical-mask bound. -/
theorem wilson_thermal_bad_source {n : ℕ} {β s t p : ℝ} (hβ : 0<β)
    (hs : 4*β≤s) (hs8 : s≤8*β) (ht : t≤1/2) (hp : 0<p)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (S : Finset (RootIndex n)) (ξ : RootConfig n) (F : C(S→SU2,ℝ))
    (hF : ∀u,0≤F u ∧ F u≤SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)
      (rootedSection n V (Function.updateFinset ξ S u)))
    (B : Finset (Site 4 (doubleIndex n))) :
    (∫u,Real.exp (t*β*F u)*boundaryBadMask (p/Real.sqrt β) B V S ξ u*
      boundaryWeight β s (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S ξ u)/
      regionPartition β s (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S≤
      Real.exp (entropyPerCoordinate*S.card-lowerRate*p^2*B.card/16384-
        β*lowerRate*exteriorMass S ξ/4) :=
  thermal_bad_source hβ hs hs8 ht hp _ (fun U=>(wilson_bounds U).1)
    (fun U=>(wilson_bounds U).2) V hV S ξ F hF B

/-- Every implementing one-link normalizer is present; only the field-independent
aligned vacuum has been factored out. -/
lemma boundaryWeight_eq_kernel {n : ℕ} (β s : ℝ) (E : C(Field (doubleIndex n),ℝ))
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) (u : S→SU2) :
    boundaryWeight β s E V S ξ u=
      Real.exp (-β*E (rootedSection n V (Function.updateFinset ξ S u)))*
      (∏l : Link 4 n,rho s (mean (rootedSection n V (Function.updateFinset ξ S u)) l) (V l))/
      (∏_l : Link 4 n,rho s (1:ℍ) 1) :=
  fieldWeight_eq_kernel β s E V _


/-- The ratio to the identity-exterior reference is unchanged when written
with the actual normalized SU(2) kernel instead of its aligned-vacuum form. -/
lemma reference_ratio_eq_kernel {n : ℕ} (β s : ℝ) (E : C(Field (doubleIndex n),ℝ))
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) (F : (S→SU2)→ℝ) :
    (∫u,F u*boundaryWeight β s E V S ξ u)/regionPartition β s E V S=
    (∫u,F u*(Real.exp (-β*E (rootedSection n V (Function.updateFinset ξ S u)))*
      (∏l : Link 4 n,rho s (mean (rootedSection n V (Function.updateFinset ξ S u)) l) (V l))))/
    (∫u,Real.exp (-β*E (rootedSection n V (patch S u)))*
      (∏l : Link 4 n,rho s (mean (rootedSection n V (patch S u)) l) (V l))) := by
  have hd (u : S→SU2) : regionWeight β s E V S u=
      Real.exp (-β*E (rootedSection n V (patch S u)))*
      (∏l : Link 4 n,rho s (mean (rootedSection n V (patch S u)) l) (V l))/
      (∏_l : Link 4 n,rho s (1:ℍ) 1) := fieldWeight_eq_kernel β s E V _
  simp only [regionPartition,boundaryWeight_eq_kernel,hd,←mul_div_assoc,integral_div]
  exact div_div_div_cancel_right₀ (prod_ne_zero_iff.mpr (fun _ _=>(rho_pos _ _ _).ne')) _ _

/-- The fixed kernel calibration remains valid throughout a comparable-coupling
window. The parameter is not reset to four times the current coupling. -/
theorem completed_fixed_kernel_bad_source {n : ℕ} (j : ℕ) {βStart β t p : ℝ}
    (hβ : 0<β) (hlo : βStart/2≤β) (hhi : β≤βStart) (ht : t≤1/2) (hp : 0<p)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (S : Finset (RootIndex n)) (ξ : RootConfig n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : Finset (Site 4 (doubleIndex n))) :
    (∫u,Real.exp (t*β*WilsonKineticWinding.integerEnergy j T (rootedSection n V (Function.updateFinset ξ S u)))*
      boundaryBadMask (p/Real.sqrt β) B V S ξ u*boundaryWeight β (4*βStart) (completedReference j) V S ξ u)/
      regionPartition β (4*βStart) (completedReference j) V S≤
      Real.exp (entropyPerCoordinate*S.card-lowerRate*p^2*B.card/16384-
        β*lowerRate*exteriorMass S ξ/4) :=
  completed_thermal_bad_source j hβ (by linarith only [hhi]) (by linarith only [hlo])
    ht hp V hV S ξ T B

end Mettapedia.QuantumTheory.YangMills.WilsonRegionalBoundaryPayment
