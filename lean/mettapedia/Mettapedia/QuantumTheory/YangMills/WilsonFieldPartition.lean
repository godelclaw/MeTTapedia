import Mettapedia.Analysis.PolynomialCutoff
import Mettapedia.ProbabilityTheory.CutoffAvoidance
import Mettapedia.QuantumTheory.YangMills.WilsonKineticResponse
import Mettapedia.QuantumTheory.YangMills.WilsonCurvedKinetic
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedChain

/-!
# Smooth cell sectors for the actual Wilson field

The fixed degree-nine transition is applied to squared plaquette chords.
The cell cutoffs have four thermally normalized derivative bounds uniform
in volume and background. Their products give an exact sector partition;
selected bad-mask contacts retain their plaquette witnesses. Regional
reference normalizers and connected activity estimates are separate obligations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
open Finset MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace ENNReal

namespace Mettapedia.QuantumTheory.YangMills.WilsonFieldPartition
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedBlock SU2WilsonBlockIntegration WilsonKineticReference
open WilsonKineticCompletion WilsonKineticResponse CompactTransferGap SU2WilsonAveragedKernel
open SU2WilsonJets WilsonDyadicGeometry
open Mettapedia.Analysis

lemma basedPlaquette_at_base {n : ℕ} (U : Field n) (p : Plaquette 4 n) :
    basedPlaquette U p.1 p=holonomy (fun i=>U (linkAt p i)) := by
  simp [basedPlaquette,WilsonKineticReference.connector,
    WilsonKineticReference.axisTransport,SU2WilsonAveragedPaths.walk]

/-- The prescribed plaquette cutoff; the connector is the identity at the
plaquette base. No replacement of the group holonomy is made. -/
def plaquetteGood {n : ℕ} (θ : ℝ) (p : Plaquette 4 n) (U : Field n) : ℝ :=
  PolynomialCutoff.radial θ (chord (basedPlaquette U p.1 p))

lemma plaquetteGood_eq {n : ℕ} (θ : ℝ) (hθ : 0<θ) (p : Plaquette 4 n) (U : Field n) :
    plaquetteGood θ p U=PolynomialCutoff.cutoff
      ((4*‖quaternion (holonomy (fun i=>U (linkAt p i)))-1‖^2-θ^2)/(3*θ^2)) := by
  rw [plaquetteGood,PolynomialCutoff.radial_eq θ _ hθ,basedPlaquette_at_base]
  rfl

lemma plaquetteGood_bounds {n : ℕ} (θ : ℝ) (p : Plaquette 4 n) (U : Field n) :
    0≤plaquetteGood θ p U ∧ plaquetteGood θ p U≤1 :=
  PolynomialCutoff.radial_bounds _ _

@[fun_prop] lemma continuous_plaquetteGood {n : ℕ} (θ : ℝ) (p : Plaquette 4 n) :
    Continuous (plaquetteGood θ p) :=
  (PolynomialCutoff.contDiff_radial θ).continuous.comp
    (continuous_chord.comp (continuous_basedPlaquette p.1 p))

lemma plaquetteGood_one {n : ℕ} {θ : ℝ} (hθ : 0<θ) (p : Plaquette 4 n) (U : Field n)
    (hp : ‖chord (basedPlaquette U p.1 p)‖≤θ/2) : plaquetteGood θ p U=1 :=
  PolynomialCutoff.radial_one hθ _ hp

lemma plaquetteGood_zero {n : ℕ} {θ : ℝ} (hθ : 0<θ) (p : Plaquette 4 n) (U : Field n)
    (hp : θ≤‖chord (basedPlaquette U p.1 p)‖) : plaquetteGood θ p U=0 :=
  PolynomialCutoff.radial_zero hθ _ hp

lemma plaquetteGood_gauge {n : ℕ} (θ : ℝ) (p : Plaquette 4 n) (U : Field n)
    (g : Site 4 n→SU2) : plaquetteGood θ p (WilsonDyadicGeometry.gaugeAct g U)=plaquetteGood θ p U := by
  unfold plaquetteGood
  rw [basedPlaquette_gauge,conjugate_chord]
  exact PolynomialCutoff.radial_norm_congr θ ((frame (g p.1) (g p.1)).norm_map _)

lemma contDiff_plaquetteGood_rotation {n : ℕ} (θ : ℝ) (p : Plaquette 4 n) (U : Field n) :
    ContDiff ℝ 4 (fun A=>plaquetteGood θ p (rotate U A)) :=
  (PolynomialCutoff.contDiff_radial θ).comp
    ((contDiff_basedChord_rotation U p.1 p).of_le (by simp))

private lemma plaquetteChord_jet {n : ℕ} (p : Plaquette 4 n) (U : Field n)
    (i : ℕ) (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (fun A=>chord (basedPlaquette (rotate U A) p.1 p)) 0‖≤8^i := by
  have hh:=basedChord_response U p.1 p i
  have hc : connectorLength p.1 p.1=0 := by simp [connectorLength]
  rw [hc,Nat.cast_zero,mul_zero,zero_add] at hh
  have htwo : (2:ℝ)≤2^i := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hi
  apply hh.trans
  calc
    (2:ℝ)*4^i≤2^i*4^i := mul_le_mul_of_nonneg_right htwo (by positivity)
    _=8^i := by rw [←mul_pow];norm_num

/-- All four simultaneous exponential-chart contacts, including repeated
links, have an explicit volume- and background-independent envelope. -/
theorem plaquetteGood_jet_bound {n : ℕ} {θ : ℝ} (hθ : 0<θ) (hθ1 : θ≤1)
    (p : Plaquette 4 n) (U : Field n) (k : ℕ) (hk : k≤4) :
    ‖iteratedFDeriv ℝ k (fun A=>plaquetteGood θ p (rotate U A)) 0‖≤
      1152000000*(32/θ)^k := by
  simpa only [plaquetteGood,show (4:ℝ)*8=32 by norm_num] using
    PolynomialCutoff.radial_comp_jet_bound hθ hθ1 (by norm_num : (0:ℝ)≤8)
      (fun A=>chord (basedPlaquette (rotate U A) p.1 p))
      ((contDiff_basedChord_rotation U p.1 p).of_le (by simp)) 0 k hk
      (fun i hi _=>plaquetteChord_jet p U i hi)

/-- At `theta = p / sqrt beta`, the thermally normalized contact bound
contains no inverse-coupling or volume loss. -/
theorem plaquetteGood_thermal_jet_bound {n : ℕ} {β p : ℝ}
    (hβ : 0<β) (hp : 0<p) (hpβ : p≤Real.sqrt β)
    (a : Plaquette 4 n) (U : Field n) (k : ℕ) (hk : k≤4) :
    (Real.sqrt β)⁻¹^k*‖iteratedFDeriv ℝ k
      (fun A=>plaquetteGood (p/Real.sqrt β) a (rotate U A)) 0‖≤
      1152000000*(32/p)^k := by
  simpa only [plaquetteGood,show (4:ℝ)*8=32 by norm_num] using
    PolynomialCutoff.thermal_radial_comp_jet_bound hβ hp hpβ (by norm_num : (0:ℝ)≤8)
      (fun A=>chord (basedPlaquette (rotate U A) a.1 a))
      ((contDiff_basedChord_rotation U a.1 a).of_le (by simp)) 0 k hk
      (fun i hi _=>plaquetteChord_jet a U i hi)

/-- The same cutoff bound for an explicitly ordered noncommutative word.
The list is never reordered, and every repeated-link contact is retained. -/
theorem orderedWord_cutoff_jet_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (s : List ((X→L[ℝ]ℍ)×SU2)) (hs : ∀a∈s,‖a.1‖≤1)
    {θ : ℝ} (hθ : 0<θ) (hθ1 : θ≤1) (k : ℕ) (hk : k≤4) :
    ‖iteratedFDeriv ℝ k (fun A=>PolynomialCutoff.radial θ (orderedExpWord s A-1)) 0‖≤
      1152000000*(4*(s.length:ℝ)/θ)^k := by
  have hf : ContDiff ℝ 4 (fun A=>orderedExpWord s A-1):=
    ((contDiff_orderedExpWord s).of_le (by simp)).sub contDiff_const
  apply PolynomialCutoff.radial_comp_jet_bound hθ hθ1 (Nat.cast_nonneg _) _ hf 0 k hk
  intro i hi _
  rw [show (fun A=>orderedExpWord s A-1)=(orderedExpWord s)-(fun _ : X=>(1:ℍ)) by rfl,
    iteratedFDeriv_sub_apply ((contDiff_orderedExpWord s).of_le (by simp)).contDiffAt contDiffAt_const,
    iteratedFDeriv_const_of_ne (by omega : i≠0),Pi.zero_apply,sub_zero]
  simpa only [norm_zero,mul_zero,Real.exp_zero,mul_one] using
    norm_iteratedFDeriv_orderedExpWord s hs (0:X) i

lemma plaquetteGood_local {n : ℕ} (θ : ℝ) (p : Plaquette 4 n) (U V : Field n)
    (heq : ∀e∈support p,U e=V e) : plaquetteGood θ p U=plaquetteGood θ p V := by
  unfold plaquetteGood
  rw [basedPlaquette_at_base U p,basedPlaquette_at_base V p]
  congr 2
  apply congrArg holonomy
  funext i
  exact heq _ (mem_image.mpr ⟨i,mem_univ i,rfl⟩)

/-- The six positive plaquettes based at one lattice cell. -/
def cellGood {n : ℕ} (θ : ℝ) (x : Site 4 n) (U : Field n) : ℝ :=
  ∏a : Plane 4,plaquetteGood θ (x,a) U

lemma cellGood_bounds {n : ℕ} (θ : ℝ) (x : Site 4 n) (U : Field n) :
    0≤cellGood θ x U ∧ cellGood θ x U≤1 := by
  constructor
  · exact prod_nonneg (fun a _=>(plaquetteGood_bounds θ (x,a) U).1)
  · exact prod_le_one₀ (fun a _=>(plaquetteGood_bounds θ (x,a) U).1)
      (fun a _=>(plaquetteGood_bounds θ (x,a) U).2)

/-- Every complementary cell cutoff dominates the complementary cutoff of
any one of its six plaquettes. -/
lemma cellGood_le_plaquetteGood {n : ℕ} (θ : ℝ) (x : Site 4 n) (a : Plane 4) (U : Field n) :
    cellGood θ x U≤plaquetteGood θ (x,a) U := by
  rw [cellGood,←mul_prod_erase univ (fun a : Plane 4=>plaquetteGood θ (x,a) U) (mem_univ a)]
  exact mul_le_of_le_one_right (plaquetteGood_bounds θ (x,a) U).1
    (prod_le_one₀ (fun b _=>(plaquetteGood_bounds θ (x,b) U).1)
      (fun b _=>(plaquetteGood_bounds θ (x,b) U).2))

@[fun_prop] lemma continuous_cellGood {n : ℕ} (θ : ℝ) (x : Site 4 n) :
    Continuous (cellGood θ x) := by unfold cellGood;fun_prop

lemma cellGood_gauge {n : ℕ} (θ : ℝ) (x : Site 4 n) (U : Field n)
    (g : Site 4 n→SU2) : cellGood θ x (WilsonDyadicGeometry.gaugeAct g U)=cellGood θ x U := by
  simp only [cellGood,plaquetteGood_gauge]

/-- The deterministic support is at most six plaquette boundaries. -/
def cellSupport {n : ℕ} (x : Site 4 n) : Finset (Link 4 n) :=
  (univ : Finset (Plane 4)).biUnion (fun a=>support (x,a))

lemma card_cellSupport_le {n : ℕ} (x : Site 4 n) : (cellSupport x).card≤24 := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun a _=>card_support_le (x,a))).trans_eq
  have hc : Fintype.card (Plane 4)=6 := by decide
  simp only [sum_const,card_univ,hc,smul_eq_mul]

lemma cellGood_local {n : ℕ} (θ : ℝ) (x : Site 4 n) (U V : Field n)
    (heq : ∀e∈cellSupport x,U e=V e) : cellGood θ x U=cellGood θ x V := by
  apply prod_congr rfl
  intro a _
  exact plaquetteGood_local θ (x,a) U V (fun e he=>heq e (mem_biUnion.mpr ⟨a,mem_univ a,he⟩))

@[fun_prop] lemma contDiff_cellGood_rotation {n : ℕ} (θ : ℝ) (x : Site 4 n) (U : Field n) :
    ContDiff ℝ 4 (fun A=>cellGood θ x (rotate U A)) := by
  unfold cellGood
  exact contDiff_prod (fun a _=>contDiff_plaquetteGood_rotation θ (x,a) U)

private lemma plaquetteGood_power_jet {n : ℕ} {θ : ℝ} (hθ : 0<θ) (hθ1 : θ≤1)
    (p : Plaquette 4 n) (U : Field n) (k : ℕ) (hk : k≤4) :
    ‖iteratedFDeriv ℝ k (fun A=>plaquetteGood θ p (rotate U A)) 0‖≤
      (36864000000/θ)^k := by
  by_cases hz : k=0
  · subst k
    rw [norm_iteratedFDeriv_zero,rotate_zero,Real.norm_eq_abs,pow_zero]
    exact abs_le.mpr ⟨by have h:=(plaquetteGood_bounds θ p U).1;linarith only [h],
      (plaquetteGood_bounds θ p U).2⟩
  have hC : (1152000000:ℝ)≤1152000000^k := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤1152000000)
      (show 1 ≤ k by omega)
  apply (plaquetteGood_jet_bound hθ hθ1 p U k hk).trans
  apply (mul_le_mul_of_nonneg_right hC (by positivity : (0:ℝ)≤(32/θ)^k)).trans_eq
  rw [←mul_pow]
  congr 1
  ring

/-- The six-factor product retains all product-rule contacts. The radius
power is the derivative order, not six times that order. -/
theorem cellGood_jet_bound {n : ℕ} {θ : ℝ} (hθ : 0<θ) (hθ1 : θ≤1)
    (x : Site 4 n) (U : Field n) (k : ℕ) (hk : k≤4) :
    ‖iteratedFDeriv ℝ k (fun A=>cellGood θ x (rotate U A)) 0‖≤
      (221184000000/θ)^k := by
  have hh:=PolynomialCutoff.finite_prod_jet_bound (univ : Finset (Plane 4))
    (fun a A=>plaquetteGood θ (x,a) (rotate U A)) 0
    (by positivity : (0:ℝ)≤36864000000/θ)
    (fun a _=>contDiff_plaquetteGood_rotation θ (x,a) U)
    (fun a _ i hi=>plaquetteGood_power_jet hθ hθ1 (x,a) U i hi) k hk
  have hc : Fintype.card (Plane 4)=6 := by decide
  simpa only [cellGood,card_univ,hc,Nat.cast_ofNat,
    show (6:ℝ)*(36864000000/θ)=221184000000/θ by ring] using hh

theorem cellBad_jet_bound {n : ℕ} {θ : ℝ} (hθ : 0<θ) (hθ1 : θ≤1)
    (x : Site 4 n) (U : Field n) (k : ℕ) (hk : k≤4) :
    ‖iteratedFDeriv ℝ k (fun A=>1-cellGood θ x (rotate U A)) 0‖≤
      (221184000000/θ)^k := by
  by_cases hz : k=0
  · subst k
    rw [norm_iteratedFDeriv_zero,rotate_zero,Real.norm_eq_abs,pow_zero]
    have hb:=cellGood_bounds θ x U
    exact abs_le.mpr ⟨by linarith only [hb.2],by linarith only [hb.1]⟩
  rw [show (fun A=>1-cellGood θ x (rotate U A))=
      (fun _ : Tangent n=>(1:ℝ))-(fun A=>cellGood θ x (rotate U A)) by rfl,
    iteratedFDeriv_sub_apply contDiffAt_const
      ((contDiff_cellGood_rotation θ x U).of_le (by exact_mod_cast hk)).contDiffAt,
    iteratedFDeriv_const_of_ne hz,Pi.zero_apply,zero_sub,norm_neg]
  exact cellGood_jet_bound hθ hθ1 x U k hk

/-- The good and bad cell cutoffs have the same beta-independent thermal
contact envelope. -/
theorem cell_thermal_jet_bounds {n : ℕ} {β p : ℝ}
    (hβ : 0<β) (hp : 0<p) (hpβ : p≤Real.sqrt β)
    (x : Site 4 n) (U : Field n) (k : ℕ) (hk : k≤4) :
    (Real.sqrt β)⁻¹^k*‖iteratedFDeriv ℝ k
      (fun A=>cellGood (p/Real.sqrt β) x (rotate U A)) 0‖≤(221184000000/p)^k ∧
    (Real.sqrt β)⁻¹^k*‖iteratedFDeriv ℝ k
      (fun A=>1-cellGood (p/Real.sqrt β) x (rotate U A)) 0‖≤(221184000000/p)^k := by
  have hs : 0<Real.sqrt β:=Real.sqrt_pos.mpr hβ
  have hθ : 0<p/Real.sqrt β:=div_pos hp hs
  have hθ1 : p/Real.sqrt β≤1:=(div_le_one hs).mpr hpβ
  have he : (Real.sqrt β)⁻¹^k*(221184000000/(p/Real.sqrt β))^k=(221184000000/p)^k := by
    rw [←mul_pow]
    congr 1
    field_simp
  exact ⟨(mul_le_mul_of_nonneg_left (cellGood_jet_bound hθ hθ1 x U k hk) (by positivity)).trans_eq he,
    (mul_le_mul_of_nonneg_left (cellBad_jet_bound hθ hθ1 x U k hk) (by positivity)).trans_eq he⟩

/-- A plaquette cutoff's complementary contacts vanish even at the closed
half-radius join. -/
lemma plaquetteBad_jet_zero {n : ℕ} {θ : ℝ} (hθ : 0<θ)
    (p : Plaquette 4 n) (U : Field n) (hsmall : ‖chord (basedPlaquette U p.1 p)‖≤θ/2)
    (k : ℕ) (hk : k≤4) :
    iteratedFDeriv ℝ k (fun A=>1-plaquetteGood θ p (rotate U A)) 0=0 := by
  exact PolynomialCutoff.bad_radial_comp_jet_zero (L:=8) hθ
    (fun A=>chord (basedPlaquette (rotate U A) p.1 p))
    ((contDiff_basedChord_rotation U p.1 p).of_le (by simp)) 0
    (by simpa only [rotate_zero] using hsmall) k hk
    (fun i hi _=>plaquetteChord_jet p U i hi)

private lemma plaquetteGood_zero_power_jet {n : ℕ} {θ : ℝ} (hθ : 0<θ)
    (p : Plaquette 4 n) (U : Field n) (hsmall : ‖chord (basedPlaquette U p.1 p)‖≤θ/2)
    (k : ℕ) (hk : k≤4) :
    ‖iteratedFDeriv ℝ k (fun A=>plaquetteGood θ p (rotate U A)) 0‖≤(0:ℝ)^k := by
  by_cases hz : k=0
  · subst k
    simp only [norm_iteratedFDeriv_zero,rotate_zero,plaquetteGood_one hθ p U hsmall,norm_one,pow_zero,le_refl]
  have hh:=plaquetteBad_jet_zero hθ p U hsmall k hk
  rw [show (fun A=>1-plaquetteGood θ p (rotate U A))=
      (fun _ : Tangent n=>(1:ℝ))-(fun A=>plaquetteGood θ p (rotate U A)) by rfl,
    iteratedFDeriv_sub_apply contDiffAt_const
      ((contDiff_plaquetteGood_rotation θ p U).of_le (by exact_mod_cast hk)).contDiffAt,
    iteratedFDeriv_const_of_ne hz,Pi.zero_apply,zero_sub,neg_eq_zero] at hh
  simp only [hh,norm_zero,zero_pow hz,le_refl]

lemma cellGood_one {n : ℕ} {θ : ℝ} (hθ : 0<θ) (x : Site 4 n) (U : Field n)
    (h : ∀a : Plane 4,‖chord (basedPlaquette U x (x,a))‖≤θ/2) : cellGood θ x U=1 := by
  exact prod_eq_one (fun a _=>plaquetteGood_one hθ (x,a) U (h a))

lemma cellBad_jet_zero {n : ℕ} {θ : ℝ} (hθ : 0<θ)
    (x : Site 4 n) (U : Field n)
    (hsmall : ∀a : Plane 4,‖chord (basedPlaquette U x (x,a))‖≤θ/2)
    (k : ℕ) (hk : k≤4) :
    iteratedFDeriv ℝ k (fun A=>1-cellGood θ x (rotate U A)) 0=0 := by
  by_cases hz : k=0
  · subst k
    apply norm_eq_zero.mp
    simp only [norm_iteratedFDeriv_zero,rotate_zero,cellGood_one hθ x U hsmall,sub_self,norm_zero]
  have hh:=PolynomialCutoff.finite_prod_jet_bound (univ : Finset (Plane 4))
    (fun a A=>plaquetteGood θ (x,a) (rotate U A)) 0 (a:=0) le_rfl
    (fun a _=>contDiff_plaquetteGood_rotation θ (x,a) U)
    (fun a _ i hi=>plaquetteGood_zero_power_jet hθ (x,a) U (hsmall a) i hi) k hk
  have hg : iteratedFDeriv ℝ k (fun A=>cellGood θ x (rotate U A)) 0=0 := by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa only [mul_zero,zero_pow hz,cellGood] using hh
  rw [show (fun A=>1-cellGood θ x (rotate U A))=
      (fun _ : Tangent n=>(1:ℝ))-(fun A=>cellGood θ x (rotate U A)) by rfl,
    iteratedFDeriv_sub_apply contDiffAt_const
      ((contDiff_cellGood_rotation θ x U).of_le (by exact_mod_cast hk)).contDiffAt,
    iteratedFDeriv_const_of_ne hz,Pi.zero_apply,hg,sub_self]

lemma cellBad_witness {n : ℕ} {θ : ℝ} (hθ : 0<θ) (x : Site 4 n) (U : Field n)
    (hbad : 0<1-cellGood θ x U) :
    ∃a : Plane 4,θ/2<‖chord (basedPlaquette U x (x,a))‖ := by
  by_contra h
  push Not at h
  rw [cellGood_one hθ x U h] at hbad
  linarith only [hbad]

/-- The selected bad mask, before complementary good factors and
connected-component resummation. -/
def badMask {n : ℕ} (θ : ℝ) (B : Finset (Site 4 n)) (U : Field n) : ℝ :=
  ∏x∈B,(1-cellGood θ x U)

@[fun_prop] lemma contDiff_badMask_rotation {n : ℕ} (θ : ℝ) (B : Finset (Site 4 n)) (U : Field n) :
    ContDiff ℝ 4 (fun A=>badMask θ B (rotate U A)) := by
  unfold badMask
  exact contDiff_prod (fun x _=>contDiff_const.sub (contDiff_cellGood_rotation θ x U))

theorem badMask_jet_bound {n : ℕ} {θ : ℝ} (hθ : 0<θ) (hθ1 : θ≤1)
    (B : Finset (Site 4 n)) (U : Field n) (k : ℕ) (hk : k≤4) :
    ‖iteratedFDeriv ℝ k (fun A=>badMask θ B (rotate U A)) 0‖≤
      ((B.card:ℝ)*(221184000000/θ))^k := by
  exact PolynomialCutoff.finite_prod_jet_bound B
    (fun x A=>1-cellGood θ x (rotate U A)) 0 (by positivity : (0:ℝ)≤221184000000/θ)
    (fun x _=>contDiff_const.sub (contDiff_cellGood_rotation θ x U))
    (fun x _ i hi=>cellBad_jet_bound hθ hθ1 x U i hi) k hk

lemma badMask_jet_zero_of_regular_cell {n : ℕ} {θ : ℝ} (hθ : 0<θ)
    (B : Finset (Site 4 n)) (U : Field n) (x : Site 4 n) (hx : x∈B)
    (hsmall : ∀a : Plane 4,‖chord (basedPlaquette U x (x,a))‖≤θ/2)
    (k : ℕ) (hk : k≤4) :
    iteratedFDeriv ℝ k (fun A=>badMask θ B (rotate U A)) 0=0 := by
  have he : (fun A=>badMask θ B (rotate U A))=
      (fun A=>(1-cellGood θ x (rotate U A))*badMask θ (B.erase x) (rotate U A)) := by
    funext A
    exact (mul_prod_erase B (fun y=>1-cellGood θ y (rotate U A)) hx).symm
  rw [he]
  have hh:=norm_iteratedFDeriv_mul_le (f:=fun A=>1-cellGood θ x (rotate U A))
    (contDiff_const.sub (contDiff_cellGood_rotation θ x U))
    (contDiff_badMask_rotation θ (B.erase x) U) 0 (by exact_mod_cast hk)
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply hh.trans_eq
  apply sum_eq_zero
  intro i hi
  have hik : i≤k := by have h:=mem_range.mp hi;omega
  rw [cellBad_jet_zero hθ x U hsmall i (hik.trans hk),norm_zero,mul_zero,zero_mul]

/-- Nonzero contacts of a selected bad mask still require a half-radius
witness in every selected cell. -/
theorem badMask_jet_witness {n : ℕ} {θ : ℝ} (hθ : 0<θ)
    (B : Finset (Site 4 n)) (U : Field n) (k : ℕ) (hk : k≤4)
    (hne : iteratedFDeriv ℝ k (fun A=>badMask θ B (rotate U A)) 0≠0) :
    ∀x∈B,∃a : Plane 4,θ/2<‖chord (basedPlaquette U x (x,a))‖ := by
  intro x hx
  by_contra h
  push Not at h
  exact hne (badMask_jet_zero_of_regular_cell hθ B U x hx h k hk)

/-- A cell sector retains every complementary good factor. -/
def sector {n : ℕ} (θ : ℝ) (B : Finset (Site 4 n)) (U : Field n) : ℝ :=
  (∏x∈B,(1-cellGood θ x U))*(∏x∈(univ\B),cellGood θ x U)

lemma sector_bounds {n : ℕ} (θ : ℝ) (B : Finset (Site 4 n)) (U : Field n) :
    0≤sector θ B U ∧ sector θ B U≤1 := by
  have hg (x : Site 4 n) : 0≤cellGood θ x U := (cellGood_bounds θ x U).1
  have hb (x : Site 4 n) : 0≤1-cellGood θ x U := sub_nonneg.mpr (cellGood_bounds θ x U).2
  constructor
  · exact mul_nonneg (prod_nonneg (fun x _=>hb x)) (prod_nonneg (fun x _=>hg x))
  · exact mul_le_one₀ (prod_le_one₀ (fun x _=>hb x) (fun x _=>by linarith only [hg x]))
      (prod_nonneg (fun x _=>hg x))
      (prod_le_one₀ (fun x _=>hg x) (fun x _=>(cellGood_bounds θ x U).2))

@[fun_prop] lemma continuous_sector {n : ℕ} (θ : ℝ) (B : Finset (Site 4 n)) :
    Continuous (sector θ B) := by unfold sector;fun_prop

lemma sector_gauge {n : ℕ} (θ : ℝ) (B : Finset (Site 4 n)) (U : Field n)
    (g : Site 4 n→SU2) : sector θ B (WilsonDyadicGeometry.gaugeAct g U)=sector θ B U := by
  simp only [sector,cellGood_gauge]

lemma contDiff_sector_rotation {n : ℕ} (θ : ℝ) (B : Finset (Site 4 n)) (U : Field n) :
    ContDiff ℝ 4 (fun A=>sector θ B (rotate U A)) := by
  unfold sector
  exact (contDiff_prod (fun x _=>contDiff_const.sub (contDiff_cellGood_rotation θ x U))).mul
    (contDiff_prod (fun x _=>contDiff_cellGood_rotation θ x U))

/-- Exact finite reconstruction, including every bad subset. -/
theorem sum_sector {n : ℕ} (θ : ℝ) (U : Field n) :
    (∑B∈(univ : Finset (Site 4 n)).powerset,sector θ B U)=1 := by
  have h:=Finset.prod_add (fun x : Site 4 n=>1-cellGood θ x U) (fun x=>cellGood θ x U)
    (univ : Finset (Site 4 n))
  simpa only [sector,sub_add_cancel,prod_const_one] using h.symm

section LabelScores

open Mettapedia.ProbabilityTheory.CutoffAvoidance
open WilsonFlatKineticComparison WilsonCurvedKinetic

/-- The conditional second moment of the score of the original cutoff
sector law under a simultaneous current-link variation. -/
def sectorFisher {n : ℕ} (θ : ℝ) (U : Field n) (H : Tangent n) : ℝ :=
  ∑ B ∈ (univ : Finset (Site 4 n)).powerset,
    (deriv (fun t : ℝ => sector θ B (rotate U (t • H))) 0) ^ 2 / sector θ B U

private theorem sector_eq_labelWeight {n : ℕ} (θ : ℝ) (B : Finset (Site 4 n)) (U : Field n) :
    sector θ B U = cutoffLabelWeight univ B (fun x => cellGood θ x U) := by
  have h₀ : (univ : Finset (Site 4 n)).filter (· ∈ B) = B := by ext x; simp
  have h₁ : (univ : Finset (Site 4 n)).filter (· ∉ B) = univ \ B := by ext x; simp
  have h := Finset.prod_ite (s := (univ : Finset (Site 4 n))) (p := (· ∈ B))
    (fun x => 1 - cellGood θ x U) (fun x => cellGood θ x U)
  rw [h₀, h₁] at h
  unfold sector cutoffLabelWeight
  refine h.symm.trans (Finset.prod_congr rfl ?_)
  intro x _
  by_cases hx : x ∈ B <;> simp [hx]

private theorem hasDerivAt_cellGood_ray {n : ℕ} (θ : ℝ) (U : Field n) (H : Tangent n)
    (x : Site 4 n) : HasDerivAt (fun t : ℝ => cellGood θ x (rotate U (t • H)))
      (deriv (fun t : ℝ => cellGood θ x (rotate U (t • H))) 0) 0 :=
  (((contDiff_cellGood_rotation θ x U).comp (contDiff_id.smul contDiff_const)).differentiable
    (by norm_num)).differentiableAt.hasDerivAt

/-- The actual sector derivatives give zero conditional mean score and
exactly the sum of the cell Fisher terms. -/
theorem sectorFisher_eq_sum {n : ℕ} (θ : ℝ) (U : Field n) (H : Tangent n) :
    (∑ B ∈ (univ : Finset (Site 4 n)).powerset,
      deriv (fun t : ℝ => sector θ B (rotate U (t • H))) 0) = 0 ∧
    sectorFisher θ U H = ∑ x : Site 4 n,
      bernoulliFisher (cellGood θ x U)
        (deriv (fun t : ℝ => cellGood θ x (rotate U (t • H))) 0) := by
  let g (x : Site 4 n) (t : ℝ) := cellGood θ x (rotate U (t • H))
  let d (x : Site 4 n) := deriv (g x) 0
  have hg (x : Site 4 n) : g x 0 = cellGood θ x U := by simp [g]
  have hd (x : Site 4 n) (hx : g x 0 = 0 ∨ g x 0 = 1) : d x = 0 := by
    rcases hx with hx | hx
    · have hmin : IsMinOn (g x) Set.univ (0 : ℝ) := by
        intro t _
        change g x 0 ≤ g x t
        rw [hx]
        exact (cellGood_bounds θ x (rotate U (t • H))).1
      exact (hmin.isLocalMin (by simp)).deriv_eq_zero
    · have hmax : IsMaxOn (g x) Set.univ (0 : ℝ) := by
        intro t _
        change g x t ≤ g x 0
        rw [hx]
        exact (cellGood_bounds θ x (rotate U (t • H))).2
      exact (hmax.isLocalMax (by simp)).deriv_eq_zero
  have hderiv (x : Site 4 n) : HasDerivAt (g x) (d x) (0 : ℝ) :=
    hasDerivAt_cellGood_ray θ U H x
  have hD (B : Finset (Site 4 n)) : deriv (fun t : ℝ => sector θ B (rotate U (t • H))) 0 =
      cutoffLabelWeight univ B (fun x => g x 0) * cutoffLabelScore univ B (fun x => g x 0) d := by
    have heq : (fun t : ℝ => sector θ B (rotate U (t • H))) =
        fun t => cutoffLabelWeight univ B (fun x => g x t) :=
      funext fun t => sector_eq_labelWeight θ B (rotate U (t • H))
    rw [heq]
    exact (hasDerivAt_cutoffLabelWeight univ B g d 0 hderiv hd).deriv
  obtain ⟨_, hm, hs⟩ := cutoffLabelScore_moments (univ : Finset (Site 4 n)) (fun x => g x 0) d hd
  constructor
  · simpa only [hD] using hm
  · change sectorFisher θ U H = ∑ x, bernoulliFisher (cellGood θ x U) (d x)
    simp only [← hg]
    rw [← hs]
    unfold sectorFisher
    apply Finset.sum_congr rfl
    intro B _
    rw [hD, sector_eq_labelWeight]
    simp only [hg]
    set w := cutoffLabelWeight univ B (fun x => cellGood θ x U)
    by_cases hw : w = 0
    · simp [hw]
    · field_simp

private theorem holonomy_chord_deriv_norm_le {n : ℕ} (U : Field n) (H : Tangent n)
    (p : Plaquette 4 n) :
    ‖deriv (fun t : ℝ => chord (holonomy (fun i => rotate U (t • H) (linkAt p i)))) 0‖ ≤
      ∑ i : Fin 4, ‖H (linkAt p i)‖ := by
  let A (l : Link 4 n) := imaginary (H l)
  have he (t : ℝ) : leftVariation U A t = rotate U (t • H) := by
    funext l
    simp [leftVariation, A, rotate]
  have heq : (fun t : ℝ => chord (holonomy (fun i => rotate U (t • H) (linkAt p i)))) =
      fun t => chord (holonomy (fun i => leftVariation U A t (linkAt p i))) := by
    funext t
    rw [he]
  rw [heq]
  have h := leftJet_holonomy_norm_le (leftVariation U A) (contDiffAt_leftVariation U A) p
  simp only [leftJet_leftVariation U A (fun l => imaginary_re (H l)), A, norm_imaginary] at h
  unfold leftJet at h
  simp only [norm_mul, norm_star, norm_quaternion, mul_one] at h
  simpa only [chord, deriv_sub_const] using h

/-- On each actual face the information term keeps its physical
half-cutoff witness and costs a local sum of squared link velocities. -/
theorem plaquetteGood_fisher_le {n : ℕ} {θ : ℝ} (hθ : 0 < θ) (U : Field n)
    (H : Tangent n) (p : Plaquette 4 n) :
    bernoulliFisher (plaquetteGood θ p U)
      (deriv (fun t : ℝ => plaquetteGood θ p (rotate U (t • H))) 0) ≤
      (176400 / θ^2) * (if θ/2 < ‖chord (basedPlaquette U p.1 p)‖ then
        ∑ i : Fin 4, ‖H (linkAt p i)‖^2 else 0) := by
  by_cases hlow : θ/2 < ‖chord (basedPlaquette U p.1 p)‖
  · rw [ite_eq_left hlow]
    by_cases hhigh : θ ≤ ‖chord (basedPlaquette U p.1 p)‖
    · rw [plaquetteGood_zero hθ p U hhigh, bernoulliFisher]
      simp only [zero_mul, div_zero]
      positivity
    let Q (t : ℝ) := chord (holonomy (fun i => rotate U (t • H) (linkAt p i)))
    let f (t : ℝ) := (4 * ‖Q t‖^2 - θ^2) / (3*θ^2)
    have hQ : ContDiff ℝ 2 Q := by
      let A (l : Link 4 n) := imaginary (H l)
      have he (t : ℝ) : leftVariation U A t = rotate U (t • H) := by
        funext l
        simp [leftVariation, A, rotate]
      simpa only [Q, chord, he] using
        (SU2WilsonAveragedHaarQuadratic.contDiff_holonomy_curve (leftVariation U A)
          (contDiff_leftVariation U A) p).sub (contDiff_const (c := (1 : ℍ)))
    have hQ0 : Q 0 = chord (basedPlaquette U p.1 p) := by
      rw [basedPlaquette_at_base]
      simp [Q]
    have hnorm : ‖Q 0‖ ≤ θ := by rw [hQ0]; exact le_of_not_ge hhigh
    let v : ℝ := (4 * (2 * ⟪Q 0, deriv Q 0⟫_ℝ)) / (3*θ^2)
    have hf : HasDerivAt f v 0 :=
      ((((hQ.differentiable (by norm_num)).differentiableAt.hasDerivAt).norm_sq.const_mul 4
        ).sub_const (θ^2)).div_const (3*θ^2)
    have he (t : ℝ) : plaquetteGood θ p (rotate U (t • H)) = PolynomialCutoff.cutoff (f t) := by
      rw [plaquetteGood_eq θ hθ]
      rfl
    have hcut : HasDerivAt PolynomialCutoff.cutoff (deriv PolynomialCutoff.cutoff (f 0)) (f 0) :=
      ((PolynomialCutoff.contDiff_cutoff.differentiable (by norm_num)).differentiableAt).hasDerivAt
    have hd : deriv (fun t => PolynomialCutoff.cutoff (f t)) 0 =
        deriv PolynomialCutoff.cutoff (f 0) * v := (hcut.comp 0 hf).deriv
    have hv : |v| ≤ (8/(3*θ)) * ∑ i : Fin 4, ‖H (linkAt p i)‖ := calc
      |v| = (8/(3*θ^2)) * |⟪Q 0, deriv Q 0⟫_ℝ| := by
        simp only [v, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (3:ℝ)*θ^2)]
        norm_num
        ring
      _ ≤ (8/(3*θ^2)) * (θ * ∑ i : Fin 4, ‖H (linkAt p i)‖) := by
        exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul hnorm (holonomy_chord_deriv_norm_le U H p) (norm_nonneg _) hθ.le))
          (by positivity)
      _ = _ := by field_simp
    have hsum : (∑ i : Fin 4, ‖H (linkAt p i)‖)^2 ≤ 4 * ∑ i : Fin 4, ‖H (linkAt p i)‖^2 := by
      simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 4)) (fun _ => (1:ℝ))
        (fun i => ‖H (linkAt p i)‖)
    have hv₂ : v^2 ≤ (8/(3*θ))^2 * (4 * ∑ i : Fin 4, ‖H (linkAt p i)‖^2) := calc
      v^2 = |v|^2 := (sq_abs v).symm
      _ ≤ ((8/(3*θ)) * ∑ i : Fin 4, ‖H (linkAt p i)‖)^2 :=
        pow_le_pow_left₀ (abs_nonneg _) hv 2
      _ = (8/(3*θ))^2 * (∑ i : Fin 4, ‖H (linkAt p i)‖)^2 := mul_pow _ _ 2
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    have hg : plaquetteGood θ p U = PolynomialCutoff.cutoff (f 0) := by simpa using he 0
    rw [hg, funext he, hd]
    calc
      _ = (deriv PolynomialCutoff.cutoff (f 0)^2 /
          (PolynomialCutoff.cutoff (f 0) * (1-PolynomialCutoff.cutoff (f 0)))) * v^2 := by
        simp only [bernoulliFisher, div_eq_mul_inv]
        ring
      _ ≤ (630:ℝ)^2/64 * ((8/(3*θ))^2 * (4 * ∑ i : Fin 4, ‖H (linkAt p i)‖^2)) :=
        mul_le_mul (PolynomialCutoff.cutoff_fisher_bound (f 0)) hv₂ (sq_nonneg _) (by positivity)
      _ = _ := by
        field_simp
        ring
  · rw [ite_eq_right hlow, plaquetteGood_one hθ p U (le_of_not_gt hlow), bernoulliFisher]
    simp

/-- Coarsening from face labels to the good-cell conjunction decreases
information and keeps the original Wilson witnesses. -/
theorem cellGood_fisher_le {n : ℕ} {θ : ℝ} (hθ : 0 < θ) (U : Field n) (H : Tangent n)
    (x : Site 4 n) :
    bernoulliFisher (cellGood θ x U)
      (deriv (fun t : ℝ => cellGood θ x (rotate U (t • H))) 0) ≤
      (176400 / θ^2) * ∑ a : Plane 4, if θ/2 < ‖chord (basedPlaquette U x (x, a))‖ then
        ∑ i : Fin 4, ‖H (linkAt (x, a) i)‖^2 else 0 := by
  let f (a : Plane 4) (t : ℝ) := plaquetteGood θ (x,a) (rotate U (t • H))
  have hf (a : Plane 4) : DifferentiableAt ℝ (f a) 0 :=
    (((contDiff_plaquetteGood_rotation θ (x,a) U).comp (contDiff_id.smul contDiff_const)).differentiable
      (by norm_num)).differentiableAt
  have hc := bernoulliFisher_finsetProd_le (univ : Finset (Plane 4)) f
    (fun a t => (plaquetteGood_bounds θ (x,a) _).1) (fun a t => (plaquetteGood_bounds θ (x,a) _).2) 0 hf
  have hg : (∏ a : Plane 4, f a 0) = cellGood θ x U := by simp [f, cellGood]
  rw [hg] at hc
  apply hc.trans
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  simpa only [f, zero_smul, rotate_zero] using plaquetteGood_fisher_le hθ U H (x,a)

/-- The complete original cell-label score is controlled by the local
physical transition witnesses, with exact four-dimensional stencils. -/
theorem sectorFisher_le {n : ℕ} {θ : ℝ} (hθ : 0 < θ) (U : Field n) (H : Tangent n) :
    sectorFisher θ U H ≤ (176400 / θ^2) * ∑ p : Plaquette 4 n,
      if θ/2 < ‖chord (basedPlaquette U p.1 p)‖ then
        ∑ i : Fin 4, ‖H (linkAt p i)‖^2 else 0 := by
  rw [(sectorFisher_eq_sum θ U H).2, mul_sum, Fintype.sum_prod_type]
  exact sum_le_sum (fun x _ => by simpa only [mul_sum] using cellGood_fisher_le hθ U H x)

/-- The squared score of the selected bad branch, multiplied by its
original mass, costs the sum of its cell information. A nonzero branch
still has a physical witness in every selected cell. -/
theorem badMask_relativeScore_le {n : ℕ} {θ : ℝ} (hθ : 0 < θ) (B : Finset (Site 4 n))
    (U : Field n) (H : Tangent n) :
    (deriv (fun t : ℝ => badMask θ B (rotate U (t • H))) 0)^2 / badMask θ B U ≤
      if 0 < badMask θ B U then (176400 / θ^2) * ∑ x ∈ B, ∑ a : Plane 4,
        if θ/2 < ‖chord (basedPlaquette U x (x, a))‖ then
          ∑ i : Fin 4, ‖H (linkAt (x, a) i)‖^2 else 0
      else 0 := by
  let g (x : Site 4 n) (t : ℝ) := cellGood θ x (rotate U (t • H))
  let f (x : Site 4 n) (t : ℝ) := 1 - g x t
  let p (t : ℝ) := badMask θ B (rotate U (t • H))
  have hg (x : Site 4 n) : g x 0 = cellGood θ x U := by simp [g]
  have hp0 (t : ℝ) : 0 ≤ p t := prod_nonneg (fun x _ =>
    sub_nonneg.mpr (cellGood_bounds θ x (rotate U (t • H))).2)
  have hp1 (t : ℝ) : p t ≤ 1 := prod_le_one₀ (fun x _ =>
    sub_nonneg.mpr (cellGood_bounds θ x (rotate U (t • H))).2)
      (fun x _ => sub_le_self _ (cellGood_bounds θ x (rotate U (t • H))).1)
  have hp : p 0 = badMask θ B U := by simp [p]
  by_cases hz : 0 < badMask θ B U
  · rw [ite_eq_left hz]
    have hinfo := bernoulliFisher_finsetProd_le B f
      (fun x t => sub_nonneg.mpr (cellGood_bounds θ x (rotate U (t • H))).2)
      (fun x t => sub_le_self _ (cellGood_bounds θ x (rotate U (t • H))).1) 0
      (fun x => ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
        (hasDerivAt_cellGood_ray θ U H x)).differentiableAt)
    change bernoulliFisher (p 0) (deriv p 0) ≤ _ at hinfo
    rw [hp] at hinfo
    have hscore : (deriv p 0)^2 / badMask θ B U ≤
        bernoulliFisher (badMask θ B U) (deriv p 0) := by
      by_cases hw : p 0 = 1
      · have hm : IsMaxOn p Set.univ 0 := fun t _ => hw ▸ hp1 t
        have hder := (hm.isLocalMax (by simp)).deriv_eq_zero
        simp [hder, bernoulliFisher]
      · have hlt : badMask θ B U < 1 := hp ▸ lt_of_le_of_ne (hp1 0) hw
        unfold bernoulliFisher
        exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hz (sub_pos.mpr hlt))
          (mul_le_of_le_one_right hz.le (sub_le_self _ hz.le))
    refine hscore.trans (hinfo.trans ?_)
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    have hd : deriv (f x) 0 = -(deriv (g x) 0) := by
      have he : f x = (fun _ : ℝ => (1 : ℝ)) - g x := rfl
      have hgd : HasDerivAt (g x) (deriv (g x) 0) 0 := hasDerivAt_cellGood_ray θ U H x
      rw [he, ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hgd).deriv, zero_sub]
    rw [hd, show f x 0 = 1 - cellGood θ x U by simp [f, hg]]
    simpa only [bernoulliFisher, neg_sq, sub_sub_cancel, mul_comm (1 - cellGood θ x U)]
      using cellGood_fisher_le hθ U H x
  · have hzero : badMask θ B U = 0 := le_antisymm (le_of_not_gt hz) (hp ▸ hp0 0)
    simp [hzero]

end LabelScores

lemma sector_witness {n : ℕ} {θ : ℝ} (hθ : 0<θ) (B : Finset (Site 4 n))
    (U : Field n) (hpos : 0<sector θ B U) (x : Site 4 n) (hx : x∈B) :
    ∃a : Plane 4,θ/2<‖chord (basedPlaquette U x (x,a))‖ := by
  apply cellBad_witness hθ x U
  have hn : 1-cellGood θ x U≠0 := by
    intro hz
    have he : (∏y∈B,(1-cellGood θ y U))=0 := prod_eq_zero hx hz
    simp only [sector,he,zero_mul] at hpos
    exact (lt_irrefl 0) hpos
  exact lt_of_le_of_ne (sub_nonneg.mpr (cellGood_bounds θ x U).2) (Ne.symm hn)

/-- Each selected bad cell pays one half-radius plaquette witness. The
six candidate plaquettes are retained; no choice of witness is integrated. -/
theorem witness_energy_lower {n : ℕ} {θ : ℝ} (hθ : 0<θ) (B : Finset (Site 4 n))
    (U : Field n) (hwitness : ∀x∈B,∃a : Plane 4,θ/2<‖chord (basedPlaquette U x (x,a))‖) :
    (θ^2/8)*B.card≤∑p∈B ×ˢ (univ : Finset (Plane 4)),
      potential (holonomy (fun i=>U (linkAt p i))) := by
  rw [Finset.sum_product]
  have hh : ∀x∈B,(θ^2/8)≤∑a : Plane 4,potential (holonomy (fun i=>U (linkAt (x,a) i))) := by
    intro x hx
    obtain ⟨a,ha⟩:=hwitness x hx
    have he:=norm_quaternion_sub_one_sq (holonomy (fun i=>U (linkAt (x,a) i)))
    rw [basedPlaquette_at_base U (x,a)] at ha
    change θ/2<‖quaternion (holonomy (fun i=>U (linkAt (x,a) i)))-1‖ at ha
    have hp : θ^2/8≤potential (holonomy (fun i=>U (linkAt (x,a) i))) := by
      nlinarith only [he,ha,hθ,norm_nonneg (quaternion (holonomy (fun i=>U (linkAt (x,a) i)))-1)]
    have hsum : potential (holonomy (fun i=>U (linkAt (x,a) i)))≤
        ∑b : Plane 4,potential (holonomy (fun i=>U (linkAt (x,b) i))) := by
      exact single_le_sum (f:=fun b : Plane 4=>potential (holonomy (fun i=>U (linkAt (x,b) i))))
        (s:=univ) (fun b _=>(potential_bounds (holonomy (fun i=>U (linkAt (x,b) i)))).1) (mem_univ a)
    exact hp.trans hsum
  have hh':=sum_le_sum hh
  simpa only [sum_const,nsmul_eq_mul,mul_comm] using hh'

theorem sector_energy_lower {n : ℕ} {θ : ℝ} (hθ : 0<θ) (B : Finset (Site 4 n))
    (U : Field n) (hpos : 0<sector θ B U) :
    (θ^2/8)*B.card≤∑p∈B ×ˢ (univ : Finset (Plane 4)),
      potential (holonomy (fun i=>U (linkAt p i))) :=
  witness_energy_lower hθ B U (sector_witness hθ B U hpos)

/-- Reconstruction survives an arbitrary continuous insertion and an actual
probability measure, so every source and density factor can be kept explicit. -/
theorem integral_sector_reconstruction {n : ℕ} (θ : ℝ) (μ : Measure (Field n))
    [IsProbabilityMeasure μ] (A : C(Field n,ℝ)) :
    (∑B∈(univ : Finset (Site 4 n)).powerset,∫U,sector θ B U*A U ∂μ)=∫U,A U ∂μ := by
  have hi (B : Finset (Site 4 n)) : Integrable (fun U=>sector θ B U*A U) μ :=
    IntegralKernel.integrable_continuous_fun μ ((continuous_sector θ B).mul A.continuous)
  rw [←integral_finsetSum _ (fun B _=>hi B)]
  apply integral_congr_ae
  filter_upwards [] with U
  rw [←sum_mul,sum_sector,one_mul]

/-- At every finite actual integration depth, the same sectors reconstruct
the normalized generated density with its transported physical mark. -/
theorem generated_sector_reconstruction (n J : ℕ) (s θ : ℝ)
    (W : C(Field (scaleIndex n J),ℝ)) (hW : ∀U,0<W U)
    (F : C(Field (scaleIndex n J),ℝ)) :
    (∑B∈(univ : Finset (Site 4 n)).powerset,
      ∫U,sector θ B U*SU2WilsonAveragedChain.mark n s J W hW F U
        ∂WilsonBlockElimination.normalizedLaw volume (SU2WilsonAveragedChain.density n s J W))=
      WilsonBlockElimination.expectation volume W F := by
  let D:=SU2WilsonAveragedChain.density n s J W
  have hD:=SU2WilsonAveragedChain.density_pos n s J W hW
  let : IsProbabilityMeasure (WilsonBlockElimination.normalizedLaw volume D):=
    WilsonBlockElimination.isProbabilityMeasure_normalizedLaw volume D hD
  rw [integral_sector_reconstruction θ _ (SU2WilsonAveragedChain.mark n s J W hW F),
    WilsonBlockElimination.integral_normalizedLaw volume D hD]
  exact SU2WilsonAveragedChain.expectation_mark n J s W hW F

/-- A current-law positive-reference source controls the actual sector
numerator with a second reference insertion. This is not a connected
activity estimate and does not remove a regional reference normalizer. -/
theorem sector_source_numerator_le {n : ℕ} (j : ℕ) {σ H β θ t : ℝ}
    (hσ : 0<σ) (hH : 0≤H) (hβ : 0<β) (hθ : 0<θ) (ht : t≤σ/2)
    (W : C(Field n,ℝ)) (hW : ∀U,0<W U)
    (hsource : ∀T : Finset (Plaquette 4 n),
      (∫U,Real.exp (σ*β*energy j T U) ∂WilsonBlockElimination.normalizedLaw volume W)≤
        Real.exp (H*T.card)) (B : Finset (Site 4 n)) (Q : Finset (Plaquette 4 n)) :
    (∫U,sector θ B U*Real.exp (t*β*energy j Q U)
      ∂WilsonBlockElimination.normalizedLaw volume W)≤
        Real.exp ((6*H-σ*wilsonReserve*β*θ^2/16)*B.card+H*Q.card) := by
  let μ:=WilsonBlockElimination.normalizedLaw volume W
  let : IsProbabilityMeasure μ:=WilsonBlockElimination.isProbabilityMeasure_normalizedLaw volume W hW
  let T:=B ×ˢ (univ : Finset (Plane 4))
  let price:=σ*wilsonReserve*β*θ^2/16*(B.card:ℝ)
  have hp (U : Field n) : sector θ B U*Real.exp (t*β*energy j Q U)≤
      Real.exp (-price)*Real.exp (σ*β*energy j (T∪Q) U) := by
    by_cases hz : sector θ B U=0
    · rw [hz,zero_mul]
      positivity
    have hspos : 0<sector θ B U:=lt_of_le_of_ne (sector_bounds θ B U).1 (Ne.symm hz)
    have hc:=sector_energy_lower hθ B U hspos
    have he:=energy_lower j T U
    have hT : energy j T U≤energy j (T∪Q) U:=
      sum_le_sum_of_subset_of_nonneg subset_union_left (fun a _ _=>energyTerm_nonneg j U a)
    have hQ : energy j Q U≤energy j (T∪Q) U:=
      sum_le_sum_of_subset_of_nonneg subset_union_right (fun a _ _=>energyTerm_nonneg j U a)
    have hprice : price≤(σ*β/2)*energy j T U := by
      have hh:=mul_le_mul_of_nonneg_left hc (by positivity [wilsonReserve_pos] : 0≤σ*β*wilsonReserve/2)
      have hh':=mul_le_mul_of_nonneg_left he (by positivity : 0≤σ*β/2)
      dsimp only [price]
      nlinarith only [hh,hh']
    have ht':=mul_le_mul_of_nonneg_right ht (mul_nonneg hβ.le (energy_nonneg j Q U))
    have hT':=mul_le_mul_of_nonneg_left hT (by positivity : 0≤σ*β/2)
    have hQ':=mul_le_mul_of_nonneg_left hQ (by positivity : 0≤σ*β/2)
    have hh : t*β*energy j Q U≤-price+σ*β*energy j (T∪Q) U := by
      nlinarith only [hprice,ht',hT',hQ']
    apply (mul_le_of_le_one_left (Real.exp_pos _).le (sector_bounds θ B U).2).trans
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr hh
  have hi : Integrable (fun U : Field n=>Real.exp (σ*β*energy j (T∪Q) U)) μ:=
    IntegralKernel.integrable_continuous_fun μ (by fun_prop)
  have hleft : Integrable (fun U : Field n=>sector θ B U*Real.exp (t*β*energy j Q U)) μ:=
    IntegralKernel.integrable_continuous_fun μ (by fun_prop)
  have hh:=integral_mono hleft (hi.const_mul (Real.exp (-price))) hp
  rw [integral_const_mul] at hh
  have hh':=mul_le_mul_of_nonneg_left (hsource (T∪Q)) (Real.exp_pos (-price)).le
  have hcard : (T∪Q).card≤6*B.card+Q.card := by
    apply (card_union_le T Q).trans
    dsimp only [T]
    have hc : Fintype.card (Plane 4)=6 := by decide
    simp only [card_product,card_univ,hc,mul_comm,le_refl]
  have hcard':=mul_le_mul_of_nonneg_left (show ((T∪Q).card:ℝ)≤6*B.card+Q.card by exact_mod_cast hcard) hH
  apply (hh.trans hh').trans
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  dsimp only [price]
  nlinarith only [hcard']

/-- A fixed current source rate and entropy pay the same thermal birth
cost at every depth where that current source estimate has been proved. -/
theorem sector_thermal_source_numerator_le {n : ℕ} (j : ℕ) {σ H β p t : ℝ}
    (hσ : 0<σ) (hH : 0≤H) (hβ : 0<β) (hp : 0<p) (ht : t≤σ/2)
    (hpaid : 192*H≤σ*wilsonReserve*p^2)
    (W : C(Field n,ℝ)) (hW : ∀U,0<W U)
    (hsource : ∀T : Finset (Plaquette 4 n),
      (∫U,Real.exp (σ*β*energy j T U) ∂WilsonBlockElimination.normalizedLaw volume W)≤
        Real.exp (H*T.card)) (B : Finset (Site 4 n)) (Q : Finset (Plaquette 4 n)) :
    (∫U,sector (p/Real.sqrt β) B U*Real.exp (t*β*energy j Q U)
      ∂WilsonBlockElimination.normalizedLaw volume W)≤
        Real.exp (-(σ*wilsonReserve*p^2/32)*B.card+H*Q.card) := by
  have hs : 0<Real.sqrt β:=Real.sqrt_pos.mpr hβ
  have hh:=sector_source_numerator_le j hσ hH hβ (div_pos hp hs) ht W hW hsource B Q
  have he : β*(p/Real.sqrt β)^2=p^2 := by
    rw [div_pow,Real.sq_sqrt hβ.le]
    field_simp
  have hrate : 6*H-σ*wilsonReserve*β*(p/Real.sqrt β)^2/16≤-(σ*wilsonReserve*p^2/32) := by
    rw [show σ*wilsonReserve*β*(p/Real.sqrt β)^2=σ*wilsonReserve*(β*(p/Real.sqrt β)^2) by ring,he]
    linarith only [hpaid]
  apply hh.trans
  exact Real.exp_le_exp.mpr (add_le_add
    (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg B.card)) le_rfl)

/-- The actual simultaneous-chart contact of the selected bad mask, in
thermal units. An integrable continuous majorant is constructed below. -/
def thermalContact {n : ℕ} (β p : ℝ) (B : Finset (Site 4 n)) (k : ℕ) (U : Field n) : ℝ :=
  (Real.sqrt β)⁻¹^k*‖iteratedFDeriv ℝ k
    (fun A=>badMask (p/Real.sqrt β) B (rotate U A)) 0‖

lemma thermalContact_bound {n : ℕ} {β p : ℝ} (hβ : 0<β) (hp : 0<p)
    (hpβ : p≤Real.sqrt β) (B : Finset (Site 4 n)) (U : Field n) (k : ℕ) (hk : k≤4) :
    thermalContact β p B k U≤((B.card:ℝ)*(221184000000/p))^k := by
  have hs : 0<Real.sqrt β:=Real.sqrt_pos.mpr hβ
  have hh:=mul_le_mul_of_nonneg_left
    (badMask_jet_bound (div_pos hp hs) ((div_le_one hs).mpr hpβ) B U k hk)
    (by positivity : (0:ℝ)≤(Real.sqrt β)⁻¹^k)
  apply hh.trans_eq
  rw [←mul_pow]
  congr 1
  field_simp

/-- Differentiating the selected bad mask preserves its full simultaneous
birth payment. Only the matched reference energy is used pointwise. -/
theorem thermalContact_source_pointwise {n : ℕ} (j : ℕ) {σ β p t : ℝ}
    (hσ : 0<σ) (hβ : 0<β) (hp : 0<p) (hpβ : p≤Real.sqrt β) (ht : t≤σ/2)
    (B : Finset (Site 4 n)) (Q : Finset (Plaquette 4 n)) (k : ℕ) (hk : k≤4) (U : Field n) :
    thermalContact β p B k U*Real.exp (t*β*energy j Q U)≤
      ((B.card:ℝ)*(221184000000/p))^k*
        Real.exp (-(σ*wilsonReserve*p^2/16)*B.card)*
          Real.exp (σ*β*energy j ((B ×ˢ (univ : Finset (Plane 4)))∪Q) U) := by
  let θ:=p/Real.sqrt β
  let T:=B ×ˢ (univ : Finset (Plane 4))
  let price:=σ*wilsonReserve*p^2/16*(B.card:ℝ)
  have hs : 0<Real.sqrt β:=Real.sqrt_pos.mpr hβ
  have hθ : 0<θ:=div_pos hp hs
  by_cases hz : iteratedFDeriv ℝ k (fun A=>badMask θ B (rotate U A)) 0=0
  · simp only [thermalContact,show p/Real.sqrt β=θ from rfl,hz,norm_zero,mul_zero,zero_mul]
    positivity
  have hc:=witness_energy_lower hθ B U (badMask_jet_witness hθ B U k hk hz)
  have he:=energy_lower j T U
  have hT : energy j T U≤energy j (T∪Q) U:=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun a _ _=>energyTerm_nonneg j U a)
  have hQ : energy j Q U≤energy j (T∪Q) U:=
    sum_le_sum_of_subset_of_nonneg subset_union_right (fun a _ _=>energyTerm_nonneg j U a)
  have hθeq : β*θ^2=p^2 := by
    dsimp only [θ]
    rw [div_pow,Real.sq_sqrt hβ.le]
    field_simp
  have hprice : price≤(σ*β/2)*energy j T U := by
    have hh:=mul_le_mul_of_nonneg_left hc (by positivity [wilsonReserve_pos] : 0≤σ*β*wilsonReserve/2)
    have hh':=mul_le_mul_of_nonneg_left he (by positivity : 0≤σ*β/2)
    have heq : σ*β*wilsonReserve/2*((θ^2/8)*B.card)=price := by
      dsimp only [price]
      calc
        _=(σ*wilsonReserve/16)*(β*θ^2)*B.card := by ring
        _=_ := by rw [hθeq];ring
    rw [heq] at hh
    nlinarith only [hh,hh']
  have ht':=mul_le_mul_of_nonneg_right ht (mul_nonneg hβ.le (energy_nonneg j Q U))
  have hT':=mul_le_mul_of_nonneg_left hT (by positivity : 0≤σ*β/2)
  have hQ':=mul_le_mul_of_nonneg_left hQ (by positivity : 0≤σ*β/2)
  have hpay : t*β*energy j Q U≤-price+σ*β*energy j (T∪Q) U := by
    nlinarith only [hprice,ht',hT',hQ']
  have hnorm:=thermalContact_bound hβ hp hpβ B U k hk
  apply (mul_le_mul_of_nonneg_right hnorm (Real.exp_pos _).le).trans
  rw [neg_mul]
  change ((B.card:ℝ)*(221184000000/p))^k*Real.exp (t*β*energy j Q U)≤
    ((B.card:ℝ)*(221184000000/p))^k*Real.exp (-price)*Real.exp (σ*β*energy j (T∪Q) U)
  calc
    _≤((B.card:ℝ)*(221184000000/p))^k*Real.exp (-price+σ*β*energy j (T∪Q) U) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpay) (by positivity)
    _=_ := by rw [Real.exp_add];ring

/-- A continuous integrable majorant pays every differentiated selected
bad mask with the same thermal birth exponent. The source premise is under
this exact current normalized law. Measurability or integrability defaults
for the contact itself play no role in this certificate. -/
theorem exists_thermalContact_source_majorant {n : ℕ} (j : ℕ) {σ H β p t : ℝ}
    (hσ : 0<σ) (hH : 0≤H) (hβ : 0<β) (hp : 0<p) (hpβ : p≤Real.sqrt β) (ht : t≤σ/2)
    (hpaid : 192*H≤σ*wilsonReserve*p^2)
    (W : C(Field n,ℝ)) (hW : ∀U,0<W U)
    (hsource : ∀T : Finset (Plaquette 4 n),
      (∫U,Real.exp (σ*β*energy j T U) ∂WilsonBlockElimination.normalizedLaw volume W)≤
        Real.exp (H*T.card)) (B : Finset (Site 4 n)) (Q : Finset (Plaquette 4 n))
    (k : ℕ) (hk : k≤4) :
    ∃A : C(Field n,ℝ), (∀U,0≤A U) ∧
      (∀U,thermalContact β p B k U*Real.exp (t*β*energy j Q U)≤A U) ∧
      (∫U,A U ∂WilsonBlockElimination.normalizedLaw volume W)≤
        ((B.card:ℝ)*(221184000000/p))^k*
          Real.exp (-(σ*wilsonReserve*p^2/32)*B.card+H*Q.card) := by
  let μ:=WilsonBlockElimination.normalizedLaw volume W
  let : IsProbabilityMeasure μ:=WilsonBlockElimination.isProbabilityMeasure_normalizedLaw volume W hW
  let T:=B ×ˢ (univ : Finset (Plane 4))
  let C:=((B.card:ℝ)*(221184000000/p))^k
  let price:=σ*wilsonReserve*p^2/16*(B.card:ℝ)
  let A : C(Field n,ℝ):=⟨fun U=>C*Real.exp (-price)*Real.exp (σ*β*energy j (T∪Q) U),by fun_prop⟩
  have hC : 0≤C := by dsimp only [C];positivity
  have hcard : (T∪Q).card≤6*B.card+Q.card := by
    apply (card_union_le T Q).trans
    have hc : Fintype.card (Plane 4)=6 := by decide
    simp only [T,card_product,card_univ,hc,mul_comm,le_refl]
  have hcard':=mul_le_mul_of_nonneg_left
    (show ((T∪Q).card:ℝ)≤6*B.card+Q.card by exact_mod_cast hcard) hH
  have hpaid':=mul_le_mul_of_nonneg_right hpaid (Nat.cast_nonneg B.card)
  have hexp : -price+H*(T∪Q).card≤-(σ*wilsonReserve*p^2/32)*B.card+H*Q.card := by
    dsimp only [price]
    nlinarith only [hcard',hpaid']
  refine ⟨A,fun U=>mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (Real.exp_pos _).le,?_,?_⟩
  · intro U
    simpa only [A,ContinuousMap.coe_mk,C,price,T,neg_mul] using
      thermalContact_source_pointwise j hσ hβ hp hpβ ht B Q k hk U
  · change (∫U,C*Real.exp (-price)*Real.exp (σ*β*energy j (T∪Q) U) ∂μ)≤_
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (hsource (T∪Q))
      (mul_nonneg hC (Real.exp_pos (-price)).le)).trans
    calc
      _=C*Real.exp (-price+H*(T∪Q).card) := by rw [Real.exp_add];ring
      _≤_ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hC

end Mettapedia.QuantumTheory.YangMills.WilsonFieldPartition
