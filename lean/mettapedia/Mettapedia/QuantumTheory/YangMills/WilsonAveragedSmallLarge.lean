import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedFiniteEnergy

/-!
# Local small/large-field implications for the actual averaged Wilson block

One coarse plaquette is controlled by four tiled fine plaquettes, the
local coherence neighborhoods of its four links, and the actual kernel
mismatches. All constants precede volume and both fields. The local
implication is deterministic. Kernel-type patterns also have an actual
normalized joint tail under every positive fine prior. Coherent-curvature
sources are transported with an explicit rate and entropy loss whenever
the current fine law pays its selected-energy sources. The initial Wilson
law pays that premise. Depth-uniform source preservation, connected
activities and their interfaces remain separate obligations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
open Finset MeasureTheory
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonAveragedSmallLarge
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration
open SU2WilsonAveragedBlock SU2WilsonAveragedPaths SU2WilsonAveragedClassical
open SU2WilsonAveragedCurvature SU2WilsonAveragedFiniteEnergy

def plaquetteChord {n : ℕ} (U : Field n) (p : Plaquette 4 n) : ℝ :=
  ‖quaternion (holonomy (fun i=>U (linkAt p i)))-1‖

def kernelChord {n : ℕ} (V : Field n) (U : Field (doubleIndex n)) (l : Link 4 n) : ℝ :=
  ‖quaternion (V l)-quaternion (SU2WilsonAveragedJets.polar (mean U l))‖

/-- Actual one-step backward plaquette support, with seam coincidences
removed by finite-set union. -/
def backwardPlaquettes {n : ℕ} (p : Plaquette 4 n) : Finset (Plaquette 4 (doubleIndex n)) :=
  univ.image (blockPlaquetteTile p) ∪
    univ.biUnion (fun i : Fin 4=>meanCurvatureNeighborhood (linkAt p i))

lemma card_backwardPlaquettes_le {n : ℕ} (p : Plaquette 4 n) :
    (backwardPlaquettes p).card≤1028 := by
  apply (card_union_le _ _).trans
  have ht : (univ.image (blockPlaquetteTile p)).card≤4 :=
    (card_image_le).trans (by norm_num)
  have hm : (univ.biUnion (fun i : Fin 4=>meanCurvatureNeighborhood (linkAt p i))).card≤1024 := by
    apply card_biUnion_le.trans
    calc
      _≤∑_i : Fin 4,256 := sum_le_sum (fun i _=>card_meanCurvatureNeighborhood_le _)
      _=1024 := by norm_num
  exact Nat.add_le_add ht hm

/-- Summing actual backward supports has bounded overlap on every torus.
The four-tile family is injective; ordered-path neighborhoods contribute
at most four boundary positions times sixteen planes times 1024. -/
lemma sum_backwardPlaquettes_le {n : ℕ} (f : Plaquette 4 (doubleIndex n) → ℝ)
    (hf : ∀q,0≤f q) :
    (∑p : Plaquette 4 n,∑q∈backwardPlaquettes p,f q)≤65537*∑q,f q := by
  have hlocal (p : Plaquette 4 n) :
      (∑q∈backwardPlaquettes p,f q)≤
        (∑j : Fin 2×Fin 2,f (blockPlaquetteTile p j))+
          ∑i : Fin 4,∑q∈meanCurvatureNeighborhood (linkAt p i),f q := by
    have ht : (∑q∈univ.image (blockPlaquetteTile p),f q)=
        ∑j : Fin 2×Fin 2,f (blockPlaquetteTile p j) := by
      rw [sum_image (fun a _ b _ he=>congrArg Prod.snd
        (@blockPlaquetteTile_injective n (p,a) (p,b) he))]
    have hu := sum_union_inter (s₁:=univ.image (blockPlaquetteTile p))
      (s₂:=univ.biUnion (fun i : Fin 4=>meanCurvatureNeighborhood (linkAt p i))) (f:=f)
    have hn : 0≤∑q∈(univ.image (blockPlaquetteTile p)) ∩
        (univ.biUnion (fun i : Fin 4=>meanCurvatureNeighborhood (linkAt p i))),f q :=
      sum_nonneg (fun q _=>hf q)
    have hb := Mettapedia.ProbabilityTheory.FiniteWitnesses.sum_biUnion_le_of_nonneg univ
      (fun i : Fin 4=>meanCurvatureNeighborhood (linkAt p i)) f hf
    rw [ht] at hu
    dsimp only [backwardPlaquettes]
    linarith only [hu,hn,hb]
  have hm (i : Fin 4) :
      (∑p : Plaquette 4 n,∑q∈meanCurvatureNeighborhood (linkAt p i),f q)≤16384*∑q,f q := by
    have hi := sum_linkAt_weight_le (d:=4)
      (fun l : Link 4 n=>∑q∈meanCurvatureNeighborhood l,f q)
      (fun l=>sum_nonneg (fun q _=>hf q)) i
    have hn := sum_meanCurvatureNeighborhood_le f hf
    norm_num only at hi
    linarith only [hi,hn]
  have hmean : (∑p : Plaquette 4 n,∑i : Fin 4,
      ∑q∈meanCurvatureNeighborhood (linkAt p i),f q)≤65536*∑q,f q := by
    rw [sum_comm]
    calc
      _≤∑_i : Fin 4,16384*∑q,f q := sum_le_sum (fun i _=>hm i)
      _=_ := by simp;ring
  have hh := sum_le_sum (s:=univ) (fun p _=>hlocal p)
  rw [sum_add_distrib] at hh
  have ht := sum_blockPlaquetteTile_le f hf
  linarith only [hh,hmean,ht]

lemma backwardPlaquettes_incidence_le {n : ℕ} (q : Plaquette 4 (doubleIndex n)) :
    Fintype.card {p : Plaquette 4 n // q∈backwardPlaquettes p}≤65537 := by
  have h := sum_backwardPlaquettes_le
    (fun r : Plaquette 4 (doubleIndex n)=>if r=q then (1:ℝ) else 0)
    (fun _=>by split_ifs <;> norm_num)
  simp only [sum_ite_eq',mem_univ,ite_true] at h
  have he : (∑p : Plaquette 4 n,if q∈backwardPlaquettes p then (1:ℝ) else 0)=
      ((univ.filter (fun p : Plaquette 4 n=>q∈backwardPlaquettes p)).card:ℝ) := by
    rw [←sum_filter]
    simp
  rw [he] at h
  rw [Fintype.card_subtype]
  exact_mod_cast h

lemma card_backwardUnion_le {n : ℕ} (S : Finset (Plaquette 4 n)) :
    (S.biUnion backwardPlaquettes).card≤1028*S.card := by
  apply card_biUnion_le.trans
  calc
    _≤∑_p∈S,1028 := sum_le_sum (fun p _=>card_backwardPlaquettes_le p)
    _=_ := by simp;omega

/-- Selected sources pay the witness overlap once, without independence
or a restriction of the exterior field. -/
lemma sum_backwardPlaquettes_selected_le {n : ℕ} (S : Finset (Plaquette 4 n))
    (f : Plaquette 4 (doubleIndex n) → ℝ) (hf : ∀q,0≤f q) :
    (∑p∈S,∑q∈backwardPlaquettes p,f q)≤65537*∑q∈S.biUnion backwardPlaquettes,f q :=
  Mettapedia.ProbabilityTheory.FiniteWitnesses.sum_neighborhoods_le_incidence
    backwardPlaquettes f hf backwardPlaquettes_incidence_le S

/-- Fine energy price for selected plaquettes in the local comparison. -/
def energyWitnessCost : ℝ := 16416*65537

lemma energyWitnessCost_pos : 0<energyWitnessCost := by norm_num [energyWitnessCost]

lemma card_supportUnion_le {n : ℕ} (S : Finset (Plaquette 4 n)) :
    (S.biUnion support).card≤4*S.card := by
  apply card_biUnion_le.trans
  calc
    _≤∑_p∈S,4 := sum_le_sum (fun p _=>card_support_le p)
    _=_ := by simp;omega

/-- Boundary link incidence includes all four positions, including seams. -/
lemma sum_boundary_selected_le {n : ℕ} (S : Finset (Plaquette 4 n))
    (f : Link 4 n→ℝ) (hf : ∀l,0≤f l) :
    (∑p∈S,∑i : Fin 4,f (linkAt p i))≤64*∑l∈S.biUnion support,f l := by
  have hi (l : Link 4 n) : Fintype.card {p : Plaquette 4 n // l∈support p}≤64 := by
    rw [Fintype.card_subtype]
    exact card_incident_le 4 n l
  have h := Mettapedia.ProbabilityTheory.FiniteWitnesses.sum_neighborhoods_le_incidence
    support f hf hi S
  have he (p : Plaquette 4 n) : (∑l∈support p,f l)=∑i : Fin 4,f (linkAt p i) := by
    exact sum_image (fun a _ b _ h=>linkAt_injective p h)
  simpa only [he,Nat.cast_ofNat] using h

lemma plaquetteChord_sq {n : ℕ} (U : Field n) (p : Plaquette 4 n) :
    plaquetteChord U p^2=2*potential (holonomy (fun i=>U (linkAt p i))) :=
  norm_quaternion_sub_one_sq _

private lemma square_triangle (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (h : a≤c+b) (hs : c^2≤4*d) : a^2≤2*b^2+8*d := by
  have ht:=(sq_le_sq₀ ha (add_nonneg hc hb)).mpr h
  nlinarith only [ht,hs,sq_nonneg (c-b)]

lemma plaquette_potential_comparison (u v : Fin 4 → SU2) :
    potential (holonomy u)≤2*potential (holonomy v)+
      4*∑i : Fin 4,‖quaternion (u i)-quaternion (v i)‖^2 := by
  have hd:=norm_holonomy_difference_le u v
  have ht : ‖quaternion (holonomy u)-1‖≤
      ‖quaternion (holonomy u)-quaternion (holonomy v)‖+
        ‖quaternion (holonomy v)-1‖ := by
    calc
      _=‖(quaternion (holonomy u)-quaternion (holonomy v))+
        (quaternion (holonomy v)-1)‖ := by rw [sub_add_sub_cancel]
      _≤_ := norm_add_le _ _
  have hh : ‖quaternion (holonomy u)-1‖≤
      (∑i : Fin 4,‖quaternion (u i)-quaternion (v i)‖)+‖quaternion (holonomy v)-1‖ := by
    linarith only [hd,ht]
  have hc:=sq_sum_le_card_mul_sum_sq (s:=univ)
    (f:=fun i : Fin 4=>‖quaternion (u i)-quaternion (v i)‖)
  norm_num only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at hc
  have hsum : 0≤∑i : Fin 4,‖quaternion (u i)-quaternion (v i)‖ :=
    sum_nonneg (fun i _=>norm_nonneg _)
  have hs:=square_triangle ‖quaternion (holonomy u)-1‖ ‖quaternion (holonomy v)-1‖
    (∑i : Fin 4,‖quaternion (u i)-quaternion (v i)‖)
    (∑i : Fin 4,‖quaternion (u i)-quaternion (v i)‖^2)
    (norm_nonneg _) (norm_nonneg _) hsum hh hc
  simp only [norm_quaternion_sub_one_sq] at hs
  linarith only [hs]

/-- The finite-cell inequality keeps the full noncommutative plaquette
products and the actual soft mismatch. -/
theorem coarse_potential_local_le {n : ℕ} (V : Field n) (U : Field (doubleIndex n))
    (p : Plaquette 4 n) :
    potential (holonomy (fun i=>V (linkAt p i)))≤
      8*(∑j : Fin 2 × Fin 2,potential (holonomy (fun i=>U (linkAt (blockPlaquetteTile p j) i))))+
      4096*(∑i : Fin 4,∑q∈meanCurvatureNeighborhood (linkAt p i),
        potential (holonomy (fun k=>U (linkAt q k))))+
      16*∑i : Fin 4,softGap V U (linkAt p i) := by
  have hc:=plaquette_potential_comparison (fun i=>V (linkAt p i)) (fun i=>blockField U (linkAt p i))
  have ht:=potential_holonomy_blockField_le U p
  have hl:=sum_le_sum (s:=univ) (fun i (_ : i∈(univ : Finset (Fin 4)))=>
    path_chord_sq_le_mismatch_defect V U (linkAt p i))
  have hm:=sum_le_sum (s:=univ) (fun i (_ : i∈(univ : Finset (Fin 4)))=>
    meanDefect_local_curvature_le U (linkAt p i))
  simp only [sum_add_distrib,←mul_sum] at hl hm
  linarith only [hc,ht,hl,hm]

/-- Selected coarse energies are controlled under the actual kernel, with
their fine witness union and their boundary noise kept explicit. -/
theorem coarse_energy_selected_le {n : ℕ} (S : Finset (Plaquette 4 n))
    (V : Field n) (U : Field (doubleIndex n)) :
    (∑p∈S,potential (holonomy (fun i=>V (linkAt p i))))≤
      energyWitnessCost*(∑q∈S.biUnion backwardPlaquettes,
        potential (holonomy (fun i=>U (linkAt q i))))+
      1024*∑l∈S.biUnion support,softGap V U l := by
  let f := fun q : Plaquette 4 (doubleIndex n)=>potential (holonomy (fun i=>U (linkAt q i)))
  have hl (p : Plaquette 4 n) :
      potential (holonomy (fun i=>V (linkAt p i)))≤
        16416*(∑q∈backwardPlaquettes p,f q)+16*∑i : Fin 4,softGap V U (linkAt p i) := by
    have ht : (∑j : Fin 2×Fin 2,f (blockPlaquetteTile p j))≤
        4*∑q∈backwardPlaquettes p,f q := by
      calc
        _≤∑_j : Fin 2×Fin 2,∑q∈backwardPlaquettes p,f q := sum_le_sum (fun j _=>
          single_le_sum (fun q _=>(potential_bounds _).1)
            (mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩)))
        _=_ := by norm_num
    have hm : (∑i : Fin 4,∑q∈meanCurvatureNeighborhood (linkAt p i),f q)≤
        4*∑q∈backwardPlaquettes p,f q := by
      calc
        _≤∑_i : Fin 4,∑q∈backwardPlaquettes p,f q := sum_le_sum (fun i _=>
          sum_le_sum_of_subset_of_nonneg
            (fun q hq=>mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,hq⟩))
            (fun q _ _=>(potential_bounds _).1))
        _=_ := by norm_num
    have hh := coarse_potential_local_le V U p
    change potential (holonomy (fun i=>V (linkAt p i)))≤_
    dsimp only [f] at ht hm
    linarith only [hh,ht,hm]
  have hh := sum_le_sum (s:=S) (fun p _=>hl p)
  simp only [sum_add_distrib,←mul_sum] at hh
  have he := sum_backwardPlaquettes_selected_le S f (fun _=>(potential_bounds _).1)
  have hn := sum_boundary_selected_le S (softGap V U) (softGap_nonneg V U)
  dsimp only [energyWitnessCost,f] at *
  nlinarith only [hh,he,hn]

/-- Exact one-step source transport for the implementing normalized kernel.
It applies to every positive continuous fine density satisfying the stated
source bound. The displayed losses are explicit and are not depth uniform. -/
theorem coarse_energy_source_le (n : ℕ) {β s σ H : ℝ} (hβ : 0<β)
    (hscale : 4*β≤s) (hσ : 0≤σ) (hσ1 : σ≤1) (hH : 0≤H)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀U,0<W U)
    (hsource : ∀T : Finset (Plaquette 4 (doubleIndex n)),
      (∫U,Real.exp (σ*β*(∑q∈T,potential (holonomy (fun i=>U (linkAt q i)))))
        ∂fineLaw n W)≤Real.exp (H*T.card))
    (S : Finset (Plaquette 4 n)) :
    (∫V,Real.exp ((σ/energyWitnessCost)*β*
      (∑p∈S,potential (holonomy (fun i=>V (linkAt p i))))) ∂coarseLaw n s W)≤
      Real.exp ((1028*H+32)*S.card) := by
  let T := S.biUnion backwardPlaquettes
  let A := S.biUnion support
  let rate := σ/energyWitnessCost
  let t := rate*β*1024/s
  have hs : 0<s := lt_of_lt_of_le (by positivity) hscale
  have hrate : 0≤rate := div_nonneg hσ energyWitnessCost_pos.le
  have ht : 0≤t := by dsimp only [t];positivity
  have ht1 : t≤1/2 := by
    apply (div_le_iff₀ hs).mpr
    have hc : rate*1024≤2 := by
      change σ/energyWitnessCost*1024≤2
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ energyWitnessCost_pos).mpr
      norm_num [energyWitnessCost]
      linarith only [hσ1]
    nlinarith only [mul_le_mul_of_nonneg_right hc hβ.le,hscale]
  let G : C(Field (doubleIndex n),ℝ) :=
    ⟨fun U=>Real.exp (σ*β*(∑q∈T,potential (holonomy (fun i=>U (linkAt q i))))),by
      simp only [←SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
      fun_prop⟩
  let F : C(Field n,ℝ) :=
    ⟨fun V=>Real.exp (rate*β*(∑p∈S,potential (holonomy (fun i=>V (linkAt p i))))),by
      unfold SU2WilsonBlockIntegration.potential holonomy
      fun_prop⟩
  have hn := jointLaw_weighted_mismatch_source_le n hs.le W hW G
    (fun U=>(Real.exp_pos _).le) (fun l=>if l∈A then t else 0)
    (fun l=>by split_ifs <;> first | exact ht | rfl)
    (fun l=>by split_ifs <;> first | exact ht1 | norm_num)
  have hsum : (∑l : Link 4 n,if l∈A then t else 0)=t*A.card := by
    simp only [Finset.sum_ite_mem_eq,Finset.sum_const,nsmul_eq_mul]
    ring
  have hex (p : Field n×Field (doubleIndex n)) :
      Real.exp (s*∑l,(if l∈A then t else 0)*softGap p.1 p.2 l)*G p.2=
        Real.exp (σ*β*(∑q∈T,potential (holonomy (fun i=>p.2 (linkAt q i))))+
          rate*β*1024*(∑l∈A,softGap p.1 p.2 l)) := by
    simp only [G,ContinuousMap.coe_mk,ite_mul,zero_mul,Finset.sum_ite_mem_eq,←mul_sum,
      ←Real.exp_add]
    congr 1
    dsimp only [t]
    field_simp [hs.ne']
    ring
  simp_rw [hex] at hn
  rw [hsum] at hn
  let μ := jointLaw n s W
  let : IsProbabilityMeasure μ := jointLaw_probability n s W hW
  have hi := integral_mono
    (f:=fun p : Field n×Field (doubleIndex n)=>F p.1)
    (g:=fun p : Field n×Field (doubleIndex n)=>Real.exp
      (σ*β*(∑q∈T,potential (holonomy (fun i=>p.2 (linkAt q i))))+
        rate*β*1024*(∑l∈A,softGap p.1 p.2 l))) (μ:=μ)
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ
      (F.continuous.comp continuous_fst))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by
      simp only [←SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
      unfold softGap
      fun_prop))
    (fun p=>Real.exp_le_exp.mpr (show rate*β*(∑q∈S,potential (holonomy (fun i=>p.1 (linkAt q i))))≤_
      from (mul_le_mul_of_nonneg_left (coarse_energy_selected_le S p.1 p.2)
        (mul_nonneg hrate hβ.le)).trans_eq (by
          dsimp only [rate,T,A]
          field_simp [energyWitnessCost_pos.ne'])))
  change (∫p,F p.1 ∂jointLaw n s W)≤_ at hi
  rw [integral_joint_coarse n s W hW F] at hi
  apply hi.trans (hn.trans ?_)
  have hG : (∫U,G U ∂fineLaw n W)≤Real.exp (H*T.card) := hsource T
  apply (mul_le_mul_of_nonneg_left hG (Real.exp_pos _).le).trans
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hT : (T.card:ℝ)≤1028*S.card := by exact_mod_cast card_backwardUnion_le S
  have hA : (A.card:ℝ)≤4*S.card := by exact_mod_cast card_supportUnion_le S
  nlinarith only [mul_le_mul_of_nonneg_left hT hH,
    mul_le_mul_of_nonneg_right ht1 (Nat.cast_nonneg A.card),hA]

/-- Actual Wilson initial data pay the input source in `coarse_energy_source_le`.
The output law is the full normalized stochastic marginal, not a Wilson ansatz. -/
theorem wilson_coarse_energy_source_le (n : ℕ) {β s : ℝ} (hβ : 0<β)
    (hscale : 4*β≤s) (S : Finset (Plaquette 4 n)) :
    (∫V,Real.exp ((SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale/energyWitnessCost)*β*
      (∑p∈S,potential (holonomy (fun i=>V (linkAt p i)))))
        ∂coarseLaw n s (wilsonDensity n β))≤
      Real.exp ((1028*SU2WilsonAssembly.Periodic.partitionCost+32)*S.card) := by
  apply coarse_energy_source_le n hβ hscale
    SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale_pos.le
    (by norm_num [SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.thermalSourceScale])
    SU2WilsonAssembly.Periodic.partitionCost_pos.le
    (wilsonDensity n β) (wilsonDensity_pos n β) ?_ S
  intro T
  have he : (∫U,Real.exp
      (SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale*β*
        (∑q∈T,SU2WilsonAssembly.ScaleTwo.plaquetteAction q U))
          ∂fineLaw n (wilsonDensity n β))≤
        Real.exp ((T.card:ℝ)*SU2WilsonAssembly.Periodic.partitionCost) :=
    SU2WilsonAssembly.ScaleTwo.FullSource.plaquette_set_source_le n hβ T
  simpa only [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply,mul_comm] using he

/-- The elementary source transport enlarges entropy relative to rate.
This is a loss of this estimate, not an instability theorem for the kernel. -/
theorem source_transport_entropy_rate {σ H : ℝ} (hσ : 0<σ) :
    (1028*H+32)/(σ/energyWitnessCost)=
      (1028*energyWitnessCost)*(H/σ)+32*energyWitnessCost/σ := by
  field_simp [hσ.ne',energyWitnessCost_pos.ne']

/-- Radius form in Wilson-potential units. The constant includes every
nearby coherence plaquette and the four actual kernel links. -/
theorem coarse_potential_le_of_local {n : ℕ} (V : Field n) (U : Field (doubleIndex n))
    (p : Plaquette 4 n) {ε : ℝ} (hε : 0≤ε)
    (hU : ∀q∈backwardPlaquettes p,potential (holonomy (fun k=>U (linkAt q k)))≤ε)
    (hK : ∀i : Fin 4,softGap V U (linkAt p i)≤ε) :
    potential (holonomy (fun i=>V (linkAt p i)))≤4194400*ε := by
  have ht : (∑j : Fin 2 × Fin 2,potential (holonomy (fun i=>U (linkAt (blockPlaquetteTile p j) i))))≤4*ε := by
    calc
      _≤∑_j : Fin 2 × Fin 2,ε := sum_le_sum (fun j _=>hU _
        (mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩)))
      _=4*ε := by norm_num
  have hm : (∑i : Fin 4,∑q∈meanCurvatureNeighborhood (linkAt p i),
      potential (holonomy (fun k=>U (linkAt q k))))≤1024*ε := by
    calc
      _≤∑_i : Fin 4,256*ε := by
        apply sum_le_sum
        intro i _
        calc
          _≤∑_q∈meanCurvatureNeighborhood (linkAt p i),ε := sum_le_sum (fun q hq=>hU q
            (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,hq⟩)))
          _=(meanCurvatureNeighborhood (linkAt p i)).card*ε := by simp
          _≤256*ε := mul_le_mul_of_nonneg_right (by exact_mod_cast card_meanCurvatureNeighborhood_le (linkAt p i)) hε
      _=1024*ε := by norm_num;ring
  have hk : (∑i : Fin 4,softGap V U (linkAt p i))≤4*ε := by
    simpa using sum_le_sum (s:=univ) (fun i _=>hK i)
  linarith only [coarse_potential_local_le V U p,ht,hm,hk]

lemma softGap_le_kernelChord_sq_half {n : ℕ} (V : Field n) (U : Field (doubleIndex n))
    (l : Link 4 n) : softGap V U l≤kernelChord V U l^2/2 := by
  unfold softGap kernelChord
  rw [SU2WilsonAveragedJets.soft_link_identity]
  have hr : ‖mean U l‖/2≤(1/2:ℝ) := by linarith only [norm_mean_le U l]
  calc
    _≤(1/2:ℝ)*‖quaternion (V l)-quaternion (SU2WilsonAveragedJets.polar (mean U l))‖^2 :=
      mul_le_mul_of_nonneg_right hr (sq_nonneg _)
    _=_ := by ring

/-- A fully local, volume-independent implication in quaternion chord units.
The polar direction is only a diagnostic of the implementing stochastic
kernel; it is not substituted as a deterministic integration map. -/
theorem coarse_chord_le_of_local {n : ℕ} (V : Field n) (U : Field (doubleIndex n))
    (p : Plaquette 4 n) {θ : ℝ} (hθ : 0≤θ)
    (hU : ∀q∈backwardPlaquettes p,plaquetteChord U q≤θ)
    (hK : ∀i : Fin 4,kernelChord V U (linkAt p i)≤θ) :
    plaquetteChord V p≤4096*θ := by
  have hf (q : Plaquette 4 (doubleIndex n)) (hq : q∈backwardPlaquettes p) :
      potential (holonomy (fun k=>U (linkAt q k)))≤θ^2/2 := by
    have hs:=(sq_le_sq₀ (norm_nonneg _) hθ).mpr (hU q hq)
    change plaquetteChord U q^2≤θ^2 at hs
    rw [plaquetteChord_sq] at hs
    linarith only [hs]
  have hk (i : Fin 4) : softGap V U (linkAt p i)≤θ^2/2 := by
    have hs:=(sq_le_sq₀ (norm_nonneg _) hθ).mpr (hK i)
    change kernelChord V U (linkAt p i)^2≤θ^2 at hs
    linarith only [hs,softGap_le_kernelChord_sq_half V U (linkAt p i)]
  have hc:=coarse_potential_le_of_local V U p (by positivity : 0≤θ^2/2) hf hk
  have he:=plaquetteChord_sq V p
  have hn : 0≤plaquetteChord V p := norm_nonneg _
  nlinarith only [hc,he,hn,hθ,sq_nonneg θ]

/-- A coarse bad plaquette has a fine-curvature or kernel-mismatch witness
inside its actual one-step backward support. This is not a tail bound. -/
theorem coarse_bad_has_local_witness {n : ℕ} (V : Field n) (U : Field (doubleIndex n))
    (p : Plaquette 4 n) {θ : ℝ} (hθ : 0≤θ) (hbad : 4096*θ<plaquetteChord V p) :
    (∃q∈backwardPlaquettes p,θ<plaquetteChord U q) ∨
      ∃i : Fin 4,θ<kernelChord V U (linkAt p i) := by
  by_cases hf : ∃q∈backwardPlaquettes p,θ<plaquetteChord U q
  · exact Or.inl hf
  · right
    by_contra hk
    push Not at hf hk
    exact (not_lt_of_ge (coarse_chord_le_of_local V U p hθ hf hk)) hbad

/-- Near-zero actual means require a fixed positive fine curvature in their
own coherence neighborhood. No total-energy or volume factor is used. -/
theorem low_mean_has_local_curvature {n : ℕ} (U : Field (doubleIndex n)) (l : Link 4 n)
    (hM : ‖mean U l‖≤(1/2:ℝ)) :
    ∃q∈meanCurvatureNeighborhood l,(1/512:ℝ)<plaquetteChord U q := by
  by_contra! h
  have hp (q : Plaquette 4 (doubleIndex n)) (hq : q∈meanCurvatureNeighborhood l) :
      potential (holonomy (fun i=>U (linkAt q i)))≤(1/524288:ℝ) := by
    have hs:=(sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1/512)).mpr (h q hq)
    change plaquetteChord U q^2≤(1/512:ℝ)^2 at hs
    rw [plaquetteChord_sq] at hs
    linarith only [hs]
  have hs : (∑q∈meanCurvatureNeighborhood l,potential (holonomy (fun i=>U (linkAt q i))))≤1/2048 := by
    calc
      _≤∑_q∈meanCurvatureNeighborhood l,(1/524288:ℝ) := sum_le_sum hp
      _=(meanCurvatureNeighborhood l).card*(1/524288:ℝ) := by simp
      _≤256*(1/524288:ℝ) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_meanCurvatureNeighborhood_le l) (by norm_num)
      _=1/2048 := by norm_num
  have hd:=meanDefect_local_curvature_le U l
  have hn:=SU2WilsonAveragedNormalizer.norm_defect_le_meanDefect U l
  linarith only [hs,hd,hn,hM]

lemma softGap_ge_of_kernelChord {n : ℕ} (V : Field n) (U : Field (doubleIndex n))
    (l : Link 4 n) {θ : ℝ} (hθ : 0≤θ)
    (hM : (1/2:ℝ)≤‖mean U l‖) (hK : θ≤kernelChord V U l) :
    θ^2/4≤softGap V U l := by
  have hs:=(sq_le_sq₀ hθ (show 0≤kernelChord V U l from norm_nonneg _)).mpr hK
  have hr : (1/4:ℝ)≤‖mean U l‖/2 := by linarith only [hM]
  calc
    _=(1/4:ℝ)*θ^2 := by ring
    _≤(‖mean U l‖/2)*θ^2 := mul_le_mul_of_nonneg_right hr (sq_nonneg θ)
    _≤(‖mean U l‖/2)*kernelChord V U l^2 :=
      mul_le_mul_of_nonneg_left hs (div_nonneg (norm_nonneg _) (by norm_num))
    _=softGap V U l := (SU2WilsonAveragedJets.soft_link_identity _ _).symm

/-- Kernel-type bad patterns have a genuine tail under every positive
current prior. Retained bad variables are integrated with their exact
generated joint law. This does not assert a reverse bound at bad fixed V
or a factorization into connected activities. -/
theorem joint_bad_kernel_pattern_le (n : ℕ) {s θ : ℝ} (hs : 0≤s) (hθ : 0≤θ)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀U,0<W U) (S : Finset (Link 4 n)) :
    (jointLaw n s W).real {p | ∀l∈S,(1/2:ℝ)≤‖mean p.2 l‖ ∧ θ≤kernelChord p.1 p.2 l}≤
      Real.exp ((8-s*θ^2/8)*S.card) := by
  let _:=jointLaw_probability n s W hW
  have hsub : {p : Field n × Field (doubleIndex n) |
      ∀l∈S,(1/2:ℝ)≤‖mean p.2 l‖ ∧ θ≤kernelChord p.1 p.2 l}⊆
      {p | ∀l∈S,θ^2/4≤softGap p.1 p.2 l} := by
    intro p hp l hl
    exact softGap_ge_of_kernelChord p.1 p.2 l hθ (hp l hl).1 (hp l hl).2
  apply (measureReal_mono (μ:=jointLaw n s W) hsub).trans
  have h:=jointLaw_bad_mismatch_pattern_le n hs W hW S (θ^2/4)
  have he : (8-s*(θ^2/4)/2)*(S.card:ℝ)=(8-s*θ^2/8)*S.card := by ring
  rw [he] at h
  exact h

/-- The explicit calibration needed at a running thermal radius. -/
lemma calibrated_radius_source {βstart β p : ℝ} (hβ : 0<β) (hb : β≤βstart) :
    4*p^2≤(4*βstart)*(p/Real.sqrt β)^2 := by
  rw [div_pow,Real.sq_sqrt hβ.le,←mul_div_assoc]
  apply (le_div_iff₀ hβ).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg p)]

/-- At s=4*beta_start and theta=p/sqrt(beta), beta<=beta_start,
the displayed scale premise is paid by `calibrated_radius_source`.
The resulting exponent has no depth factor and no prior-dependent constant. -/
theorem joint_bad_kernel_thermal_pattern_le (n : ℕ) {s θ p : ℝ}
    (hs : 0≤s) (hθ : 0≤θ) (hp : 32≤p^2) (hscale : 4*p^2≤s*θ^2)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀U,0<W U) (S : Finset (Link 4 n)) :
    (jointLaw n s W).real {v | ∀l∈S,(1/2:ℝ)≤‖mean v.2 l‖ ∧ θ≤kernelChord v.1 v.2 l}≤
      Real.exp (-(p^2/4)*S.card) := by
  apply (joint_bad_kernel_pattern_le n hs hθ W hW S).trans
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg S.card)
  nlinarith only [hp,hscale]

end Mettapedia.QuantumTheory.YangMills.WilsonAveragedSmallLarge
