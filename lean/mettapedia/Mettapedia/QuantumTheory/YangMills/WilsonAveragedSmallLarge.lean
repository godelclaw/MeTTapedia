import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedFiniteEnergy

/-!
# Local small/large-field implications for the actual averaged Wilson block

One coarse plaquette is controlled by four tiled fine plaquettes, the
local coherence neighborhoods of its four links, and the actual kernel
mismatches. All constants precede volume and both fields. The local
implication is deterministic. Kernel-type patterns also have an actual
normalized joint tail under every positive fine prior. Coherent-curvature
tails, connected activity bounds and their multiscale transport remain
separate obligations.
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
