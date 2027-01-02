import Mettapedia.Analysis.PositiveExponential
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedKernel

/-!
# Discrete mixture for an actual SU(2) block draw

Within a measurable cell on the sphere the normalized output distribution
is a positive mixture of fixed polynomial tilts of restricted Haar measure.
The label law carries the incoming quaternion center, including its
length. The conditional link density given the label is independent of
that center. The alphabet and bounds do not depend on the input lattice.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonCellMixture

open Mettapedia.Analysis.PositiveExponential
open SU2WilsonAveragedKernel SU2WilsonCoordinates SU2WilsonBlockPilot

abbrev Label := Tag (Fin 4)

private def coord (p : ℍ) : Fin 4 → ℝ := ![p.re, p.imI, p.imJ, p.imK]

private theorem coord_bound (p : ℍ) (i : Fin 4) : |coord p i| ≤ ‖p‖ := by
  have he := Quaternion.normSq_eq_norm_mul_self p
  rw [Quaternion.normSq_def'] at he
  have h : coord p i ^ 2 ≤ ‖p‖ * ‖p‖ := by
    fin_cases i <;> simp [coord] <;> nlinarith [sq_nonneg p.re, sq_nonneg p.imI,
      sq_nonneg p.imJ, sq_nonneg p.imK]
  nlinarith [norm_nonneg p, sq_abs (coord p i)]

/-- A single cell with a specified representative. -/
structure Cell where
  region : Set SU2
  center : SU2
  width : ℝ
  pos : 0 < width
  near : ∀ v ∈ region, ‖quaternion v - quaternion center‖ ≤ width
  measurable : MeasurableSet region
  mass : 0 < volume.real region

namespace Cell

variable (C : Cell) {q : ℍ} {s : ℝ}

def displacement (v : SU2) (i : Fin 4) : ℝ :=
  coord (quaternion v - quaternion C.center) i / C.width

def component (q : ℍ) (i : Fin 4) : ℝ := coord q i / 2

theorem displacement_bound {v : SU2} (hv : v ∈ C.region) (i : Fin 4) :
    |C.displacement v i| ≤ 1 := by
  rw [displacement, abs_div, abs_of_pos C.pos, div_le_iff₀ C.pos, one_mul]
  exact (coord_bound _ _).trans (C.near v hv)

theorem component_bound (hq : ‖q‖ ≤ 1) (i : Fin 4) : |component q i| ≤ 1 := by
  rw [component, abs_div]
  norm_num
  linarith [coord_bound q i]

theorem pairing_diff (v : SU2) (s : ℝ) (q : ℍ) :
    2 * s * C.width * (∑ i, component q i * C.displacement v i) =
      s * pairing v q - s * pairing C.center q := by
  have hp := C.pos.ne'
  simp [component, displacement, coord, Fin.sum_univ_four, pairing_eq_re]
  field_simp
  ring

def shape (a : Label) : SU2 → ℝ :=
  C.region.indicator (fun v ↦ feature (C.displacement v) a)

def size (a : Label) := ∫ v : SU2, C.shape a v

theorem shape_integrable (a : Label) : Integrable (C.shape a) := by
  have hd (i : Fin 4) : Continuous (fun v ↦ C.displacement v i) := by
    fin_cases i <;> simp [displacement, coord] <;> apply Continuous.div_const <;>
      refine Continuous.sub ?_ continuous_const
    · exact Quaternion.continuous_re.comp continuous_quaternion
    · exact Quaternion.continuous_imI.comp continuous_quaternion
    · exact Quaternion.continuous_imJ.comp continuous_quaternion
    · exact Quaternion.continuous_imK.comp continuous_quaternion
  have hc : Continuous (fun v ↦ feature (C.displacement v) a) := by
    unfold feature
    split
    · exact continuous_const
    · have hp : Continuous (fun v ↦ ∏ i, C.displacement v (a.2.1 i)) :=
        continuous_finsetProd Finset.univ fun i _ ↦ hd (a.2.1 i)
      exact continuous_const.add ((hp.const_mul (if a.2.2 then 1 else -1)).div_const 2)
  exact (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator
    C.measurable

theorem size_pos (a : Label) : 0 < C.size a := by
  have h : 0 < ∫ v : SU2, C.region.indicator (fun _ ↦ (1/2 : ℝ)) v := by
    rw [integral_indicator C.measurable, setIntegral_const, smul_eq_mul]
    exact mul_pos C.mass (by norm_num)
  refine h.trans_le (integral_mono ((integrable_const _).indicator C.measurable)
    (C.shape_integrable a) ?_)
  intro v
  by_cases hv : v ∈ C.region
  · simpa [shape, hv] using (feature_bounds (C.displacement_bound hv) a).1
  · simp [shape, hv]

def density (a : Label) (v : SU2) := C.shape a v / C.size a

theorem integral_density (a : Label) : (∫ v, C.density a v) = 1 := by
  simp only [density, integral_div]
  exact div_self (C.size_pos a).ne'

theorem density_nonneg (a : Label) (v : SU2) : 0 ≤ C.density a v := by
  apply div_nonneg _ (C.size_pos a).le
  by_cases hv : v ∈ C.region
  · simp only [shape, Set.indicator_of_mem hv]
    exact le_trans (by norm_num) (feature_bounds (C.displacement_bound hv) a).1
  · simp [shape, hv]

/-- Joint probability mass of this cell and label, without conditioning
on landing in the cell. -/
def probability (s : ℝ) (q : ℍ) (a : Label) :=
  rho s q C.center * price (2*s*C.width) a * feature (component q) a * C.size a

private theorem scale (hs : 0 ≤ s) (hw : s * C.width ≤ 1/80) :
    0 ≤ 2*s*C.width ∧ 2*s*C.width * Fintype.card (Fin 4) ≤ 1/10 := by
  have hp := C.pos
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  constructor
  · positivity
  · linarith

theorem probability_nonneg (hs : 0 ≤ s) (hw : s * C.width ≤ 1/80) (hq : ‖q‖ ≤ 1)
    (a : Label) : 0 ≤ C.probability s q a := by
  obtain ⟨hl,hu⟩ := C.scale hs hw
  exact mul_nonneg (mul_nonneg (mul_nonneg (rho_pos s q _).le (price_nonneg hl hu a))
    (le_trans (by norm_num) (feature_bounds (component_bound hq) a).1)) (C.size_pos a).le

private theorem in_region {v : SU2} (hv : v ∈ C.region) (a : Label) :
    C.probability s q a * C.density a v =
      rho s q C.center * term (2*s*C.width) (component q) (C.displacement v) a := by
  simp only [probability, density, shape, Set.indicator_of_mem hv, term]
  have hp := (C.size_pos a).ne'
  field_simp

theorem mixture (hs : 0 ≤ s) (hw : s * C.width ≤ 1/80) (hq : ‖q‖ ≤ 1) (v : SU2) :
    HasSum (fun a ↦ C.probability s q a * C.density a v)
      (C.region.indicator (rho s q) v) := by
  by_cases hv : v ∈ C.region
  · obtain ⟨hl,hu⟩ := C.scale hs hw
    have hh := (expansion hl hu (component_bound hq) (C.displacement_bound hv)).mul_left
      (rho s q C.center)
    simp_rw [C.in_region hv, Set.indicator_of_mem hv]
    rw [C.pairing_diff] at hh
    have he : rho s q C.center * Real.exp (s * pairing v q - s * pairing C.center q) =
        rho s q v := by
      simp only [rho, weight, ContinuousMap.coe_mk, div_mul_eq_mul_div, ← Real.exp_add]
      ring_nf
    rwa [he] at hh
  · simp [density, shape, hv]

theorem mixture_bound (hs : 0 ≤ s) (hw : s * C.width ≤ 1/80)
    (hq : ‖q‖ ≤ 1) (a : Label) (v : SU2) :
    ‖C.probability s q a * C.density a v‖ ≤
      (rho s q C.center * (9/4)) * price (2*s*C.width) a := by
  obtain ⟨hl,hu⟩ := C.scale hs hw
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (C.probability_nonneg hs hw hq a) (C.density_nonneg a v))]
  by_cases hv : v ∈ C.region
  · rw [C.in_region hv, mul_assoc (rho s q C.center) (9/4)]
    exact mul_le_mul_of_nonneg_left (by
      linarith only [(term_bounds hl hu (component_bound hq)
        (C.displacement_bound hv) a).2]) (rho_pos s q _).le
  · simp only [density, shape, Set.indicator_of_notMem hv, zero_div, mul_zero]
    exact mul_nonneg (mul_nonneg (rho_pos s q _).le (by norm_num)) (price_nonneg hl hu a)

theorem mass_sum (hs : 0 ≤ s) (hw : s * C.width ≤ 1/80) (hq : ‖q‖ ≤ 1) :
    HasSum (C.probability s q) (∫ v in C.region, rho s q v) := by
  obtain ⟨hl,hu⟩ := C.scale hs hw
  have hh := ((normalized hl hu).mul_left (rho s q C.center * (9/4))).summable
  have hm (a : Label) : Integrable (fun v ↦ C.probability s q a * C.density a v) :=
    ((C.shape_integrable a).div_const _).const_mul _
  have he := hasSum_integral_of_dominated_convergence (μ := volume)
    (F := fun a v ↦ C.probability s q a * C.density a v)
    (fun a _ ↦ rho s q C.center * (9/4) * price (2*s*C.width) a)
    (fun a ↦ (hm a).aestronglyMeasurable)
    (fun a ↦ Filter.Eventually.of_forall (C.mixture_bound hs hw hq a))
    (Filter.Eventually.of_forall fun _ ↦ hh) (integrable_const _)
    (Filter.Eventually.of_forall (C.mixture hs hw hq))
  simpa only [integral_const_mul, integral_density, mul_one, integral_indicator C.measurable] using he

end Cell

/-- A finite measurable partition at the prescribed resolution. -/
structure Grid (I : Type*) where
  cell : I → Cell
  index : SU2 → I
  mem : ∀ i v, v ∈ (cell i).region ↔ i = index v

namespace Grid

variable {I : Type*} [Fintype I] (G : Grid I) {q : ℍ} {s : ℝ}

private theorem combine (f : I × Label → ℝ) (hf : ∀ a, 0 ≤ f a) (g : I → ℝ)
    (hg : ∀ i, HasSum (fun a ↦ f (i,a)) (g i)) : HasSum f (∑ i, g i) := by
  have hh (i : I) := (hg i).tsum_eq
  have he := (summable_prod_of_nonneg (f := f) hf).mpr
    ⟨fun i ↦ (hg i).summable, (hasSum_fintype _).summable⟩
  rw [he.hasSum_iff, he.tsum_prod, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ hh i

private theorem pieces (f : SU2 → ℝ) (v : SU2) :
    ∑ i, (G.cell i).region.indicator f v = f v := by
  rw [Finset.sum_eq_single (G.index v)]
  · rw [Set.indicator_of_mem ((G.mem _ v).mpr rfl)]
  · exact fun i _ hi ↦ Set.indicator_of_notMem (fun hv ↦ hi ((G.mem i v).mp hv)) _
  · simp

def law (s : ℝ) (q : ℍ) (a : I × Label) := (G.cell a.1).probability s q a.2

theorem normalized (hs : 0 ≤ s) (hw : ∀ i, s * (G.cell i).width ≤ 1/80)
    (hq : ‖q‖ ≤ 1) : HasSum (G.law s q) 1 := by
  have he := combine (G.law s q) (fun a ↦ (G.cell a.1).probability_nonneg hs (hw _) hq _)
    (fun i ↦ ∫ v in (G.cell i).region, rho s q v)
    (fun i ↦ (G.cell i).mass_sum hs (hw i) hq)
  have hc : Continuous (rho s q) :=
    (weight s q).continuous.div_const _
  have hi := hc.integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.of_compactSpace _)
  have hm := integral_finsetSum (μ := volume) Finset.univ
    (f := fun i ↦ (G.cell i).region.indicator (rho s q))
    (fun i _ ↦ hi.indicator (G.cell i).measurable)
  simp_rw [G.pieces, integral_rho, integral_indicator (G.cell _).measurable] at hm
  rwa [← hm] at he

/-- At every output the full normalized Haar density is recovered.
The same emission densities work for all centers in the unit ball. -/
theorem reconstruction (hs : 0 ≤ s) (hw : ∀ i, s * (G.cell i).width ≤ 1/80)
    (hq : ‖q‖ ≤ 1) (v : SU2) :
    HasSum (fun a : I × Label ↦ G.law s q a * (G.cell a.1).density a.2 v)
      (rho s q v) := by
  rw [← G.pieces (rho s q) v]
  exact combine _ (fun a ↦ mul_nonneg ((G.cell a.1).probability_nonneg hs (hw _) hq _)
    ((G.cell a.1).density_nonneg _ _)) _ (fun i ↦ (G.cell i).mixture hs (hw i) hq v)

/-- Finite Voronoi partitions at every positive resolution. Choose the
first closest site to break ties. Each piece contains an open neighborhood
of its site, so its Haar probability is strictly positive. -/
theorem exists_width {h : ℝ} (hh : 0 < h) :
    ∃ n : ℕ, ∃ P : Grid (Fin n), ∀ i, (P.cell i).width = h := by
  classical
  let U (u : SU2) := {v | ‖quaternion v - quaternion u‖ < h}
  have ho (u : SU2) : IsOpen (U u) :=
    isOpen_lt (continuous_quaternion.sub continuous_const).norm continuous_const
  have hc : Set.univ ⊆ ⋃ u, U u := by
    intro v _
    exact Set.mem_iUnion.mpr ⟨v, by simpa [U]⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U ho hc
  let n := Fintype.card ↥t
  let e : ↥t ≃ Fin n := Fintype.equivFin _
  let site (i : Fin n) : SU2 := (e.symm i).val
  let d (i : Fin n) (v : SU2) := ‖quaternion v - quaternion (site i)‖
  have hd (i : Fin n) : Continuous (d i) :=
    (continuous_quaternion.sub continuous_const).norm
  have cover (v : SU2) : ∃ i, d i v < h := by
    obtain ⟨u,hu,hv⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ v))
    refine ⟨e ⟨u,hu⟩, ?_⟩
    simpa [d,site] using (show ‖quaternion v - quaternion u‖ < h from hv)
  let B (i : Fin n) := ⋂ j, {v | d i v ≤ d j v}
  have hm (i : Fin n) : MeasurableSet (B i) :=
    MeasurableSet.iInter fun j ↦ measurableSet_le (hd i).measurable (hd j).measurable
  let closest (v : SU2) := Finset.univ.filter fun i ↦ v ∈ B i
  have eq (i : Fin n) (v : SU2) : i ∈ closest v ↔ ∀ j, d i v ≤ d j v := by
    simp [closest, B]
  have hn (v : SU2) : (closest v).Nonempty := by
    obtain ⟨i,_⟩ := cover v
    obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image (fun k ↦ d k v) ⟨i, Finset.mem_univ i⟩
    exact ⟨j, (eq j v).mpr fun k ↦ hj k (Finset.mem_univ k)⟩
  let pick (v : SU2) := (closest v).min' (hn v)
  have pick_mem (v : SU2) := (closest v).min'_mem (hn v)
  let piece (i : Fin n) := {v | i = pick v}
  have piece_meas (i : Fin n) : MeasurableSet (piece i) := by
    have ep : piece i = B i ∩ ⋂ j, ⋂ (_ : j < i), (B j)ᶜ := by
      ext v
      simp only [piece, Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
      constructor
      · rintro rfl
        refine ⟨(Finset.mem_filter.mp (pick_mem v)).2, fun j hj hb ↦ ?_⟩
        exact (not_le_of_gt hj) ((closest v).min'_le j (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,hb⟩))
      · rintro ⟨hi,hj⟩
        exact le_antisymm (le_of_not_gt fun hlt ↦
          hj _ hlt (Finset.mem_filter.mp (pick_mem v)).2)
          ((closest v).min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
    rw [ep]
    exact (hm i).inter (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      (hm j).compl)
  have near (i : Fin n) (v : SU2) (hv : v ∈ piece i) : d i v ≤ h := by
    obtain ⟨j,hj⟩ := cover v
    rw [show i = pick v from hv]
    exact ((eq _ _).mp (pick_mem v) j).trans hj.le
  have pos (i : Fin n) : 0 < volume.real (piece i) := by
    let W := ⋂ j, ⋂ (_ : j ≠ i), {v | d i v < d j v}
    have wo : IsOpen W := isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_lt (hd i) (hd j)
    have we : W.Nonempty := by
      refine ⟨site i, Set.mem_iInter.mpr fun j ↦ Set.mem_iInter.mpr fun hj ↦ ?_⟩
      have hne : quaternion (site i) ≠ quaternion (site j) := fun he ↦
        hj (e.symm.injective (Subtype.ext (quaternion_injective he.symm)))
      change d i (site i) < d j (site i)
      simpa [d] using norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have wi : W ⊆ piece i := by
      intro v hv
      change i = pick v
      by_contra hi
      have hl : d i v < d (pick v) v :=
        Set.mem_iInter.mp (Set.mem_iInter.mp hv (pick v)) (Ne.symm hi)
      exact (not_le_of_gt hl) ((eq _ _).mp (pick_mem v) i)
    exact lt_of_lt_of_le (ENNReal.toReal_pos (wo.measure_pos volume we).ne' (by finiteness))
      (measureReal_mono wi)
  exact ⟨n, ⟨(fun i ↦ ⟨piece i, site i, h, hh, near i, piece_meas i, pos i⟩),
    pick, fun _ _ ↦ Iff.rfl⟩, fun _ ↦ rfl⟩

end Grid

end Mettapedia.QuantumTheory.YangMills.SU2WilsonCellMixture
