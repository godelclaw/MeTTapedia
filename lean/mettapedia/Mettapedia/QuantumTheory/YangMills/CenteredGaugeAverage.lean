import Mettapedia.QuantumTheory.YangMills.CenteredInteriorDraw
import Mettapedia.QuantumTheory.YangMills.CenteredCellEnergy
import Mettapedia.QuantumTheory.YangMills.SU2CenteredEvolution

/-!
# Gauge averaging without choosing a coordinate order

At each non-anchor site use the quaternion mean of all ordered
connectors from the anchor. A density of a site frame relative to
this mean integrates to one on the orbit. The insertions may have
different widths or be identically one in some cells. They leave
every pinned integral of an invariant mark unchanged.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped Classical Quaternion ENNReal

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.GaugeAverage

open CenteredConnectors CenteredWords CenteredTileBound CellGauge
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (quaternion)
open SU2WilsonAveragedKernel
open V14HypercubicFDCensus (Hypercubic4)
open Exterior (Config gauge_preserving)

structure Profile where
  kernel : C(ℍ × SU2, ℝ)
  nonneg : ∀ p, 0 ≤ kernel p
  one : ∀ q, (∫ v, kernel (q,v)) = 1
  rotate : ∀ a b v q, kernel (frame a b q,a*v*b⁻¹) = kernel (q,v)

def radial (s : ℝ) : Profile where
  kernel := ⟨fun p => rho s p.1 p.2,
    by
      have h : Continuous (fun p : ℍ × SU2 => ((s, p.1), p.2)) :=
        (continuous_const.prodMk continuous_fst).prodMk continuous_snd
      have hr := continuous_rho.comp h
      exact hr⟩
  nonneg _ := (rho_pos s _ _).le
  one := integral_rho s
  rotate := rho_frame s

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k : ℕ}

def center (k : ℕ) {n : Axis → ℕ} [∀ i, NeZero (n i)] (U : Config (dilate k n))
    (y : Box (dilate k n)) : ℍ :=
  let p := splitCell k n y
  (Fintype.card Rank : ℝ)⁻¹ • ∑ r : Rank, quaternion
    (run (unit _) U (anchor k n p.1) (connector (p.2.val,r)))

@[fun_prop] theorem continuous_center (y : Box (dilate k n)) :
    Continuous (fun U : Config (dilate k n) => center (n := n) k U y) := by
  unfold center
  fun_prop

theorem center_gauge (g : Box (dilate k n) → SU2) (U : Config (dilate k n))
    (y : Box (dilate k n)) :
    center (n := n) k (gauge (unit _) g U) y =
      frame (g (anchor k n (splitCell k n y).1)) (g y) (center (n := n) k U y) := by
  obtain ⟨⟨x,⟨z,hz⟩⟩,rfl⟩ := (point_bij (n := n) k).surjective y
  simp only [center,split_point x hz,run_gauge,connector_point,map_smul,map_sum,frame_quaternion]

def roots (k : ℕ) (n : Axis → ℕ) :=
  Set.range (anchor k n)

def hold (k : ℕ) (n : Axis → ℕ) (g : Box (dilate k n) → SU2) (y : Box (dilate k n)) : SU2 :=
  if y ∈ roots k n then 1 else g y

omit [∀ i, NeZero (n i)] in
@[simp] theorem hold_anchor (g : Box (dilate k n) → SU2) (x : Box n) :
    hold k n g (anchor k n x) = 1 := ite_eq_left ⟨x,rfl⟩

abbrev Rules (k : ℕ) (n : Axis → ℕ) := Box (dilate k n) → Profile

variable (q : Rules k n)

def siteWeight (U : Config (dilate k n)) (y : Box (dilate k n)) (v : SU2) : ℝ :=
  if y ∈ roots k n then 1 else (q y).kernel (center (n := n) k U y, v)

def weight (U : Config (dilate k n)) : ℝ := ∏ y, siteWeight (k := k) (n := n) q U y 1

theorem continuous_weight : Continuous (weight (k := k) (n := n) q) := by
  refine continuous_finsetProd _ fun y _ => ?_
  unfold siteWeight
  split
  · exact continuous_const
  · exact (q y).kernel.continuous.comp ((continuous_center y).prodMk continuous_const)

theorem weight_nonneg (U : Config (dilate k n)) : 0 ≤ weight (k := k) (n := n) q U := by
  refine prod_nonneg fun y _ => ?_
  unfold siteWeight
  split
  · exact zero_le_one
  · exact (q y).nonneg _

theorem orbit_weight (U : Config (dilate k n)) (g : Box (dilate k n) → SU2) :
    weight (k := k) (n := n) q (gauge (unit _) (hold k n g) U) =
      ∏ y, siteWeight (k := k) (n := n) q U y (g y) := by
  refine prod_congr rfl fun y _ => ?_
  unfold siteWeight
  split
  · rfl
  · next hy =>
    rw [center_gauge,hold_anchor,show hold k n g y = g y from ite_eq_right hy]
    simpa only [one_mul,mul_inv_cancel] using
      (q y).rotate 1 (g y) (g y) (center (n := n) k U y)

theorem orbit (U : Config (dilate k n)) :
    (∫ g, weight (k := k) (n := n) q (gauge (unit _) (hold k n g) U)) = 1 := by
  simp_rw [orbit_weight]
  rw [volume_pi,integral_fintype_prod_eq_prod (μ := fun _ => (volume : Measure SU2))]
  refine prod_eq_one fun y _ => ?_
  by_cases hy : y ∈ roots k n
  · simp [siteWeight,hy]
  · simpa only [siteWeight,ite_eq_right hy] using (q y).one (center (n := n) k U y)


omit [∀ i, NeZero (n i)] in
theorem continuous_hold : Continuous (hold k n) := by
  refine continuous_pi fun y => ?_
  unfold hold
  by_cases hy : y ∈ roots k n
  · simp only [ite_eq_left hy]; exact continuous_const
  · simp only [ite_eq_right hy]; exact continuous_apply _

theorem integrable {F : Config (dilate k n) → ℝ} (hf : Integrable F) :
    Integrable fun U => weight (n := n) (k := k) q U * F U := by
  have hc := continuous_weight (k := k) (n := n) q
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact hf.bdd_mul hc.aestronglyMeasurable (ae_of_all _ fun U => hC U (Set.mem_univ _))

/-- The mark may include a sector predicate. In particular the profile
can be chosen separately on each invariant sector. -/
theorem insert {F : Config (dilate k n) → ℝ} (hm : Measurable F) (hf : Integrable F)
    (hi : ∀ g : Box (dilate k n) → SU2, (∀ x, g (anchor k n x) = 1) →
      ∀ U, F (gauge (unit _) g U) = F U) :
    (∫ U, weight (n := n) (k := k) q U * F U) = ∫ U, F U := by
  let G := Box (dilate k n) → SU2
  let Y := Config (dilate k n)
  let W := weight (n := n) (k := k) q
  let act (g : G) (U : Y) := gauge (unit _) (hold k n g) U
  have hc : Continuous (Function.uncurry act) := by
    have hh := continuous_hold (k := k) (n := n)
    unfold Function.uncurry act CenteredWords.gauge
    fun_prop
  have hw : Continuous W := continuous_weight q
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  have hb : Integrable (Function.uncurry fun (g : G) (U : Y) => W (act g U) * F U)
      ((volume : Measure G).prod volume) :=
    (hf.comp_snd _).bdd_mul (hw.comp hc).aestronglyMeasurable
      (ae_of_all _ fun p => hC (act p.1 p.2) (Set.mem_univ _))
  have hs (g : G) : (∫ U, W (act g U) * F U) = ∫ U, W U * F U := by
    have hh := gauge_preserving (hold k n g)
    have he := integral_map_of_stronglyMeasurable (μ := volume) hh.measurable
      (hw.measurable.mul hm).stronglyMeasurable
    rw [hh.map_eq] at he
    refine Eq.trans ?_ he.symm
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    exact congrArg (W (act g U) * ·) (hi _ (hold_anchor g) U).symm
  have he := integral_integral_swap hb
  simp_rw [hs, integral_mul_const, show ∀ U, (∫ g, W (act g U)) = 1 from orbit q, one_mul] at he
  simpa only [integral_const,probReal_univ,one_smul] using he

theorem evolve_insert (β s : ℝ) (a : Schedule) (V : Config n) :
    (∫ U, weight (n := n) (k := k) q U *
      (evolve β (dilate k n) a U * (rectangle k n).density s (V,U))) =
      evolve β n ((k,s)::a) V := by
  have hc : Continuous (fun U => evolve β (dilate k n) a U *
      (rectangle k n).density s (V,U)) := by fun_prop
  refine insert q hc.measurable (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
  intro g hg U
  have he : gauge (unit n) (g ∘ (rectangle k n).anchor) V = V := by
    funext l
    change g (anchor k n l.1) * V l * (g (anchor k n (l.1 + unit n l.2)))⁻¹ = _
    simp [hg]
  have h := (rectangle k n).density_gauge s g U V
  change (rectangle k n).density s
    (gauge (unit n) (g ∘ (rectangle k n).anchor) V, gauge (unit _) g U) = _ at h
  rw [he] at h
  rw [evolve_gauge,h]

variable {m : Axis → ℕ} [∀ i, NeZero (m i)] {h : Hypercubic4}
    {T : Box n ≃ Box m} {S : Box (dilate k n) ≃ Box (dilate k m)}

theorem center_pull (hs : Respects h (unit _) (unit _) S)
    (ha : ∀ x, S (anchor k n x) = anchor k m (T x))
    (U : Config (dilate k m)) (y : Box (dilate k n)) :
    center (n := n) k (pull h (unit _) S U) y = center (n := m) k U (S y) := by
  obtain ⟨⟨x,⟨z,hz⟩⟩,rfl⟩ := (point_bij (n := n) k).surjective y
  let p : Choice := (z,Equiv.refl _)
  have he := hs.length (anchor k n x) (connector p)
  rw [connector_point,ha,connector_map,connector_point] at he
  have hh : (move h p).1 ∈ tile k :=
    (mem_product.mp ((mem_paths h k p).mp (mem_product.mpr ⟨hz,mem_univ _⟩))).1
  change S (point k n x z) = point k m (T x) (move h p).1 at he
  simp only [center,he,split_point _ hz,split_point _ hh,hs.run_map,ha,connector_map]
  apply congrArg (_ • ·)
  let e : Rank ≃ Rank :=
    ⟨fun r => h.perm.symm.trans r,fun r => h.perm.trans r,
      fun r => by ext; simp, fun r => by ext; simp⟩
  exact Fintype.sum_equiv e _ _ fun r => rfl

theorem weight_pull (q' : Rules k m) (hs : Respects h (unit _) (unit _) S)
    (ha : ∀ x, S (anchor k n x) = anchor k m (T x)) (hq : ∀ y, q y = q' (S y))
    (U : Config (dilate k m)) :
    weight (n := n) (k := k) q (pull h (unit _) S U) = weight (n := m) (k := k) q' U := by
  refine Fintype.prod_equiv S _ _ fun y => ?_
  have hr : S y ∈ roots k m ↔ y ∈ roots k n := by
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨x,rfl⟩ := T.surjective z
      exact ⟨x,S.injective ((ha x).trans hz)⟩
    · rintro ⟨x,rfl⟩
      exact ⟨T x,(ha x).symm⟩
  simp only [siteWeight,hr,hq,center_pull hs ha]

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.GaugeAverage
