import Mettapedia.QuantumTheory.YangMills.CenteredInteriorDraw
import Mettapedia.QuantumTheory.YangMills.CenteredExteriorForest
import Mettapedia.QuantumTheory.YangMills.CenteredCellIntegral
import Mettapedia.QuantumTheory.YangMills.CenteredWilsonPeak

/-!
# Product Haar coordinates on the exterior forest

Only links with both endpoints outside the deleted cube participate.
Every surviving anchor is fixed, including in the unrestricted
exterior integral. Gauge fixing leaves one independent Haar coordinate
for each unselected exterior edge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior.Cube

open CenteredConnectors CenteredWords
open SU2WilsonBlockPilot (SU2)
open Mettapedia.ProbabilityTheory
open CellGauge (tip)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k R : ℕ} {o : Box (dilate k n)}

def index (k R : ℕ) {n : Axis → ℕ} (o x : Box (dilate k n)) : Option (Mobile k R o) :=
  if h : x ∉ box R o ∧ ¬ retained k R o x then some ⟨x,h⟩ else none

omit [∀ i, NeZero (n i)] in
theorem index_mobile (x : Mobile k R o) : index k R o x.val = some x := by
  simp only [index,dite_eq_left x.property]

omit [∀ i, NeZero (n i)] in
theorem index_iff {x : Box (dilate k n)} {y : Mobile k R o} :
    index k R o x = some y ↔ x = y.val := by
  refine ⟨?_,fun h => h.symm ▸ index_mobile y⟩
  unfold index
  split
  · intro h; exact congrArg (fun w : Mobile k R o => w.val) (Option.some.inj h)
  · simp

omit [∀ i, NeZero (n i)] in
theorem index_anchor {u : Box n} (hu : u ∉ box R (parent k n o)) :
    index k R o (anchor k n u) = none := by
  unfold index
  exact dite_eq_right fun h => h.2 ⟨u,hu,rfl⟩

def ends (k R : ℕ) {n : Axis → ℕ} [∀ i, NeZero (n i)] (o : Box (dilate k n)) :
    GaugeIntegration.Ends ↥(links R o) (Mobile k R o) :=
  ⟨fun l => index k R o l.val.1,fun l => index k R o (tip l.val)⟩

namespace Attachment

variable (A : Attachment k R o) (r : Box n → Rank)

abbrev Free := {l : ↥(links R o) // l ∉ Set.range (A.selected r)}

def chart : GaugeIntegration.Forest (ends k R o) (A.Free r) where
  edge := (Equiv.sumCongr (Equiv.ofInjective _ (A.selected_injective r)) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range (A.selected r)))
  rank x := A.rank x.val
  up x := index k R o (A.arrow r x).next
  lower := by
    intro x y he
    rw [← index_iff.mp he]
    exact (A.arrow r x).lower
  sides := by
    intro x
    let a := A.arrow r x
    change (index k R o a.edge.val.1 = some x ∧ index k R o (tip a.edge.val) = index k R o a.next) ∨
      (index k R o a.edge.val.1 = index k R o a.next ∧ index k R o (tip a.edge.val) = some x)
    rcases a.sides with ⟨h,h'⟩|⟨h,h'⟩
    · exact Or.inl ⟨index_iff.mpr h,by rw [h']⟩
    · exact Or.inr ⟨by rw [h],index_iff.mpr h'⟩

theorem count :
    Fintype.card (Mobile k R o) + Fintype.card (A.Free r) = #(links R o) := by
  simpa only [Fintype.card_sum,Fintype.card_coe] using Fintype.card_congr (A.chart r).edge


def extend (R : ℕ) {n : Axis → ℕ} [∀ i, NeZero (n i)] (z : Box n)
    (x : ↥(links R z) → SU2) : Config n :=
  fun l => if h : l ∈ links R z then x ⟨l,h⟩ else 1

omit A r in
theorem extend_eq {z : Box n} (x : ↥(links R z) → SU2) (l : ↥(links R z)) :
    extend R z x l.val = x l := by simp only [extend,dite_eq_left l.property]

omit A r in
theorem continuous_extend (z : Box n) : Continuous (extend R z) := by
  apply continuous_pi
  intro l
  unfold extend
  split
  · exact continuous_apply _
  · exact continuous_const

def sectionMap (y : A.Free r → SU2) : Config (dilate k n) :=
  extend R o ((A.chart r).fix y)

theorem section_forest (y : A.Free r → SU2) :
    Forest R (depth k R) k o (A.sectionMap r y) := by
  refine A.forest r fun x => ?_
  rw [sectionMap,extend_eq]
  exact (A.chart r).fix_marked y x

attribute [local instance] instIsInvInvariantSubtypeMatrixFinOfNatNatComplexMemSubmonoidSU2Volume

omit A r in
theorem projection (R : ℕ) (z : Box n) :
    MeasurePreserving (fun U : Config n => fun l : ↥(links R z) => U l.val) volume volume := by
  rw [volume_pi,volume_pi]
  exact ConditionalMoments.measurePreserving_pi_restrict
    (fun _ : Box n × Axis => (volume : Measure SU2)) (links R z)

omit A r in
theorem integral_extend (R : ℕ) (z : Box n) (F : Config n → ℝ) (hc : Measurable F)
    (hl : ∀ U V, Agree (region R z) U V → F U = F V) :
    (∫ U, F U) = ∫ x, F (extend R z x) := by
  have hp := projection R z
  have he := integral_map_of_stronglyMeasurable (μ := volume) hp.measurable
    (hc.comp (continuous_extend (R := R) z).measurable).stronglyMeasurable
  rw [hp.map_eq] at he
  refine Eq.trans ?_ he.symm
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun U => hl U _ fun l ht => ?_
  have h : l ∈ links R z := mem_kept.mpr ht
  simp only [extend,dite_eq_left h]

omit A r in
theorem agree_act (f : Mobile k R o → SU2) (U : ↥(links R o) → SU2) :
    Agree (region R o) (extend R o ((ends k R o).act f U))
      (gauge (unit _) (fun x => GaugeIntegration.site f (index k R o x)) (extend R o U)) := by
  intro l ht
  have hm : l ∈ links R o := mem_kept.mpr ht
  simp only [extend,dite_eq_left hm,CenteredWords.gauge,GaugeIntegration.Ends.act,ends,tip]

theorem integral_fixed (F : Config (dilate k n) → ℝ) (hc : Measurable F)
    (hl : ∀ U V, Agree (region R o) U V → F U = F V)
    (hi : ∀ (g : Box (dilate k n) → SU2),
      (∀ u, u ∉ box R (parent k n o) → g (anchor k n u) = 1) →
      ∀ U, F (gauge (unit _) g U) = F U) :
    (∫ U, F U) = ∫ y, F (A.sectionMap r y) := by
  rw [integral_extend R o F hc hl]
  refine CellGauge.integral_forest (A.chart r) (F ∘ extend R o)
    (hc.comp (continuous_extend o).measurable) ?_
  intro f U
  let g (x) := GaugeIntegration.site f (index k R o x)
  refine Eq.trans ?_ (hi g (fun u hu => by unfold g; rw [index_anchor hu]; rfl) (extend R o U))
  exact hl _ _ (agree_act f U)

open WilsonPinnedIntegral (pin pinMap)
open SU2WilsonAveragedKernel (rho frame frame_apply)

omit A r in
theorem mass_gauge (P : Set (Box n)) (W : C(Config n,ℝ))
    (hw : ∀ g U, W (gauge (unit n) g U) = W U) (g : Box n → SU2) (V : Config n) :
    Exterior.mass P W (gauge (unit n) g V) = Exterior.mass P W V := by
  rw [mass_apply,mass_apply]
  exact pin_integral_gauge P W W.continuous.measurable g (hw g) V

/-- Only the exterior gauges are fixed. Every interior link is still integrated
against group Haar, even when the mark has a hard cutoff in that link. -/
theorem integral_all (F : Config (dilate k n) → ℝ) (hm : Measurable F) (hf : Integrable F)
    (hi : ∀ (g : Box (dilate k n) → SU2),
      (∀ u, u ∉ box R (parent k n o) → g (anchor k n u) = 1) →
      ∀ U, F (gauge (unit _) g U) = F U) :
    (∫ U, F U) = ∫ y, ∫ X, F (pin (links R o) (A.sectionMap r y) X) := by
  let L := links R o
  let J (U : Config (dilate k n)) := ∫ X, F (pin L U X)
  have hp : MeasurePreserving
      (fun p : Config (dilate k n) × Config (dilate k n) => pin L p.1 p.2)
      (volume.prod volume) volume := WilsonPinnedIntegral.measurePreserving_pin volume L
  have he : (∫ U, F U) = ∫ U, J U := by
    have hh := integral_map_of_stronglyMeasurable (μ := volume.prod volume) hp.measurable hm.stronglyMeasurable
    rw [hp.map_eq] at hh
    exact hh.trans (integral_prod _ (hp.integrable_comp_of_integrable hf))
  have hj : Measurable J :=
    (hm.comp hp.measurable).stronglyMeasurable.integral_prod_right'.measurable
  rw [he]
  refine A.integral_fixed r J hj ?_ ?_
  · intro U V huv
    have hpin (X) : pin L U X = pin L V X := by
      funext l
      by_cases hl : l ∈ L
      · simp only [pin,ite_eq_left hl,huv l (mem_kept.mp hl)]
      simp only [pin,ite_eq_right hl]
    simp only [J,hpin]
  · intro g hg U
    exact pin_integral_gauge (region R o) F hm g (hi g hg) U

omit A r in
theorem restricted_gauge (s : Box n × Axis → ℝ) (g : Box (dilate k n) → SU2)
    (hg : ∀ u, u ∉ box R (parent k n o) → g (anchor k n u) = 1)
    (v : Config n) (U : Config (dilate k n)) :
    restricted k n s (links R (parent k n o)) (v,gauge (unit _) g U) =
      restricted k n s (links R (parent k n o)) (v,U) := by
  refine prod_congr rfl fun l hl => ?_
  have h := mem_links.mp hl
  change rho (s l) ((rectangle k n).center (gauge (unit _) g U) l) (v l) =
    rho (s l) ((rectangle k n).center U l) (v l)
  have he : (rectangle k n).center (gauge (unit _) g U) l =
      frame (g (anchor k n l.1)) (g (anchor k n (l.1 + unit n l.2)))
        ((rectangle k n).center U l) :=
    (rectangle k n).center_gauge g U l
  rw [he,hg _ h.1,hg _ h.2,frame_apply,inv_one,SU2WilsonCoordinates.quaternion_one,one_mul,mul_one]

/-- The mark may depend on the exteriors on both sides. Precisions
on removed output links do not occur in the resulting integral. -/
theorem update_fixed (s : Box n × Axis → ℝ) (W : C(Config (dilate k n),ℝ))
    (hw : ∀ g U, W (gauge (unit _) g U) = W U)
    (F : C(Pair k n,ℝ)) (hl : Exterior.Local (region R o) (region R (parent k n o)) F)
    (hf : ∀ (g : Box (dilate k n) → SU2),
      (∀ u, u ∉ box R (parent k n o) → g (anchor k n u) = 1) →
      ∀ v U, F (v,gauge (unit _) g U) = F (v,U)) (v : Config n) :
    Exterior.mass (region R (parent k n o)) (update s F W) v =
      ∫ y, Exterior.mass (region R o) W (A.sectionMap r y) * F (v,A.sectionMap r y) *
        restricted k n s (links R (parent k n o)) (v,A.sectionMap r y) := by
  rw [exterior_law (region_map k R o) (t := s) (fun _ _ => rfl) W hl]
  refine A.integral_fixed r (fun U => Exterior.mass (region R o) W U * F (v,U) *
    restricted k n s (links R (parent k n o)) (v,U)) (by fun_prop) ?_ ?_
  · intro U U' hu
    have hh := restrict_local (region_map k R o) s v v U U' (fun _ _ => rfl) hu
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (mass_local _ W hu) (hl v v U U' (fun _ _ => rfl) hu)) hh
  · intro g hg U
    rw [mass_gauge _ W hw,hf g hg,restricted_gauge s g hg]

/-- The incoming density can already be the result of an arbitrary
finite schedule of normalized Wilson integrations. -/
theorem evolve_fixed (β s : ℝ) (a : Schedule) (v : Config n) :
    Exterior.mass (region R (parent k n o)) (evolve β n ((k,s)::a)) v =
      ∫ y, Exterior.mass (region R o) (evolve β (dilate k n) a) (A.sectionMap r y) *
        restricted k n (fun _ => s) (links R (parent k n o)) (v,A.sectionMap r y) := by
  have he := A.update_fixed r (fun _ => s) (evolve β (dilate k n) a)
    (evolve_gauge β _ a) 1 (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) v
  rw [update_one] at he
  rw [evolve]
  simpa only [ContinuousMap.one_apply,mul_one] using he

/-- The joint law at a prescribed output exterior, with an arbitrary
integrable simultaneous gauge invariant mark. The exterior factor stays
outside the normalized forward draw of all interior coordinates. -/
theorem joint (s : Box n × Axis → ℝ) (v : Config n) (G : Pair k n → ℝ)
    (hg : Measurable G)
    (hi : ∀ (g : Box (dilate k n) → SU2),
      (∀ u, u ∉ box R (parent k n o) → g (anchor k n u) = 1) →
      ∀ V U, G (gauge (unit n) (g ∘ anchor k n) V, gauge (unit _) g U) = G (V,U))
    (hf : Integrable (fun p : Pair k n =>
      let q := (pin (links R (parent k n o)) v p.1,p.2)
      restricted k n s univ q * G q) (volume.prod volume)) :
    (∫ V, ∫ U, restricted k n s univ (pin (links R (parent k n o)) v V,U) *
      G (pin (links R (parent k n o)) v V,U)) =
    ∫ y, restricted k n s (links R (parent k n o)) (v,A.sectionMap r y) *
      ∫ X, let U := pin (links R o) (A.sectionMap r y) X
           (draw k s (region R (parent k n o)) v).pull (fun V => G (V,U)) U := by
  let P := region R (parent k n o)
  let L := links R (parent k n o)
  let q (p : Pair k n) := (pin L v p.1,p.2)
  let H (p : Pair k n) := restricted k n s univ (q p) * G (q p)
  have hc : Continuous q :=
    ((pinMap _).continuous.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd
  have hm : Measurable H :=
    (((restricted k n s univ).continuous.measurable).mul hg).comp hc.measurable
  let J (U : Config (dilate k n)) := ∫ V, H (V,U)
  have hj : Measurable J := hm.stronglyMeasurable.integral_prod_left'.measurable
  have hinv (g : Box (dilate k n) → SU2)
      (ha : ∀ u, u ∉ box R (parent k n o) → g (anchor k n u) = 1)
      (U : Config (dilate k n)) : J (gauge (unit _) g U) = J U := by
    let a := g ∘ anchor k n
    have hh : ∀ u ∉ P, a u = 1 := ha
    have ht := gauge_preserving a
    have hm' : Measurable (fun V => H (V,gauge (unit _) g U)) :=
      hm.comp (measurable_id.prodMk measurable_const)
    have he := integral_map_of_stronglyMeasurable (μ := volume) ht.measurable hm'.stronglyMeasurable
    rw [ht.map_eq] at he
    refine he.trans (integral_congr_ae (Filter.Eventually.of_forall fun V => ?_))
    change restricted k n s univ (pin (Exterior.kept P) v (gauge (unit n) a V),gauge (unit _) g U) *
      G (pin (Exterior.kept P) v (gauge (unit n) a V),gauge (unit _) g U) = _
    rw [gauge_out hh, gauge_restricted s univ g, hi g ha]
    rfl
  change (∫ V, ∫ U, H (V,U)) = _
  have hh : Integrable H (volume.prod volume) := hf
  rw [integral_integral_swap hh]
  refine (A.integral_all r J hj hh.integral_prod_right hinv).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  let U := pin (links R o) (A.sectionMap r y) X
  have he : restricted k n s L (v,U) = restricted k n s L (v,A.sectionMap r y) :=
    restrict_local (region_map k R o) s _ _ _ _ (fun _ _ => rfl)
      (pin_agree (region R o) _ _)
  change J U = _ * (draw k s P v).pull (fun V => G (V,U)) U
  rw [BoundaryPropagation.Draw.pull, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  change restricted k n s univ (pin L v V,U) * G (pin L v V,U) = _
  rw [pin_factor, he, mul_assoc]
  rfl

open CenteredTileBound.Exchange (linkNoise)
open CellGauge (turn turn_deriv driftOn kineticOn)
open SU2WilsonCoordinates (Vector expChart_zero quaternion_mul norm_quaternion norm_imaginary)

/-- The fields in the marginal integral satisfy the hypotheses of
the nonlinear bound, with the displayed noise on surviving links. -/
theorem prepend {m : ℕ} {V : Config n} {N H Q : ℝ} (hs : Size k R (depth k R) n)
    (h : History k R (depth k R) m (parent k n o) V N H Q) (y : A.Free r → SU2) :
    History k R (depth k R) (m+1) o (A.sectionMap r y)
      (linkNoise (A.sectionMap r y) V (links R (parent k n o)) + N)
      H (mass R o (A.sectionMap r y) + Q) :=
  History.step hs (A.section_forest r y) h

/-- All assignments on unselected exterior links are allowed. -/
theorem rotate {m : ℕ} {V : ℝ → Config n} {N Q : ℝ} (hs : Size k R (depth k R) n)
    (h : Variation k R (depth k R) m (parent k n o) V N Q)
    (u : Box (dilate k n) × Axis → Vector) (hu : ∀ x, u (A.selected r x).val = 0) :
    Variation k R (depth k R) (m+1) o (turn 1 u)
      (driftOn (links R (parent k n o)) (turn 1 u) V + N)
      ((∑ l ∈ links R o, ‖u l‖^2) + Q) := by
  have he : kineticOn (links R o) (turn 1 u) = ∑ l ∈ links R o, ‖u l‖^2 := by
    simp only [kineticOn,(turn_deriv _ _ _).deriv,norm_mul,norm_imaginary,norm_quaternion,mul_one]
  rw [← he]
  refine .step hs (fun t => A.forest r ?_) (fun l => (turn_deriv _ _ l).differentiableAt) ?_ h
  · intro x
    simp [CellGauge.turn,hu x,expChart_zero]
  · intro l _
    simp [CellGauge.turn,expChart_zero]

end Attachment

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior.Cube
