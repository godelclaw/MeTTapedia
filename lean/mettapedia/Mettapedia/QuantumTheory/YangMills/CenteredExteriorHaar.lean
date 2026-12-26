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
theorem integral_extend (R : ℕ) (z : Box n) (F : Config n → ℝ) (hc : Continuous F)
    (hl : ∀ U V, Agree (region R z) U V → F U = F V) :
    (∫ U, F U) = ∫ x, F (extend R z x) := by
  have hp := projection R z
  have he := integral_map_of_stronglyMeasurable (μ := volume) hp.measurable
    (hc.comp (continuous_extend (R := R) z)).stronglyMeasurable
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

theorem integral_fixed (F : Config (dilate k n) → ℝ) (hc : Continuous F)
    (hl : ∀ U V, Agree (region R o) U V → F U = F V)
    (hi : ∀ (g : Box (dilate k n) → SU2),
      (∀ u, u ∉ box R (parent k n o) → g (anchor k n u) = 1) →
      ∀ U, F (gauge (unit _) g U) = F U) :
    (∫ U, F U) = ∫ y, F (A.sectionMap r y) := by
  rw [integral_extend R o F hc hl]
  refine CellGauge.integral_forest (A.chart r) (F ∘ extend R o)
    (hc.comp (continuous_extend o)) ?_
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
  let T (U : Config n) := gauge (unit n) g U
  have ht : MeasurePreserving T volume volume :=
    measurePreserving_pi (fun _ => (volume : Measure SU2)) (fun _ => volume)
      (fun l => (measurePreserving_mul_right volume _).comp (measurePreserving_mul_left volume _))
  have hc : Continuous (pin (Exterior.kept P) (T V) : Config n → Config n) :=
    (pinMap _).continuous.comp (continuous_const.prodMk continuous_id)
  have he := integral_map_of_stronglyMeasurable (μ := volume) ht.measurable
    (W.continuous.comp hc).stronglyMeasurable
  rw [ht.map_eq] at he
  rw [mass_apply,mass_apply]
  refine he.trans (integral_congr_ae (Filter.Eventually.of_forall fun U => ?_))
  have hp : pin (Exterior.kept P) (T V) (T U) = T (pin (Exterior.kept P) V U) := by
    funext l
    by_cases h : touches P l <;> simp [pin,h,T,CenteredWords.gauge]
  change W (pin _ (T V) (T U)) = _
  rw [hp]
  exact hw g _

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
