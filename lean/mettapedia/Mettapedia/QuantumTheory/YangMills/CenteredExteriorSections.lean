import Mettapedia.QuantumTheory.YangMills.CenteredInteriorVariation
import Mettapedia.QuantumTheory.YangMills.CenteredSectionHistory

/-!
# Simultaneous exterior sections of a punctured history

At fixed final exterior, an invariant mark of an entire history can
be evaluated on the independent exterior forests of all the layers.
The interior Haar coordinates at every time are left free. Neither
positivity of the underlying field density nor regularity of cutoffs
is required for the identity on nonnegative marks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped Classical ENNReal

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior.Cube

open CenteredConnectors CenteredWords
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)
open WilsonPinnedIntegral (pin pinMap)
open CellGauge.Trees (Reference)

variable {n p : Axis → ℕ} [hn : ∀ i, NeZero (n i)] {k R : ℕ}
    {o : Box (dilate k n)} {z : Box n} {u : Box p}

theorem Attachment.lintegral_all (A : Attachment k R o) (r : Box n → Rank)
    (F : Config (dilate k n) → ℝ≥0∞) (hm : Measurable F)
    (hi : ∀ (g : Box (dilate k n) → SU2),
      (∀ a, a ∉ box R (parent k n o) → g (anchor k n a) = 1) →
      ∀ U, F (gauge (unit _) g U) = F U) :
    (∫⁻ U, F U) = ∫⁻ y, ∫⁻ X, F (pin (links R o) (A.sectionMap r y) X) := by
  let D := (A.Free r → SU2) × Config (dilate k n)
  let h (p : D) := pin (links R o) (A.sectionMap r p.1) p.2
  have hh : Measurable h := (pinMap _).continuous.measurable.comp
    (((A.continuous_section r).measurable.comp measurable_fst).prodMk measurable_snd)
  have he : volume.map F = (volume : Measure D).map (F ∘ h) := by
    ext S hs
    let L := (F ⁻¹' S).indicator (fun _ => (1 : ℝ))
    have hL : Integrable L := (integrable_const _).indicator (hm hs)
    have H := A.integral_all r L (measurable_const.indicator (hm hs)) hL
      (fun g hg U => by simp [L,Set.indicator,hi g hg])
    have ha : Integrable (L ∘ h) :=
      (integrable_const (1 : ℝ)).indicator ((hm.comp hh) hs)
    have H' : (∫ U, L U) = ∫ p : D, L (h p) :=
      H.trans (integral_prod (L ∘ h) ha).symm
    rw [Measure.map_apply hm hs, Measure.map_apply (hm.comp hh) hs]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (∫ U, L U) = (∫ p : D, (F ∘ h ⁻¹' S).indicator (fun _ => (1 : ℝ)) p) at H'
    simpa [L,integral_indicator_const _ (hm hs),integral_indicator_const _ ((hm.comp hh) hs),
      Measure.real] using H'
  refine (lintegral_map (μ := volume) measurable_id hm).symm.trans ?_
  rw [he,lintegral_map measurable_id (hm.comp hh)]
  exact lintegral_prod _ (hm.comp hh).aemeasurable

/-- Layers in order of backward substitution, with the finest box fixed.
The center at the next coarser scale is forced by the cell projection. -/
inductive Layers (R : ℕ) {p : Axis → ℕ} (u : Box p) :
    ∀ {n : Axis → ℕ}, Box n → Type
  | start : Layers R u u
  | add {n : Axis → ℕ} [∀ i, NeZero (n i)] {k : ℕ} {o : Box (dilate k n)}
      (A : Attachment k R o) (r : Box n → Rank) (s : Box n × Axis → ℝ)
      (prev : Layers R u o) : Layers R u (parent k n o)

namespace Layers

private def point : Reference where
  Space := Unit
  prob := (inferInstance : IsProbabilityMeasure (Measure.dirac (PUnit.unit : Unit)))

def earlier : ∀ {n : Axis → ℕ} {z : Box n}, Layers R u z → Reference
  | _, _, .start => point
  | _, _, @add _ _ _ n _ k _ _ _ _ a =>
    Reference.cons (Config (dilate k n)) a.earlier

def sections : ∀ {n : Axis → ℕ} {z : Box n}, Layers R u z → Reference
  | _, _, .start => point
  | _, _, @add _ _ _ n _ k o A r _ a => Reference.cons (A.Free r → SU2) a.sections

abbrev Path (a : Layers R u z) := Config n × a.earlier.Space
abbrev Record (a : Layers R u z) := a.sections.Space

/-- The restriction of a finest frame to the coarser anchors. -/
def frame : ∀ {n : Axis → ℕ} {z : Box n}, Layers R u z →
    (Box p → SU2) → (Box n → SU2)
  | _, _, .start, g => g
  | _, _, @add _ _ _ n _ k o _ _ _ a, g => a.frame g ∘ anchor k _

omit [∀ i, NeZero (n i)] in
theorem frame_onto (a : Layers R u z) : Function.Surjective a.frame := by
  induction a with
  | start => exact fun g => ⟨g,rfl⟩
  | @add n _ k o A r s a ih =>
    intro h
    obtain ⟨g,hg⟩ := ih (h ∘ parent k n)
    exact ⟨g,by funext x; simp [frame,hg,parent_anchor]⟩

def rotate : ∀ {n : Axis → ℕ} {z : Box n} (a : Layers R u z),
    (Box p → SU2) → a.earlier.Space → a.earlier.Space
  | _, _, .start, _, x => x
  | _, _, @add _ _ _ n _ k o _ _ _ a, g, x => (gauge (unit _) (a.frame g) x.1, a.rotate g x.2)

def act (a : Layers R u z) (g : Box p → SU2) (x : a.Path) : a.Path :=
  (gauge (unit _) (a.frame g) x.1, a.rotate g x.2)

omit [∀ i, NeZero (n i)] in
theorem preserving_rotate (a : Layers R u z) (g : Box p → SU2) :
    MeasurePreserving (a.rotate g) volume volume := by
  induction a with
  | start => exact MeasurePreserving.id _
  | add A r s a ih => exact (gauge_preserving (a.frame g)).prod ih

def Invariant (a : Layers R u z) (H : a.Path → ℝ≥0∞) :=
  ∀ g, (∀ v ∉ region R z, a.frame g v = 1) → ∀ x, H (a.act g x) = H x

/-- Fill each earlier exterior from its own forest section. -/
def fixEarlier : ∀ {n : Axis → ℕ} {z : Box n} (a : Layers R u z),
    a.Record → a.earlier.Space → a.earlier.Space
  | _, _, .start, _, x => x
  | _, _, @add _ _ _ n _ k o A r _ a, y, x =>
    (pinned (region R o) (A.sectionMap r y.1) x.1,a.fixEarlier y.2 x.2)

def fix (a : Layers R u z) (v : Config n) (y : a.Record) (x : a.Path) : a.Path :=
  (pinned (region R z) v x.1,a.fixEarlier y x.2)

omit [∀ i, NeZero (n i)] in
theorem measurable_fixEarlier (a : Layers R u z) :
    Measurable (Function.uncurry a.fixEarlier) := by
  induction a with
  | start => exact measurable_snd
  | @add n _ k o A r s a ih =>
    refine Measurable.prodMk ?_ (ih.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)))
    exact (pinMap _).continuous.measurable.comp
      (((A.continuous_section r).measurable.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_fst.comp measurable_snd))

theorem measurable_fix (a : Layers R u z) (v : Config n) :
    Measurable (Function.uncurry (a.fix v)) :=
  ((pinned _ v).continuous.measurable.comp (measurable_fst.comp measurable_snd)).prodMk
    (a.measurable_fixEarlier.comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

private theorem sections_step (A : Attachment k R o) (r : Box n → Rank)
    (a : Layers R u o) (G : a.Path → ℝ≥0∞) (hm : Measurable G)
    (hi : ∀ g, (∀ x ∉ region R (parent k n o), a.frame g (anchor k n x) = 1) →
      ∀ p, G (a.act g p) = G p) :
    (∫⁻ p, G p) =
      ∫⁻ y, ∫⁻ p : a.Path, G (pinned (region R o) (A.sectionMap r y) p.1,p.2) := by
  let J (U : Config (dilate k n)) := ∫⁻ t, G (U,t)
  have he (h : Box (dilate k n) → SU2)
      (hh : ∀ x ∉ box R (parent k n o), h (anchor k n x) = 1) (U) :
      J (gauge (unit _) h U) = J U := by
    obtain ⟨g,rfl⟩ := a.frame_onto h
    have H := (a.preserving_rotate g).lintegral_comp
      (hm.comp (measurable_const (a := gauge (unit _) (a.frame g) U) |>.prodMk measurable_id))
    exact H.symm.trans (lintegral_congr fun t => hi g hh (U,t))
  refine (lintegral_prod _ hm.aemeasurable).trans
    ((A.lintegral_all r J hm.lintegral_prod_right' he).trans ?_)
  refine lintegral_congr fun y => Eq.symm (lintegral_prod _ ?_)
  exact (hm.comp (((pinned (region R o) (A.sectionMap r y)).continuous.measurable.comp
    measurable_fst).prodMk measurable_snd)).aemeasurable

/-- All the exteriors may be put on their forest sections together. The
mark may couple arbitrary times, including the two ends of the group. -/
theorem simultaneous (a : Layers R u z) (v : Config n) (H : a.Path → ℝ≥0∞)
    (hm : Measurable H) (hi : a.Invariant H) :
    (∫⁻ x : a.Path, H (pinned (region R z) v x.1,x.2)) =
      ∫⁻ y : a.Record, ∫⁻ x : a.Path, H (a.fix v y x) := by
  revert hn
  induction a with
  | start =>
    intro hn
    simp only [fix, fixEarlier, lintegral_const, measure_univ, mul_one]
  | @add n _ k o A r s a ih =>
    intro hn
    let P := region R (parent k n o)
    let W (b : Config n × a.Path) := H (pinned P v b.1,b.2)
    have hw : Measurable W :=
      hm.comp (((pinned P v).continuous.measurable.comp measurable_fst).prodMk measurable_snd)
    let G (p : a.Path) := ∫⁻ V, W (V,p)
    have hg : Measurable G := hw.lintegral_prod_left'
    have hgi (g : Box _ → SU2)
        (h : ∀ x ∉ P, a.frame g (anchor k n x) = 1) (p : a.Path) :
        G (a.act g p) = G p := by
      let g' := a.frame g ∘ anchor k n
      have hh := (gauge_preserving g').lintegral_comp
        (hw.comp (measurable_id.prodMk (measurable_const (a := a.act g p))))
      refine hh.symm.trans (lintegral_congr fun V => ?_)
      change H (pin (kept P) v (gauge (unit _) g' V),a.act g p) = _
      rw [gauge_out (P := P) (g := g') h]
      exact hi g h (pinned P v V,p)
    have hGa : a.Invariant G := by
      intro g h
      refine hgi g fun x hx => h _ fun hh => hx ?_
      simpa only [parent_anchor] using region_map k R o hh
    refine (lintegral_prod_symm (μ := volume) (ν := volume) W hw.aemeasurable).trans
      ((sections_step A r a G hg hgi).trans ?_)
    let b := add A r s a
    have hmf : Measurable (fun y : b.Record => ∫⁻ x, H (b.fix v y x)) :=
      (hm.comp (b.measurable_fix v)).lintegral_prod_right'
    refine Eq.trans ?_ (lintegral_prod (μ := volume) (ν := volume) _ hmf.aemeasurable).symm
    refine lintegral_congr fun y => (ih (A.sectionMap r y) G hg hGa).trans ?_
    refine lintegral_congr fun w => Eq.symm (lintegral_prod_symm (μ := volume) (ν := volume)
      (fun x : Config n × a.Path => H (b.fix v (y,w) x)) ?_)
    exact (hm.comp ((b.measurable_fix v).comp
      (measurable_const.prodMk measurable_id))).aemeasurable

end Layers
end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior.Cube
