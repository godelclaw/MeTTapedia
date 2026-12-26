import Mettapedia.QuantumTheory.YangMills.CenteredCellTree
import Mettapedia.QuantumTheory.YangMills.CenteredCellPrecision

/-!
# Gauge sections for generated centered Wilson densities

Use the cell forest in the last integration of any finite schedule.
The anchor gauges are fixed, so the retained field is unchanged.
Both the integral and the pointwise coercivity estimate are expressed
in the same free coordinates.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge

open CenteredConnectors CenteredWords
open SU2WilsonBlockPilot (SU2)
open Mettapedia.ProbabilityTheory.GaugeIntegration

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k : ℕ}

attribute [local instance] instIsInvInvariantSubtypeMatrixFinOfNatNatComplexMemSubmonoidSU2Volume

/-- Product probability Haar for the unfixed links of any forest.
Measurable marks include hard cutoffs and flag lists.
Both full cell trees and sections with deleted vertices use this formula. -/
theorem integral_forest {E I J : Type} [Fintype E] [Fintype I] [Fintype J] {D : Ends E I}
    (T : Forest D J) (F : (E → SU2) → ℝ) (hc : Measurable F)
    (hi : ∀ g U, F (D.act g U) = F U) :
    (∫ U, F U) = ∫ y, F (T.fix y) := by
  let μ : Measure (I → SU2) := volume
  let ν : Measure (J → SU2) := volume
  have ha : MeasurePreserving
      (fun p : (I → SU2) × (J → SU2) =>
        D.act p.1 (T.fix p.2)) (μ.prod ν) volume := by
    unfold μ ν
    rw [volume_pi,volume_pi,volume_pi]
    exact T.chart volume
  have hb := measurePreserving_snd (μ := μ) (ν := ν)
  have he := integral_map_of_stronglyMeasurable (μ := μ.prod ν) ha.measurable hc.stronglyMeasurable
  have hf := integral_map_of_stronglyMeasurable (μ := μ.prod ν) hb.measurable
    (hc.stronglyMeasurable.comp_measurable (T.measurable_fix (G := SU2)))
  rw [ha.map_eq] at he
  rw [hb.map_eq] at hf
  refine he.trans (Eq.trans ?_ hf.symm)
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  exact hi p.1 (T.fix p.2)

theorem integral_fixed (k : ℕ) (r : Box n → Rank)
    (F : Field (Box (dilate k n)) SU2 → ℝ) (hc : Measurable F)
    (hi : ∀ (g : Box (dilate k n) → SU2), (∀ x, g (anchor k n x) = 1) →
      ∀ U, F (gauge (unit _) g U) = F U) :
    (∫ U, F U) = ∫ y, F ((forest k r).fix y) := by
  refine integral_forest (forest k r) F hc fun g U => ?_
  exact hi (fun y => site g (index k r y)) (fun x => by rw [index_anchor]; rfl) U

theorem evolve_fixed (k : ℕ) (r : Box n → Rank) (β s : ℝ) (a : Schedule)
    (V : Field (Box n) SU2) :
    evolve β n ((k,s)::a) V = ∫ y, evolve β (dilate k n) a ((forest k r).fix y) *
      (rectangle k n).density s (V,(forest k r).fix y) := by
  refine integral_fixed k r (fun U => evolve β (dilate k n) a U *
    (rectangle k n).density s (V,U)) (by fun_prop) ?_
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


/-- The actual input integration can therefore be parametrized by
histories in the successive forest sections, for arbitrary earlier
precision schedules. -/
theorem prepend {r : Box n → Rank} {m : ℕ} {V R : Field (Box n) SU2}
    {S : Mask n} {N D : ℝ} (h : Bundle k m V R S N D) (y : Free k r → SU2) :
    Bundle k (m+1) ((forest k r).fix y) (copy k R) (liftMask k S)
      (CenteredTileBound.Exchange.linkNoise ((forest k r).fix y) V Finset.univ + N)
      (mass ((forest k r).fix y) (copy k R) + D) :=
  Bundle.step (rooted_fix k r y) h

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge
