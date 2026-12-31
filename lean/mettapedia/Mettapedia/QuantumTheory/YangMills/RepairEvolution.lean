import Mettapedia.QuantumTheory.YangMills.RepairMixture

/-!
# Wilson evolution with intermittent local repairs

The last integration is listed first. At any entry the order, signed axes
and activation patterns are integrated out together inside the kernel.
Observable transport acts on the original fine field. Neither the incoming
Wilson density nor its marks are evaluated on a filled field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Evolution

open CenteredConnectors CenteredWords SU2CenteredBlock WilsonKernelTransport
open SU2WilsonBlockPilot (SU2)
open V14HypercubicFDCensus (Hypercubic4)
open Mettapedia.GSLT.Ultrainfinite

abbrev Config (n : Axis → ℕ) := Field (Box n) SU2

inductive Prediction where
  | ordinary
  | repair (T : Test) (m R : ℕ) (inside : R < m) (apart : 2*m ≤ T.outer)

structure Layer where
  k : ℕ
  s : ℝ
  prediction : Prediction

variable (n : Axis → ℕ) [∀ i, NeZero (n i)]

def transition (a : Layer) :
    Kernel (X := Config (dilate a.k n)) (volume : Measure (Config n)) :=
  match a.prediction with
  | .ordinary => (SU2CenteredBlock.rectangle a.k n).kernel a.s
  | .repair T m R _ _ => T.mixedKernel m R (SU2CenteredBlock.rectangle a.k n) a.s

theorem gauge_transition (a : Layer) (g : Box (dilate a.k n) → SU2)
    (U : Config (dilate a.k n)) (V : Config n) :
    (transition n a).density
      (CenteredWords.gauge (unit n) (g ∘ anchor a.k n) V,
       CenteredWords.gauge (unit _) g U) = (transition n a).density (V,U) := by
  rcases a with ⟨k,s,_|⟨T,m,R,hi,ha⟩⟩
  · exact (SU2CenteredBlock.rectangle k n).density_gauge s g U V
  · exact T.mixture_gauge m R (SU2CenteredBlock.rectangle k n) s hi rfl g U V

theorem pull_transition (a : Layer) (h : Hypercubic4)
    (l : Axis → ℕ) [∀ i, NeZero (l i)] (he : ∀ i, n i = l (h.perm i))
    (z : Box l) (U : Config (dilate a.k l)) (V : Config l) :
    (transition n a).density
      (pull h (unit l) (motion h he z) V,
       pull h (unit _) (motion h (fine_periods h he a.k) (anchor a.k l z)) U) =
         (transition l a).density (V,U) := by
  rcases a with ⟨k,s,_|⟨T,m,R,hi,ha⟩⟩
  · exact (SU2CenteredBlock.rectangle k n).density_pull (SU2CenteredBlock.rectangle k l) rfl s h
      (motion h he z) _ (motion_respects h (fine_periods h he k) (anchor k l z))
      (motion_anchor h he z k) U V
  · exact T.mixture_pull m R (SU2CenteredBlock.rectangle k n) s ha (SU2CenteredBlock.rectangle k l) rfl rfl rfl
      (motion h he z) (motion_respects h (fine_periods h he k) (anchor k l z))
      (motion_anchor h he z k) U V

def plan (r : List Layer) : Schedule := r.map fun a => (a.k,a.s)

def density (β : ℝ) :
    (n : Axis → ℕ) → [∀ i, NeZero (n i)] → List Layer → C(Config n, ℝ)
  | n, _, [] => wilson (unit n) β
  | n, _, a :: r => generated volume volume (transition n a) (density β (dilate a.k n) r)

variable (β : ℝ)

theorem positive (r : List Layer) : ∀ V, 0 < density β n r V := by
  induction r generalizing n with
  | nil => exact fun _ => Real.exp_pos _
  | cons a r ih => exact generated_pos volume volume (transition n a) _ (ih _)

theorem partition (r : List Layer) :
    (∫ V, density β n r V) = ∫ U, wilson (unit (periods n (plan r))) β U := by
  induction r generalizing n with
  | nil => rfl
  | cons a r ih =>
    exact (partition_generated volume volume (transition n a)
      (density β (dilate a.k n) r)).trans (ih _)

private theorem substitute {l l' : Axis → ℕ}
    [∀ i, NeZero (l i)] [∀ i, NeZero (l' i)] (a : Layer)
    (r : List Layer) (V : Config l) (V' : Config l')
    (f : Config (dilate a.k l') → Config (dilate a.k l))
    (hf : MeasurePreserving f volume volume)
    (hw : ∀ U, density β (dilate a.k l) r (f U) = density β (dilate a.k l') r U)
    (hk : ∀ U, (transition l a).density (V,f U) = (transition l' a).density (V',U)) :
    density β l (a::r) V = density β l' (a::r) V' := by
  have hc : Continuous (fun U =>
      density β (dilate a.k l) r U * (transition l a).density (V,U)) :=
    (density β _ _).continuous.mul
      ((transition l a).density.continuous.comp (continuous_const.prodMk continuous_id))
  have hi := integral_map_of_stronglyMeasurable (μ := (volume : Measure (Config (dilate a.k l'))))
    hf.measurable hc.stronglyMeasurable
  rw [hf.map_eq] at hi
  simp_rw [hw,hk] at hi
  exact hi

theorem gauge_density (r : List Layer) (g : Box n → SU2) (V : Config n) :
    density β n r (CenteredWords.gauge (unit n) g V) = density β n r V := by
  induction r generalizing n with
  | nil => exact congrArg (fun t => Real.exp (-β * t)) (action_gauge (unit n) V g)
  | cons a r ih =>
    let f := Function.extend (anchor a.k n) g (fun _ => 1)
    have he : f ∘ anchor a.k n = g :=
      funext fun x => (anchor_inj a.k n).extend_apply g (fun _ => 1) x
    have hm : MeasurePreserving (CenteredWords.gauge (unit _) f)
        (volume : Measure (Config (dilate a.k n))) volume :=
      measurePreserving_pi (fun _ => (volume : Measure SU2)) (fun _ => volume)
        (fun _ => (measurePreserving_mul_right volume _).comp (measurePreserving_mul_left volume _))
    refine substitute β a r _ _ _ hm (ih _ f) fun U => ?_
    rw [← he,gauge_transition]

theorem pull_density (r : List Layer) (h : Hypercubic4)
    (l : Axis → ℕ) [∀ i, NeZero (l i)] (he : ∀ i, n i = l (h.perm i))
    (z : Box l) (V : Config l) :
    density β n r (pull h (unit l) (motion h he z) V) = density β l r V := by
  induction r generalizing n l with
  | nil => exact congrArg (fun t => Real.exp (-β * t)) (action_pull (motion_respects h he z) V)
  | cons a r ih =>
    exact substitute β a r _ _ _
      (preserving_pull h (unit _) (motion h (fine_periods h he a.k) (anchor a.k l z)))
      (ih _ _ (fine_periods h he a.k) (anchor a.k l z)) (fun U => pull_transition n a h l he z U V)

def plain (r : Schedule) : List Layer := r.map fun p => ⟨p.1,p.2,.ordinary⟩

theorem ordinary (r : Schedule) : density β n (plain r) = evolve β n r := by
  induction r generalizing n with
  | nil => rfl
  | cons a r ih =>
    rcases a with ⟨k,s⟩
    change (SU2CenteredBlock.rectangle k n).output s (density β (dilate k n) (plain r)) =
      (SU2CenteredBlock.rectangle k n).output s (evolve β (dilate k n) r)
    rw [ih]

/-- The state at every vertex carries the exact positive density. -/
def route (β : ℝ) : (n : Axis → ℕ) → [∀ i, NeZero (n i)] → (r : List Layer) →
    Route WilsonEliminationRoutes.Step
      (state volume (wilson (unit (periods n (plan r))) β) (fun _ => Real.exp_pos _))
      (state volume (density β n r) (positive n β r))
  | _, _, [] => .refl _
  | n, _, a :: r => (route β (dilate a.k n) r).append
      (.cons (step volume volume (transition n a) _ (positive _ β r)) (.refl _))

/-- The second term uses the transported product before subtracting
the product of the two separate predictions. -/
theorem covariance (r : List Layer) (F G : C(Config (periods n (plan r)), ℝ)) :
    WilsonBlockElimination.covariance volume (wilson (unit (periods n (plan r))) β) F G =
      WilsonBlockElimination.covariance volume (density β n r)
        (WilsonEliminationRoutes.action (route β n r) F)
        (WilsonEliminationRoutes.action (route β n r) G) +
      WilsonBlockElimination.expectation volume (density β n r)
        (WilsonEliminationRoutes.remainder (route β n r) F G) :=
  WilsonEliminationRoutes.covariance_action (route β n r) F G

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Evolution
