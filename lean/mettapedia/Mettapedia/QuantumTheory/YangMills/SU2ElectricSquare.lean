import Mettapedia.QuantumTheory.YangMills.SU2TransportedElectric
import Mettapedia.QuantumTheory.YangMills.SU2AngularGaussian

/-!
# Exponential squares of transported Wilson observations

The directions are integrated out. The quadratic source is the squared
norm of the coefficients of the observed linear form on the initial
quaternion space, summed over all anchors. No angular variable is left
in the Wilson observable.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2RectangularTrace
open CompactTransferGap.IntegralKernel (History)
open SU2Poisson

variable {X : Type} [Fintype X] [AddCommGroup X] (e : Fin 3 → X)
    {T : ℕ} [NeZero T] {ι : Type*} [Fintype ι] {β : ℝ}
    {D : ZMod T → Frames (Row X) (Times X) ι} {Q : Sensors T X ι}

omit [Fintype ι] in
private theorem linear_frames {Y G : Type*} [MeasureSpace Y] [MeasureSpace G]
    {D' : ZMod T → Frames Y G ι} (hD : ∀ t, FrameMeasurable (D' t))
    (L : History T Y G → ZMod T → Signal ι)
    (hL : ∀ t, Measurable (fun p : History T Y G × (ι → ℍ) => L p.1 t p.2)) :
    Measurable (fun p : History T Y G × (ι → ℍ) =>
      ∑ i : ZMod T, L p.1 i (shift (flow (framesAt D' p.1) i.val) p.2)) := by
  apply Finset.measurable_sum
  intro i _
  let f (p : History T Y G × (ι → ℍ)) := shift (flow (framesAt D' p.1) i.val) p.2
  have hm : Measurable f :=
    measurable_pi_lambda _ fun j => (measurable_flow hD i.val j).comp
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  exact (hL i).comp (measurable_fst.prodMk hm)

omit [Fintype ι] in
theorem measurable_reading (hD : ∀ i, FrameMeasurable (D i))
    (hQ : ∀ i, Measurable (fun p : Row X × (ι → ℍ) => Q i p.1 p.2)) :
    Measurable (fun p : Paths T X × (ι → ℍ) => reading e D Q p.1 p.2) := by
  simpa only [reading,LinearMap.sum_apply,insertion,one_smul,LinearMap.comp_apply] using
    linear_frames hD (insertion e 1 Q) (measurable_insertion e hQ)

theorem measurable_weight : Measurable (weight (T := T) e β) := by
  have hm : Measurable (fun p : (Row X × Row X) × Times X => edge e β p.1.1 p.1.2 p.2) :=
    (show Continuous (fun p : (Row X × Row X) × Times X => edge e β p.1.1 p.1.2 p.2) by
      unfold edge surface crossing; fun_prop).measurable
  have he : weight (T := T) e β = physical (edge e β) (fun _ => false) :=
    funext fun w => density_split e β w.1 w.2
  rw [he]
  exact measurable_physical hm _

def rescale (Q : Sensors T X ι) (d : ι → ℝ) : Sensors T X ι :=
  fun i x => (Q i x).comp (scales d)

omit [Fintype ι] in
theorem reading_rescale (d : ι → ℝ) (w : Paths T X) (u : ι → ℍ) :
    reading e D (rescale Q d) w u = reading e D Q w (scales d u) := by
  simp only [reading,LinearMap.sum_apply,LinearMap.comp_apply,rescale]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : scales d (shift (flow (framesAt D w) i.val) u) =
      shift (flow (framesAt D w) i.val) (scales d u) := by
    funext j
    simp only [shift_apply,scales_apply,map_smul]
  rw [he]

/-- The sensor bound is tested on independent input vectors at
different times with a common bound for each anchor. -/
def Synthesis (Q : Sensors T X ι) : Prop :=
  ∀ (U : ZMod T → Row X) (v : ZMod T → ι → ℍ) (d : ι → ℝ),
    (∀ i j, ‖v i j‖ ≤ d j) → ∑ i, expense (Q i (U i) (v i)) ≤ ∑ j, d j ^ 2

/-- Uniform in the spatial volume, the time period and the choice of
measurable frames. The observation pairs against the sum of incoming
and outgoing imaginary plaquettes. -/
theorem electric_square (hT : Even T) (hβ : 0 < β)
    (hD : ∀ i, FrameMeasurable (D i))
    (hQ : ∀ i, Measurable (fun p : Row X × (ι → ℍ) => Q i p.1 p.2))
    (a : ZMod T → X × Fin 3 → ℕ)
    (ha : ∀ t i x y v, (∀ j, a t j < a t i → x j = y j) → Q t x v i = Q t y v i)
    (hd : ∀ i x y g v u,
      D i (rotate (Q i x v) * x) ((rotate (Q (i+1) y u))⁻¹ * y) g = D i x y g)
    (hu : Synthesis Q) :
    let F := fun w => weight e β w * Real.exp (β / 352 * energy (reading e D Q w))
    Integrable F volume ∧
      (∫ w, F w) ≤ 64 ^ Fintype.card ι * integral e T β := by
  have he (x : ι → ℍ) :
      let F := fun w => weight e β w * test (reading e D Q w) (fun i => ‖x i‖)
      Integrable F volume ∧ (∫ w, F w) ≤ Real.exp (44 / β * square x) *
        (integral e T β * 16^Fintype.card ι) := by
    let d (i : ι) := ‖x i‖
    have hm (i) : Measurable (fun p : Row X × (ι → ℍ) => rescale Q d i p.1 p.2) :=
      (hQ i).comp (measurable_fst.prodMk
        ((scales d).continuous_of_finiteDimensional.measurable.comp measurable_snd))
    have hh (U : ZMod T → Row X) (v : ZMod T → Directions ι) :
        ∑ i, expense (rescale Q d i (U i) (point (v i))) ≤ square x := by
      exact hu U (fun i => scales d (point (v i))) d (by
        intro i j
        simp only [scales_apply,norm_smul,Real.norm_eq_abs,d,abs_norm,point,
          SU2WilsonCoordinates.norm_quaternion,mul_one,le_refl])
    have ht := reading_bound e hT hβ hD hm a (fun i j x y v h => ha _ _ _ _ (scales d v) h)
      (fun i x y g v u => hd i x y g (scales d v) (scales d u)) hh
    simp only [reading_rescale,show 44 * square x / β = 44 / β * square x by ring] at ht
    exact ht
  have hx := square_bound (a := 88 / β) (b := 44 / β) (by positivity)
    (by gcongr; norm_num) (measurable_weight e) (fun _ => (Real.exp_pos _).le)
    (measurable_reading e hD hQ) he
  have hc : ((88/β) / (88/β - 44/β)) ^ 2 = 4 := by field_simp; norm_num
  have hi (w : Paths T X) :
      energy (reading e D Q w) / (4 * (88 / β)) = β / 352 * energy (reading e D Q w) := by
    field_simp
    ring
  simp only [hc,hi] at hx
  refine ⟨hx.1,hx.2.trans_eq ?_⟩
  rw [mul_comm (integral _ _ _),← mul_assoc,← mul_pow]
  norm_num

end Mettapedia.QuantumTheory.YangMills.SU2RectangularTrace
