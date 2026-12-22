import Mettapedia.QuantumTheory.YangMills.SU2ElectricObservation
import Mettapedia.QuantumTheory.YangMills.SU2PoissonSource

/-!
# Transported linear observations under the Wilson law

The frame changes may be selected measurably using both spatial
slices and the temporal gauge links. At fixed auxiliary directions the
control on a spatial link only reads links of lower rank on its slice.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2RectangularTrace

open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates
open SU2CenteredBlock (wilson)
open CompactTransferGap.IntegralKernel (History)
open SU2Poisson

variable {X : Type} [Fintype X] {T : ℕ} [NeZero T]
    {ι : Type*} [Fintype ι]

theorem joint_rotation {V : Type*} [MeasureSpace V] [IsProbabilityMeasure (volume : Measure V)]
    (a : X × Fin 3 → ℕ) {A : Row X × V → Row X} (hm : Measurable A)
    (ha : ∀ i x y v, (∀ j, a j < a i → x j = y j) → A (x,v) i = A (y,v) i) :
    MeasurePreserving (fun p => (A p * p.1,p.2)) volume volume := by
  let f (v : V) (x : Row X) := A (x,v) * x
  have hf : Measurable (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
  have hh (v : V) : MeasurePreserving (f v) volume volume := by
    refine Mettapedia.ProbabilityTheory.measurePreserving_triangular
      (fun _ => volume) a (fun i x z => A (x,v) i * z) ?_ ?_ ?_
    · intro i
      exact (((measurable_pi_apply i).comp hm).comp
        (measurable_fst.prodMk measurable_const)).mul measurable_snd
    · intro i x y he
      rw [ha i x y v he]
    · exact fun _ _ => measurePreserving_mul_left volume _
  have hx : MeasurePreserving (fun p : V × Row X => (p.1,f p.1 p.2)) volume volume :=
    (MeasurePreserving.id (volume : Measure V)).skew_product hf (ae_of_all volume fun v => (hh v).map_eq)
  exact Measure.measurePreserving_swap.comp (hx.comp Measure.measurePreserving_swap)

abbrev Paths (T : ℕ) (X : Type) := History T (Row X) (Times X)
abbrev Sensors (T : ℕ) (X : Type) (ι : Type*) :=
  ZMod T → Row X → (ι → ℍ) →ₗ[ℝ] Velocity X

variable [AddCommGroup X] (e : Fin 3 → X) {β r B : ℝ}

def insertion (β : ℝ) (Q : Sensors T X ι) (w : Paths T X) (i : ZMod T) : Signal ι :=
  β • (observation e w.1 w.2 i).comp (Q i (w.1 i))

def displacement (Q : Sensors T X ι) (t : ZMod T) (p : Row X × Directions ι) :=
  rotate (Q t p.1 (point p.2))

def weight (β : ℝ) (w : Paths T X) :=
  wilson (frame e T) β (assemble w.1 w.2)

variable {D : ZMod T → Frames (Row X) (Times X) ι} {Q : Sensors T X ι}

omit [Fintype ι] in
theorem measurable_insertion
    (hQ : ∀ i, Measurable (fun p : Row X × (ι → ℍ) => Q i p.1 p.2)) (i : ZMod T) :
    Measurable (fun p : Paths T X × (ι → ℍ) => insertion e β Q p.1 i p.2) :=
  ((continuous_observation e i).measurable.comp
    (measurable_fst.prodMk ((hQ i).comp
      (((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).prodMk
        measurable_snd)))).const_mul β

omit [AddCommGroup X] [NeZero T] in
theorem measurable_displacement
    (hQ : ∀ i, Measurable (fun p : Row X × (ι → ℍ) => Q i p.1 p.2)) (i : ZMod T) :
    Measurable (displacement Q i) :=
  (show Continuous (rotate (X := X)) by unfold rotate; fun_prop).measurable.comp
    ((hQ i).comp (measurable_fst.prodMk (continuous_point.measurable.comp measurable_snd)))

/-- A measurable rotation and its inverse are evaluated on the same
input. Each depends only on lower ranks and the auxiliary variables.
The price is independent of the number of slices when the product
of the radii stays away from one and the summed expense stays bounded. -/
theorem transported_electric (hT : Even T) (hβ : 0 ≤ β) (hr : 0 ≤ r) (hr' : r < 1)
    (hD : ∀ i, FrameMeasurable (D i))
    (hQ : ∀ i, Measurable (fun p : Row X × (ι → ℍ) => Q i p.1 p.2))
    (a : ZMod T → X × Fin 3 → ℕ)
    (ha : ∀ t i x y v, (∀ j, a t j < a t i → x j = y j) → Q t x v i = Q t y v i)
    (hd : ∀ i x y g v u,
      D i (rotate (Q i x (point v)) * x) ((rotate (Q (i+1) y (point u)))⁻¹ * y) g =
      D i x y g)
    (hu : ∀ U : ZMod T → Row X, ∀ v : ZMod T → Directions ι,
      ∑ i, expense (Q i (U i) (point (v i))) ≤ B) :
    let F := fun w => weight e β w * ∫ z, Real.exp (observed r D (insertion e β Q) w z)
    Integrable F volume ∧
      (∫ w, F w) ≤ Real.exp (11*β*B) * (integral e T β * price ι (r^T)) := by
  intro F
  let f (i : ZMod T) (p : Row X × Directions ι) := displacement Q i p * p.1
  let g (i : ZMod T) (p : Row X × Directions ι) := (displacement Q (i+1) p)⁻¹ * p.1
  have he (t i x y v) (h : ∀ j, a t j < a t i → x j = y j) :
      displacement Q t (x,v) i = displacement Q t (y,v) i := congrArg expChart (ha t i x y _ h)
  have hf (i) : MeasurePreserving (fun p => (f i p,p.2)) volume volume :=
    joint_rotation (a i) (measurable_displacement hQ i) (he i)
  have hg (i) : MeasurePreserving (fun p => (g i p,p.2)) volume volume :=
    joint_rotation (a (i+1)) (measurable_displacement hQ (i+1)).inv
      (fun j x y v h => congrArg Inv.inv (he (i+1) j x y v h))
  have hm : Measurable (fun p : (Row X × Row X) × Times X => edge e β p.1.1 p.1.2 p.2) :=
    (show Continuous (fun p : (Row X × Row X) × Times X => edge e β p.1.1 p.1.2 p.2) by
      unfold edge surface crossing; fun_prop).measurable
  have hw (w : Paths T X) : weight e β w =
      physical (edge e β) (fun _ => false) w := density_split e β w.1 w.2
  unfold F
  simp_rw [hw]
  rw [integral_product]
  apply source hT hm (fun _ _ _ => (Real.exp_pos _).le) (edge_unit e hβ)
    (symmetric e β) hD (measurable_insertion e hQ) hr hr' f g hf hg
    (fun i x y z => hd i x.1 y.1 z x.2 y.2)
  intro w v
  rw [← hw w]
  exact linear_compare e hβ (fun i => Q i (w.1 i) (point (v i))) (hu w.1 v) w.1 w.2

def reading (D : ZMod T → Frames (Row X) (Times X) ι) (Q : Sensors T X ι)
    (w : Paths T X) : Signal ι :=
  ∑ t : ZMod T, (observation e w.1 w.2 t).comp
    ((Q t (w.1 t)).comp (shift (flow (framesAt D w) t.val)))

omit [AddCommGroup X] in
theorem expense_smul (c : ℝ) (a : Velocity X) : expense (c • a) = c^2 * expense a := by
  simp only [expense,Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Finset.mul_sum]

omit [Fintype X] [AddCommGroup X] in
private theorem choose_radius (T : ℕ) [NeZero T] :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r^T = 1/2 := by
  refine ⟨(1/2:ℝ)^((T:ℝ)⁻¹),Real.rpow_pos_of_pos (by norm_num) _,?_,
    Real.rpow_inv_natCast_pow (by norm_num) (NeZero.ne T)⟩
  have hT := Nat.pos_of_ne_zero (NeZero.ne T)
  exact Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)

/-- The coefficient of the spatially summed squared velocities does
not depend on the period, the spatial volume or the moving frames.
The angular law is product Haar on the unit quaternions. -/
theorem reading_bound (hT : Even T) (hβ : 0 < β)
    (hD : ∀ i, FrameMeasurable (D i))
    (hQ : ∀ i, Measurable (fun p : Row X × (ι → ℍ) => Q i p.1 p.2))
    (a : ZMod T → X × Fin 3 → ℕ)
    (ha : ∀ t i x y v, (∀ j, a t j < a t i → x j = y j) → Q t x v i = Q t y v i)
    (hd : ∀ i x y g v u,
      D i (rotate (Q i x v) * x) ((rotate (Q (i+1) y u))⁻¹ * y) g = D i x y g)
    (hu : ∀ U : ZMod T → Row X, ∀ v : ZMod T → Directions ι,
      ∑ i, expense (Q i (U i) (point (v i))) ≤ B) :
    let F := fun w => weight e β w * ∫ z : Directions ι, Real.exp (reading e D Q w (point z))
    Integrable F volume ∧
      (∫ w, F w) ≤ Real.exp (44*B/β) * (integral e T β * 16^Fintype.card ι) := by
  obtain ⟨u,hu₀,hu₁,huT⟩ := choose_radius T
  let c (t : ZMod T) := (β*u^t.val)⁻¹
  let P : Sensors T X ι := fun i x => c i • Q i x
  have hc (i : ZMod T) : c i ^ 2 ≤ 4/β^2 := by
    have hh : 1/2 ≤ u^i.val := huT ▸ pow_le_pow_of_le_one hu₀.le hu₁.le (ZMod.val_lt i).le
    have hl := one_div_le_one_div_of_le (show 0 < β * (1/2) by positivity)
      (mul_le_mul_of_nonneg_left hh hβ.le)
    have h : c i ≤ 2 / β := by
      rw [one_div,one_div] at hl
      refine hl.trans_eq ?_
      field_simp
    calc
      _ ≤ (2/β)^2 := by gcongr
      _ = _ := by ring
  have hb (U : ZMod T → Row X) (v : ZMod T → Directions ι) :
      ∑ i, expense (P i (U i) (point (v i))) ≤ 4 / β^2 * B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu U v) (by positivity : 0 ≤ 4 / β^2))
    simp only [P,LinearMap.smul_apply,expense_smul,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hc i) (by unfold expense; positivity)
  have he (i x v) : P i x v = Q i x (c i • v) := by simp [P]
  have hm (i) : Measurable (fun p : Row X × (ι → ℍ) => P i p.1 p.2) :=
    measurable_const.smul (hQ i)
  have hh := transported_electric e hT hβ.le hu₀.le hu₁ hD hm a
    (fun t i x y v h => by rw [he,he]; exact ha _ _ _ _ _ h)
    (fun i x y g v z => by rw [he,he]; exact hd _ _ _ _ _ _) hb
  have hw (w : Paths T X) (z : Directions ι) :
      observed u D (insertion e β P) w z = reading e D Q w (point z) := by
    rw [observed,reading,LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [insertion,P,LinearMap.smul_apply,LinearMap.comp_apply,map_smul,smul_eq_mul,c]
    field_simp
  have hprice : price ι (u^T) = 16^Fintype.card ι := by norm_num [price,huT]
  have hcost : 11 * β * (4/β^2 * B) = 44*B/β := by field_simp; ring
  simp only [hw,hprice,hcost] at hh
  exact hh

end Mettapedia.QuantumTheory.YangMills.SU2RectangularTrace
