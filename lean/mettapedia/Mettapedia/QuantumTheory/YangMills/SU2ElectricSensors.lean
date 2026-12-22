import Mettapedia.QuantumTheory.YangMills.SU2ElectricSquare

/-!
# Spatial sensors for an electric square estimate

Allocate a nonnegative weight to each anchor at a given link and a
second weight to each space-time link of a given anchor. A product
bound for the squared operator norms then permits overlapping sensors.
Spatial frames may be read from a fixed set of spectator links.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2RectangularTrace
open SU2Poisson

variable {X : Type} [Fintype X] {T : ℕ} [NeZero T]
    {ι : Type*} [Fintype ι]

abbrev ArrayMap (T : ℕ) (X : Type) (ι : Type*) :=
  ZMod T → Row X → X × Fin 3 → ι → ℍ →ₗ[ℝ] SU2WilsonCoordinates.Vector

def sensors (A : ArrayMap T X ι) : Sensors T X ι := fun i x =>
  LinearMap.pi fun l => ∑ j, (A i x l j).comp (LinearMap.proj j)

omit [Fintype X] [NeZero T] in
theorem sensors_apply (A : ArrayMap T X ι) (i : ZMod T) (x : Row X) (v : ι → ℍ)
    (l : X × Fin 3) : sensors A i x v l = ∑ j, A i x l j (v j) := by
  simp only [sensors,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]

private theorem mixed {V : Type*} [NormedAddCommGroup V] {f : ι → V}
    {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ha' : ∑ i, a i ≤ 1) (h : ∀ i, ‖f i‖^2 ≤ a i * b i) :
    ‖∑ i, f i‖^2 ≤ ∑ i, b i := by
  have hh (i : ι) : ‖f i‖ ≤ Real.sqrt (a i) * Real.sqrt (b i) := by
    rw [← Real.sqrt_mul (ha i),← Real.sqrt_sq (norm_nonneg (f i))]
    exact Real.sqrt_le_sqrt (h i)
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (a i)) (fun i => Real.sqrt (b i))
  simp only [Real.sq_sqrt (ha _),Real.sq_sqrt (hb _)] at hc
  exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
    (sum_le_sum fun i _ => hh i)) 2).trans (hc.trans (mul_le_of_le_one_left
      (sum_nonneg fun i _ => hb i) ha'))

theorem synthesis_of_weights {A : ArrayMap T X ι} (a b : ZMod T → X × Fin 3 → ι → ℝ)
    (ha : ∀ i l j, 0 ≤ a i l j) (hb : ∀ i l j, 0 ≤ b i l j)
    (ha' : ∀ i l, ∑ j, a i l j ≤ 1)
    (hb' : ∀ j, ∑ i, ∑ k, ∑ x, b i (x,k) j ≤ 1)
    (h : ∀ i x l j u, ‖A i x l j u‖^2 ≤ a i l j * b i l j * ‖u‖^2) :
    Synthesis (sensors A) := by
  intro U v d hd
  have hh (i l) :
      ‖sensors A i (U i) (v i) l‖^2 ≤ ∑ j, b i l j * d j ^ 2 := by
    rw [sensors_apply]
    apply mixed (ha i l) (fun j => mul_nonneg (hb i l j) (sq_nonneg _)) (ha' i l)
    intro j
    rw [← mul_assoc]
    exact (h i _ l j _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hd i j) _)
        (mul_nonneg (ha i l j) (hb i l j)))
  refine (sum_le_sum fun i _ => sum_le_sum fun k _ => sum_le_sum fun x _ => hh i (x,k)).trans ?_
  conv_lhs =>
    enter [2,i,2,k]
    rw [sum_comm]
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  simp only [← sum_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (hb' j)

variable {A : ArrayMap T X ι} {D : ZMod T → Frames (Row X) (Times X) ι}

omit [NeZero T] [Fintype X] in
theorem measurable_sensors
    (hm : ∀ i l j, Measurable (fun p : Row X × ℍ => A i p.1 l j p.2)) (i) :
    Measurable (fun p : Row X × (ι → ℍ) => sensors A i p.1 p.2) := by
  refine measurable_pi_lambda _ fun l => ?_
  simp only [sensors_apply]
  exact Finset.measurable_sum _ fun j _ =>
    (hm i l j).comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))

variable [AddCommGroup X] (e : Fin 3 → X) {β : ℝ}

/-- The two time slices and the entire collection of temporal links
are available to a frame. Only spatial links outside the spectator
sets are excluded from its input. -/
theorem spectator_square (hT : Even T) (hβ : 0 < β)
    (hD : ∀ i, FrameMeasurable (D i))
    (hm : ∀ i l j, Measurable (fun p : Row X × ℍ => A i p.1 l j p.2))
    (S : ZMod T → Set (X × Fin 3))
    (hz : ∀ i x l, l ∈ S i → ∀ j, A i x l j = 0)
    (hs : ∀ i x y, Set.EqOn x y (S i) → A i x = A i y)
    (hd : ∀ i x y x' y' g, Set.EqOn x x' (S i) → Set.EqOn y y' (S (i+1)) →
      D i x y g = D i x' y' g)
    (a b : ZMod T → X × Fin 3 → ι → ℝ)
    (ha : ∀ i l j, 0 ≤ a i l j) (hb : ∀ i l j, 0 ≤ b i l j)
    (ha' : ∀ i l, ∑ j, a i l j ≤ 1)
    (hb' : ∀ j, ∑ i, ∑ k, ∑ x, b i (x,k) j ≤ 1)
    (h : ∀ i x l j u, ‖A i x l j u‖^2 ≤ a i l j * b i l j * ‖u‖^2) :
    let F := fun w => weight e β w * Real.exp (β / 352 * energy (reading e D (sensors A) w))
    Integrable F volume ∧
      (∫ w, F w) ≤ 64 ^ Fintype.card ι * integral e T β := by
  classical
  have he (i x v l) (hl : l ∈ S i) :
      sensors A i x v l = 0 := by simp [sensors_apply,hz i x l hl]
  refine electric_square e hT hβ hD (measurable_sensors hm)
    (fun i l => if l ∈ S i then 0 else 1) ?_ ?_ (synthesis_of_weights a b ha hb ha' hb' h)
  · intro i l x y v hu
    by_cases hl : l ∈ S i
    · rw [he i x v l hl,he i y v l hl]
    · have hxy : Set.EqOn x y (S i) := fun j hj => hu j (by simp [hl,hj])
      rw [sensors_apply,sensors_apply,hs i x y hxy]
  · intro i x y g v u
    refine hd _ _ _ _ _ _ ?_ ?_
    · intro l hl
      simp only [Pi.mul_apply,rotate,he i x v l hl,SU2WilsonCoordinates.expChart_zero,one_mul]
    · intro l hl
      simp only [Pi.mul_apply,Pi.inv_apply,rotate,he (i+1) y u l hl,
        SU2WilsonCoordinates.expChart_zero,inv_one,one_mul]

end Mettapedia.QuantumTheory.YangMills.SU2RectangularTrace
