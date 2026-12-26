import Mettapedia.QuantumTheory.YangMills.CenteredCellTangent
import Mettapedia.QuantumTheory.YangMills.CenteredExteriorPrecision

/-!
# Exterior free precision through the identity

Freeze the retained exterior links. At every preceding layer the
variation vanishes along a forest to the surviving anchors. The
discrepancy uses the derivative of the actual centered path mean.
There is no hypothesis on the values of the deleted links.
-/

set_option autoImplicit false
noncomputable section

open Filter Finset
open scoped Classical Topology Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior

open CenteredConnectors CenteredWords CenteredTileBound
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)
open CellGauge (energy energy_nn curvature kineticOn driftOn Smooth copy center_copy two_paths)
open CenteredTileBound.Exchange (linkNoise)
open SU2WilsonCoordinates (quaternion)

variable {n : Axis → ℕ} {R D k m : ℕ} {o : Box n} {U : ℝ → Field (Box n) SU2} {N Q : ℝ}

def Trivial (R : ℕ) {n : Axis → ℕ} (o : Box n) (U : Field (Box n) SU2) : Prop :=
  ∀ l, ¬ touches (↑(box R o)) l → U l = 1

theorem Trivial.flat (h : Trivial R o (U 0)) :
    ∀ x i j, faceSet R o x i j → front (U 0) x i j = 0 := by
  rintro x i j ⟨hx,hi,hj,hij⟩
  have hji : x + unit n j + unit n i ∉ box R o := by rwa [add_right_comm]
  rw [two_paths,h (x,i) (not_or.mpr ⟨hx,hi⟩), h (x,j) (not_or.mpr ⟨hx,hj⟩),
    h (x+unit _ i,j) (not_or.mpr ⟨hi,hij⟩), h (x+unit _ j,i) (not_or.mpr ⟨hj,hji⟩),
    PuncturedGauge.chord.self]

variable [∀ i, NeZero (n i)]

theorem member {l : Box n × Axis} (hl : l ∈ links R o) : ¬ touches (↑(box R o)) l := by
  obtain ⟨hx,hy⟩ := (mem_filter.mp hl).2
  exact not_or.mpr ⟨hx,hy⟩

theorem Trivial.mean {p : Box (dilate k n)} {X : Field (Box (dilate k n)) SU2}
    {V : Field (Box n) SU2} (hx : Trivial R p X) (hv : Trivial R (parent k n p) V) :
    ∀ l ∈ links R (parent k n p), (rectangle k n).center X l = quaternion (V l) := by
  intro l hl
  have hm : Set.MapsTo (parent k n) ↑(box R p) ↑(box R (parent k n p)) :=
    fun _ hu => parent_box p R hu
  have ha : Agree (↑(box R p)) X (copy k (1 : Field (Box n) SU2)) := by
    intro e he
    rw [hx _ he]
    simp [copy,CellGauge.replica]
  rw [center_eq hm ha (member hl),center_copy,hv l (member hl)]
  rfl

theorem Trivial.limit (h : Trivial R o (U 0)) (hu : Smooth U) :
    Tendsto (fun t => mass R o (U t) / t^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (kineticOn (links R o) U)) := by
  refine (hu.mass_limit_on (links R o)).congr' (Eventually.of_forall fun t => ?_)
  exact congrArg (· / t^2) (sum_congr rfl fun l hl => by rw [h l (member hl)]; rfl)

/-- The two costs are summed squared discrepancy velocities and
summed squared velocities of the free layers. -/
inductive Variation (k R D : ℕ) : ℕ → ∀ {n : Axis → ℕ}, Box n →
    (ℝ → Field (Box n) SU2) → ℝ → ℝ → Prop where
  | stop {n : Axis → ℕ} [∀ i, NeZero (n i)] {o : Box n} {V : ℝ → Field (Box n) SU2}
      (hv : Smooth V) (ht : ∀ t, Trivial R o (V t)) : Variation k R D 0 o V 0 0
  | step {n : Axis → ℕ} [∀ i, NeZero (n i)] {m : ℕ}
      {p : Box (dilate k n)} {X : ℝ → Field (Box (dilate k n)) SU2}
      {V : ℝ → Field (Box n) SU2} {N Q : ℝ}
      (hs : Size k R D n) (hf : ∀ t, Forest R D k p (X t))
      (hx : Smooth X) (hx0 : Trivial R p (X 0))
      (h : Variation k R D m (parent k n p) V N Q) :
      Variation k R D (m+1) p X (driftOn (links R (parent k n p)) X V + N)
        (kineticOn (links R p) X + Q)

omit [∀ i, NeZero (n i)] in
theorem Variation.smooth (h : Variation k R D m o U N Q) : Smooth U := by
  cases h with
  | stop hv => exact hv
  | step _ _ hx => exact hx

omit [∀ i, NeZero (n i)] in
theorem Variation.trivial (h : Variation k R D m o U N Q) : Trivial R o (U 0) := by
  cases h with
  | stop _ ht => exact ht _
  | step _ _ _ hx0 => exact hx0

omit [∀ i, NeZero (n i)] in
theorem Variation.history (h : Variation k R D m o U N Q) :
    ∃ B C : ℝ → ℝ, (∀ t, History k R D m o (U t) (B t) 0 (C t)) ∧
      Tendsto (fun t => B t / t^2) (𝓝[≠] (0:ℝ)) (𝓝 N) ∧
      Tendsto (fun t => C t / t^2) (𝓝[≠] (0:ℝ)) (𝓝 Q) := by
  induction h with
  | @stop n hn o V hv ht =>
    refine ⟨0,0,fun t => ?_,by simp,by simp⟩
    have hm : mass R o (V t) = 0 := by
      exact sum_eq_zero fun l hl => by simp [normPart,ht t l (member hl),gap]
    simpa only [hm,Pi.zero_apply] using History.stop (k := k) (R := R) (D := D) o (V t)
  | @step n hn m p X V N Q hs hf hx hx0 h ih =>
    obtain ⟨B,C,hb,hN,hQ⟩ := ih
    refine ⟨fun t => linkNoise (X t) (V t) (links R (parent k n p)) + B t,
      fun t => mass R p (X t) + C t, fun t => History.step hs (hf t) (hb t),?_,?_⟩
    · simp only [add_div]
      exact (h.smooth.noise_limit_on hx (hx0.mean h.trivial)).add hN
    · simp only [add_div]
      exact (hx0.limit hx).add hQ

theorem Variation.coercive (h : Variation k R D m o U N Q) :
    Q ≤ price k R D ^ m * (curvature (faceSet R o) U + N) := by
  obtain ⟨B,C,hb,hN,hQ⟩ := h.history
  have he := h.smooth.energy_limit h.trivial.flat
  refine le_of_tendsto_of_tendsto' hQ (tendsto_const_nhds.mul (he.add hN)) fun t => ?_
  simpa only [add_zero,mul_div_assoc,add_div] using
    (div_le_div_of_nonneg_right (hb t).coercive (sq_nonneg t))

/-- The ordered sum includes both orientations. The free Hessian
with direct plaquette coefficient d and kernel coefficient σ bounds
the squared link norm below by the stated volume-independent multiple. -/
theorem Variation.direct (h : Variation k R D m o U N Q) {d σ : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ σ) :
    min (d/2) σ / (price k R D ^ m) * Q ≤ d/2 * curvature (faceSet R o) U + σ * N := by
  obtain ⟨B,C,hb,hN,hQ⟩ := h.history
  have hn : 0 ≤ N := ge_of_tendsto' hN (fun t => div_nonneg (hb t).nonneg.1 (sq_nonneg _))
  have he : 0 ≤ curvature (faceSet R o) U :=
    ge_of_tendsto' (h.smooth.energy_limit h.trivial.flat)
      (fun t => div_nonneg (energy_nn _ _) (sq_nonneg _))
  have hw : 0 < price k R D ^ m := zero_lt_one.trans_le (one_le_pow₀ (price_one ..))
  refine (mul_le_mul_of_nonneg_left h.coercive (by positivity :
    0 ≤ min (d/2) σ / (price k R D ^ m))).trans ?_
  rw [← mul_assoc, div_mul_cancel₀ _ hw.ne', mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) he)
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hn)

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior
