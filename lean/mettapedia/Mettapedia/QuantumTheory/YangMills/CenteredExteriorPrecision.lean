import Mettapedia.QuantumTheory.YangMills.CenteredExteriorCost

/-!
# Nonlinear control of a punctured history

Group a fixed number of steps. All estimates use only the exterior
faces of the first layer, the exterior kernels of the successive
layers and the exterior links held at the end. The explicit constant
grows exponentially in the number of steps inside the group.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior.Cube

open CenteredConnectors CenteredWords CenteredTileBound
open SU2WilsonBlockPilot (SU2)
open CellGauge (energy energy_nn)
open CenteredTileBound.Exchange (linkNoise linkNoise_nn)

variable {n : Axis → ℕ} {R D k m : ℕ} {o : Box n} {U : Field (Box n) SU2} {N H Q : ℝ}

def price (k R D : ℕ) := reversePrice k R D +
  (1 + reversePrice k R D) * (1 + forwardPrice k R D)

theorem forward_nonneg (k R D : ℕ) : 0 ≤ forwardPrice k R D := by
  unfold forwardPrice overlapPrice
  positivity

theorem reverse_nonneg (k R D : ℕ) : 0 ≤ reversePrice k R D := by
  unfold reversePrice overlapPrice
  positivity

theorem price_one (k R D : ℕ) : 1 ≤ price k R D := by
  unfold price
  have ha := forward_nonneg k R D
  have hb := reverse_nonneg k R D
  nlinarith only [ha,hb,mul_nonneg ha hb]

theorem mass_nn (R : ℕ) (o : Box n) [∀ i, NeZero (n i)] (U : Field (Box n) SU2) :
    0 ≤ mass R o U := sum_nonneg fun _ _ => sq_nonneg _

/-- At each step the center of the next hole is the parent of the
current one. The three scalar indices are accumulated noise, terminal
mass and total mass including the terminal layer. -/
inductive History (k R D : ℕ) : ℕ → ∀ {n : Axis → ℕ}, Box n → Field (Box n) SU2 →
    ℝ → ℝ → ℝ → Prop where
  | stop {n : Axis → ℕ} [∀ i, NeZero (n i)] (o : Box n) (V : Field (Box n) SU2) :
      History k R D 0 o V 0 (mass R o V) (mass R o V)
  | step {n : Axis → ℕ} [∀ i, NeZero (n i)] {m : ℕ}
      {o : Box (dilate k n)} {U : Field (Box (dilate k n)) SU2}
      {V : Field (Box n) SU2} {N H Q : ℝ}
      (hs : Size k R D n) (hf : Forest R D k o U)
      (h : History k R D m (parent k n o) V N H Q) :
      History k R D (m+1) o U (linkNoise U V (links R (parent k n o)) + N)
        H (mass R o U + Q)

theorem History.nonneg (h : History k R D m o U N H Q) : 0 ≤ N ∧ 0 ≤ H ∧ 0 ≤ Q := by
  induction h with
  | stop => exact ⟨le_rfl,mass_nn ..,mass_nn ..⟩
  | step _ _ _ ih =>
    exact ⟨add_nonneg (linkNoise_nn _ _ _) ih.1,ih.2.1,add_nonneg (mass_nn ..) ih.2.2⟩

theorem History.first [∀ i, NeZero (n i)] (h : History k R D m o U N H Q) :
    mass R o U ≤ Q := by
  cases h with
  | stop => exact le_rfl
  | step _ _ h => exact le_add_of_nonneg_right h.nonneg.2.2

private theorem combine {x y a b e r c f : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 0 ≤ r) (hf : 0 ≤ f) (hc : 1 ≤ c)
    (he : e ≤ f*x) (hb : b ≤ c*(e+y)) (ha : a ≤ r*(x+b)) :
    a + b ≤ (r + (1+r)*(1+f))*c*(x+y) := by
  have hc' : 0 ≤ c := zero_le_one.trans hc
  have h₁ := (le_add_of_nonneg_right hy : x ≤ x+y).trans
    (le_mul_of_one_le_left (add_nonneg hx hy) hc)
  have h₂ : e + y ≤ (1+f)*(x+y) := by nlinarith only [he,hx,mul_nonneg hf hy]
  have h₃ := hb.trans (mul_le_mul_of_nonneg_left h₂ hc')
  calc
    _ ≤ r*x + (1+r)*b := by linarith only [ha]
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left h₁ hr)
      (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 1+r))).trans_eq (by ring)

theorem History.coercive [∀ i, NeZero (n i)] (h : History k R D m o U N H Q) :
    Q ≤ price k R D ^ m * (energy (faceSet R o) U + N + H) := by
  rename_i hsize
  revert hsize
  induction h with
  | stop o V =>
    intro
    rw [pow_zero,one_mul,add_zero]
    exact le_add_of_nonneg_left (energy_nn ..)
  | @step n hn m o U V N H Q hs hf h ih =>
    intro
    rw [pow_succ',price,← add_assoc,add_assoc _ N H]
    refine combine (add_nonneg (energy_nn _ _) (linkNoise_nn _ _ _))
      (add_nonneg h.nonneg.1 h.nonneg.2.1) (reverse_nonneg ..) (forward_nonneg ..)
      (one_le_pow₀ (price_one ..)) (forward o U V hs) ?_ ?_
    · rw [← add_assoc]; exact @ih hn
    · exact (reverse hs hf V).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl h.first) (reverse_nonneg ..))

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior.Cube
