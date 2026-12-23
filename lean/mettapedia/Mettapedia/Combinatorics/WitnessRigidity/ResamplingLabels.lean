import Mettapedia.Combinatorics.WitnessRigidity.ResamplingMarginal

/-!
# Two opposite readings recover one state

We count incidences, so a reading is weighted by the sum of the
degrees of its representatives. Code the two readings separately.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Resampling
open Finset Real Orbit

variable {A B : Type*} [DecidableEq B] {R : Finset A} {w : A → ℕ} {g : A → B}

def volume (R : Finset A) (w : A → ℕ) (g : A → B) (b : B) :=
  ∑ a ∈ cell R g b, w a

theorem volume_pos (pos : ∀ a ∈ R, 0 < w a) (g : A → B) {b : B} (i : b ∈ R.image g) :
    0 < volume R w g b := by
  obtain ⟨a,j,rfl⟩ := mem_image.mp i
  exact sum_pos (fun _ k => pos _ (mem_filter.mp k).1) ⟨_,in_cell j g⟩

theorem volume_code (pos : ∀ a ∈ R, 0 < w a) (p : 0 < ∑ a ∈ R, w a) (g : A → B) :
    Code (R.image g) (fun b => log (∑ a ∈ R, w a : ℕ) - log (volume R w g b)) := by
  apply Code.ratio p (fun _ i => volume_pos pos g i)
  exact (sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem g ha) w).le

omit [DecidableEq B] in
theorem recover_cost (pos : ∀ a ∈ R, 0 < w a) (p : 0 < ∑ a ∈ R, w a)
    {l : A → ℝ} (c : Code R l) :
    (∑ a ∈ R, w a : ℕ) * log (∑ a ∈ R, w a : ℕ) - ∑ a ∈ R, w a * log (w a) ≤
      ∑ a ∈ R, w a * l a := by
  have t := weighted R (fun a => w a) (fun a => exp (-l a)) 1 (∑ a ∈ R, w a : ℕ)
    (fun a ha => by exact_mod_cast pos a ha) (fun _ _ => exp_pos _)
    one_pos (by positivity) (by simp) c
  simp only [log_exp,log_one,mul_neg,sum_neg_distrib] at t
  linarith

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]
  {S : Finset X} {f : X → Y} {H : X → X → Y}

def degree (H : X → X → Y) (S : Finset X) (x : X) := #(ker H S x)

def load (H : X → X → Y) (S : Finset X) (f : X → Y) (x : X) :=
  volume S (degree H S) f (f x)

theorem read_cost (h : Regular f H) (s : GroupSet S) :
    2 * (sample h s).mean (fun t => log (load H S f t.1)) ≤ log (mass H S) + U h s := by
  have j (x : X) (_ : x ∈ S) : 0 < degree H S x := (h.space s x).pos
  have p := h.mass_pos s
  have c := volume_code j p f
  have test := (c.both c).pull (S := S) (fun x => (f x,f (-x)))
    (fun x hx => mem_product.mpr ⟨mem_image_of_mem f hx,mem_image_of_mem f (s.neg hx)⟩)
    (by intro x _ y _ e; exact h.odd (congrArg (fun t : Y × Y => t.1 - t.2) e))
  have a := recover_cost j p test
  let v (x : X) := log (mass H S) - log (load H S f x)
  change (mass H S : ℝ) * log (mass H S) - ends H S (fun x => log #(ker H S x)) ≤
    ∑ x ∈ S, (#(ker H S x) : ℝ) * (v x + v (-x)) at a
  simp_rw [mul_add,sum_add_distrib] at a
  change _ ≤ ends H S v + ends H S (fun x => v (-x)) at a
  rw [degree_flip h s] at a
  have e : ends H S v = (mass H S : ℝ) * log (mass H S) - ends H S (fun x => log (load H S f x)) := by
    unfold ends v
    rw [show (mass H S : ℝ) = ∑ x ∈ S, (#(ker H S x) : ℝ) from Nat.cast_sum _ _]
    simp_rw [mul_sub,sum_sub_distrib,← sum_mul]
  rw [e] at a
  unfold U
  rw [context_mean h s (fun x => log (load H S f x)),context_mean h s (fun x => log #(ker H S x))]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < mass H S by positivity)
  rw [mul_left_comm _ (2:ℝ),mul_inv_cancel_left₀ (by positivity),mul_add,
    mul_inv_cancel_left₀ (by positivity)]
  linarith

end Mettapedia.Combinatorics.WitnessRigidity.Resampling
