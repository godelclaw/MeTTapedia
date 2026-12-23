import Mettapedia.Combinatorics.WitnessRigidity.ResamplingWeight

/-!
# Testing which distinctions survive a repeated reading
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Resampling
open Finset Real Orbit

variable {A : Type*} {R : Finset A}

theorem Law.add (P : Law R) (u v : A → ℝ) :
    P.mean (fun t => u t + v t) = P.mean u + P.mean v := map_add P.mean u v

theorem Law.sub (P : Law R) (u v : A → ℝ) :
    P.mean (fun t => u t - v t) = P.mean u - P.mean v := map_sub P.mean u v

theorem Law.scale (P : Law R) (r : ℝ) (u : A → ℝ) :
    P.mean (fun t => r * u t) = r * P.mean u := map_smul P.mean r u

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]
  {S : Finset X} {f : X → Y} {H : X → X → Y}

def sample (h : Regular f H) (s : GroupSet S) :=
  resample S (ker H S) f (h.mass_pos s)

omit [DecidableEq X] in
theorem degree_flip (h : Regular f H) (s : GroupSet S) (v : X → ℝ) :
    ends H S (fun x => v (-x)) = ends H S v := by
  apply sum_nbij' (fun x => -x) (fun x => -x)
  · exact fun _ => s.neg
  · exact fun _ => s.neg
  · intro _ _; simp
  · intro _ _; simp
  intro x _
  have g : ker H S (-x) = ker H S x := by
    ext y
    simp only [ker,mem_filter]
    rw [h.symm (-x),h.neg,h.symm y,neg_eq_zero]
  rw [g]

theorem context_mean (h : Regular f H) (s : GroupSet S) (v : X → ℝ) :
    (sample h s).mean (fun t => v t.1) = (mass H S : ℝ)⁻¹ * ends H S v := by
  unfold sample
  rw [first_mean (h.mass_pos s) f (fun x _ => v x)]
  simp [ends,mass,instances]

theorem state_mean (h : Regular f H) (s : GroupSet S) (v : X → ℝ) :
    (sample h s).mean (fun t => v t.2.1) = (sample h s).mean (fun t => v t.1) := by
  rw [context_mean]
  unfold sample
  rw [first_mean (h.mass_pos s) f (fun _ y => v y),h.flip]
  rfl

theorem twin_mean (h : Regular f H) (s : GroupSet S) (v : X → ℝ) :
    (sample h s).mean (fun t => v t.2.2) = (sample h s).mean (fun t => v t.1) :=
  (swap_mean (h.mass_pos s) f (fun _ y => v y)).trans (state_mean h s v)

def U (h : Regular f H) (s : GroupSet S) :=
  (sample h s).mean (fun t => log #(ker H S t.1))

def T (h : Regular f H) (s : GroupSet S) :=
  (sample h s).mean (fun t => log #((ker H S t.1).image f))

def L (h : Regular f H) (s : GroupSet S) :=
  (sample h s).mean (fun t => log #(cell (ker H S t.1) f (f t.2.1)))

def commonSize (h : Regular f H) (s : GroupSet S) :=
  (sample h s).mean (fun t => log #(ker H (ker H S t.2.1) t.2.2))

def differenceSize (h : Regular f H) (s : GroupSet S) :=
  (sample h s).mean (fun t => log #(ker H S (shift t.2)))

theorem lower (h : Regular f H) (s : GroupSet S) :
    U h s - T h s ≤ L h s := by
  have a := conditional (S := S) (K := ker H S) (f := f)
    (l := fun x a => log #((ker H S x).image f) + 2 * log #(cell (ker H S x) f (f a.1)))
    (h.mass_pos s) (fun x _ => report_pair (ker H S x) f)
  simp only [Law.add,Law.scale] at a
  change U h s + L h s ≤ T h s + 2 * L h s at a
  linarith

theorem joint (h : Regular f H) (s : GroupSet S) {l : X × X × X → ℝ}
    (c : Code (trials S (ker H S) f) l) :
    log (mass H S) + L h s ≤ (sample h s).mean l := by
  have a : (sample h s).mean (fun t =>
      log (mass H S) + log #(cell (ker H S t.1) f (f t.2.1))) ≤ (sample h s).mean l := by
    apply Law.lengths _ _ c
    intro t ht
    have := cell_pos (triple.mp ht).2.1 f
    have i := h.mass_pos s
    simp only [sample,resample,log_inv,neg_neg]
    exact log_mul (by exact_mod_cast i.ne') (by positivity)
  rw [Law.add,Law.const] at a
  exact a

end Mettapedia.Combinatorics.WitnessRigidity.Resampling
