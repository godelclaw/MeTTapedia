import Mettapedia.Analysis.PositiveKernel
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Positive kernels under opposite changes of angle

Two Euclidean configurations on opposite sides of a reflection plane
change their angular arguments in opposite directions under a common
rotation. A uniform error in sliding one angle to the other controls
the squared distance between the corresponding projected words.
All estimates use the real part of the Gram kernel.
-/

set_option autoImplicit false
noncomputable section

open scoped InnerProductSpace
namespace Mettapedia.Analysis.PositiveKernel

variable {K : ℝ → ℝ → ℝ}

private theorem gram_difference (hp : PositiveKernel K) (s t : ℝ) :
    2 * K s t ≤ K s s + K t t := by
  have h := hp.form (fun i : Fin 2 => if i = 0 then s else t)
    (fun i => if i = 0 then 1 else -1)
  simp [Fin.sum_univ_two, hp.symm t s] at h
  linarith

/-- Bounded diagonals suffice. The maximum need not be attained. -/
theorem angle_bound (hp : PositiveKernel K) {M δ : ℝ} (hb : ∀ s, K s s ≤ M)
    (hs : ∀ s t u, |K s t - K (s-u) (t+u)| ≤ δ) (w x y : ℝ) :
    K w w - K x y ≤ 3 * δ := by
  let L := sSup (Set.range fun s => K s s)
  have hu : BddAbove (Set.range fun s => K s s) := ⟨M, by rintro _ ⟨s,rfl⟩; exact hb s⟩
  have ht (s : ℝ) : K s s ≤ L := le_csSup hu ⟨s,rfl⟩
  have hl (t : ℝ) : 2 * L ≤ K t t + L + 2 * δ := by
    suffices h : L ≤ (K t t + L + 2 * δ)/2 by linarith
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨s,rfl⟩
    have h := (abs_le.mp (hs s s (s-t))).2
    rw [sub_sub_cancel] at h
    linarith [hp.gram_difference t (s+(s-t)), ht (s+(s-t))]
  have h := (abs_le.mp (hs ((x+y)/2) ((x+y)/2) ((y-x)/2))).2
  rw [show (x+y)/2-(y-x)/2=x by ring, show (x+y)/2+(y-x)/2=y by ring] at h
  linarith [ht w, hl ((x+y)/2)]

/-- A positive kernel with an exact local identity has constant values,
provided its diagonal is bounded above. -/
theorem angle_constant (hp : PositiveKernel K) {M r : ℝ} (hb : ∀ s, K s s ≤ M)
    (hr : 0 < r) (hs : ∀ s t u, |u| < r → K s t = K (s-u) (t+u)) (x y : ℝ) :
    K x y = K 0 0 := by
  have hn (s t u : ℝ) (hu : |u| < r) (n : ℕ) :
      K s t = K (s-n*u) (t+n*u) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, hs (s-n*u) (t+n*u) u hu]
      push_cast
      congr 1 <;> ring
  have ha (s t u : ℝ) : K s t = K (s-u) (t+u) := by
    obtain ⟨n, h⟩ := exists_nat_gt (|u| / r)
    have hpos : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) h
    have hu : |u/n| < r := by
      rw [abs_div, abs_of_pos hpos, div_lt_iff₀ hpos, mul_comm]
      exact (div_lt_iff₀ hr).mp h
    have e := hn s t (u/n) hu n
    rwa [mul_div_cancel₀ _ hpos.ne'] at e
  have h0 (s t u : ℝ) : |K s t - K (s-u) (t+u)| ≤ 0 := by
    rw [← ha, sub_self, abs_zero]
  linarith [hp.angle_bound hb h0 0 x y, hp.angle_bound hb h0 x 0 0,
    hp.angle_bound hb h0 y 0 0, hp.gram_difference x y]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem angle_distance {v : ℝ → H} {M δ : ℝ} (hb : ∀ s, ‖v s‖ ^ 2 ≤ M)
    (hs : ∀ s t u, |⟪v s, v t⟫_ℝ - ⟪v (s-u), v (t+u)⟫_ℝ| ≤ δ)
    (x y : ℝ) : ‖v x - v y‖ ^ 2 ≤ 6 * δ := by
  have hp : PositiveKernel (fun s t => ⟪v s, v t⟫_ℝ) := by
    apply of_form (fun s t => real_inner_comm _ _)
    intro ι _ u a
    have h := real_inner_self_nonneg (x := ∑ i, a i • v (u i))
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right] at h
    convert h using 2
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm]
    ring
  have h := hp.angle_bound (M := M) (by simpa only [real_inner_self_eq_norm_sq] using hb) hs
  have a := h x x y
  have b := h y x y
  simp only [real_inner_self_eq_norm_sq] at a b
  rw [norm_sub_sq_real]
  linarith

end Mettapedia.Analysis.PositiveKernel
