import Mettapedia.QuantumTheory.YangMills.WilsonReflectionPositivity

/-!
# Reflection bounds for different experiments in different cells

A label specifies data in the reference cell, read in the reflected
frame of each occupied cell. Labels may specify events at different
depths, possibly of zero probability. The input inequalities are
reflection Cauchy--Schwarz for the joint weights. Only the constant
label experiments require quantitative estimates.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.WilsonReflectionPositivity.Chessboard

open Mettapedia.QuantumTheory.YangMills.WilsonReflectionPositivity.Lattice
open StrongCouplingCrossing (step)

variable {I A : Type*} [Fintype I]

def copy (θ : I ≃ I) (h : I → Bool) (side : Bool) (σ : I → A) (x : I) : A :=
  if h x = side then σ x else σ (θ x)

theorem product_copy (θ : I ≃ I) (h : I → Bool) (σ : I → A) (w : A → ℝ) :
    (∏ x, w (copy θ h true σ x)) * (∏ x, w (copy θ h false σ x)) =
    (∏ x, w (σ x)) ^ 2 := by
  have he (x : I) : w (copy θ h true σ x) * w (copy θ h false σ x) =
      w (σ x) * w (σ (θ x)) := by
    cases hj : h x <;> simp [copy,hj,mul_comm]
  rw [← prod_mul_distrib]
  simp_rw [he]
  rw [prod_mul_distrib,θ.prod_comp (fun x => w (σ x)),sq]

def color (σ : I → A) (a : A) (x : I) : Bool := decide (σ x = a)

omit [Fintype I] in
theorem color_copy (θ : I ≃ I) (h : I → Bool) (side : Bool) (σ : I → A) (a : A) :
    color (copy θ h side σ) a = fold θ h side (color σ a) := by
  funext x
  by_cases hx : h x = side <;> simp [color,copy,fold,hx]

variable [Fintype A]

def interfaces (R : I → I → Prop) (σ : I → A) : ℕ :=
  ∑ a, disagreement R (color σ a)

theorem interfaces_descent (R : I → I → Prop) (θ : I ≃ I)
    (hθ : Function.Involutive θ) (h : I → Bool)
    (hh : ∀ x, h (θ x) = !h x)
    (hR : ∀ x y, R (θ x) (θ y) ↔ R x y)
    (hcross : ∀ x y, R x y → h x ≠ h y → y = θ x)
    (σ : I → A) {x y : I} (hr : R x y) (hc : h x ≠ h y) (he : σ x ≠ σ y) :
    interfaces R (copy θ h true σ) + interfaces R (copy θ h false σ) <
      2 * interfaces R σ := by
  unfold interfaces
  rw [← sum_add_distrib, mul_sum]
  simp_rw [color_copy]
  apply sum_lt_sum
  · intro a _
    let τ := color σ a
    have hl := sum_le_sum (s := univ) (fun e : I×I => fun _ =>
      fold_edge_le R θ hθ h hh hR hcross τ e.1 e.2)
    have hsum : ∑ e : I×I, edgeDefect R τ (θ e.1,θ e.2) = disagreement R τ :=
      (θ.prodCongr θ).sum_comp (edgeDefect R τ)
    simpa only [sum_add_distrib,hsum,disagreement,two_mul] using hl
  · refine ⟨σ x,mem_univ _,disagreement_fold_descent R θ hθ h hh hR hcross _
      ⟨x,y,hr,hc,?_⟩⟩
    simp [color,Ne.symm he]

variable {d n : ℕ}

/-- The bound includes empty cells by giving them a neutral label. -/
theorem mixed_bound (Z : (Site d n → A) → ℝ) (w : A → ℝ)
    (hZ : ∀ σ, 0 ≤ Z σ) (hw : ∀ a, 0 < w a)
    (hconst : ∀ a, Z (fun _ => a) ≤ w a ^ Fintype.card (Site d n))
    (hfold : ∀ (axis : Fin (d+1)) (a : ZMod (2*n+1+3)) (σ : Site d n → A),
      Z σ ^ 2 ≤ Z (copy (Cell.reflection axis a) (Cell.half axis a) true σ) *
        Z (copy (Cell.reflection axis a) (Cell.half axis a) false σ))
    (σ : Site d n → A) : Z σ ≤ ∏ x, w (σ x) := by
  let W (τ : Site d n → A) := ∏ x, w (τ x)
  let F (τ : Site d n → A) := Z τ / W τ
  have hW (τ) : 0 < W τ := prod_pos fun _ _ => hw _
  have hF (τ) : 0 ≤ F τ := div_nonneg (hZ _) (hW _).le
  let D := interfaces (A := A) (I := Site d n) Cell.Adjacent
  obtain ⟨ξ,_,hξ⟩ := exists_max_image univ F ⟨σ,mem_univ _⟩
  let tops := univ.filter (fun τ => F τ = F ξ)
  obtain ⟨τ,hτ,hmin⟩ := exists_min_image tops D ⟨ξ,by simp [tops]⟩
  have ht := (mem_filter.mp hτ).2
  have hmax (ρ) : F ρ ≤ F τ := ht.symm ▸ hξ ρ (mem_univ _)
  have hc : ∃ a, τ = fun _ => a := by
    by_contra hn
    obtain ⟨x,axis,he⟩ : ∃ x axis, τ (x+step axis) ≠ τ x := by
      by_contra! h
      exact hn (Cell.constant_of_step τ h)
    let a := x axis+1
    let ψ := copy (A := A) (Cell.reflection axis a) (Cell.half axis a)
    have hh : F τ ^ 2 ≤ F (ψ true τ) * F (ψ false τ) := by
      dsimp only [F,ψ,W]
      rw [div_pow,div_mul_div_comm,product_copy]
      exact div_le_div_of_nonneg_right (hfold axis a τ) (sq_nonneg _)
    have hm (ρ ρ' : Site d n → A) (h : F τ ^ 2 ≤ F ρ * F ρ') : D τ ≤ D ρ := by
      refine hmin ρ (mem_filter.mpr ⟨mem_univ _, le_antisymm ((hmax ρ).trans_eq ht) ?_⟩)
      change F ξ ≤ F ρ
      rw [← ht]
      by_contra! hl
      have hpos := (hF ρ).trans_lt hl
      exact (not_lt.mpr h) (by
        rw [sq]
        exact (mul_le_mul_of_nonneg_left (hmax ρ') (hF ρ)).trans_lt
          (mul_lt_mul_of_pos_right hl hpos))
    have hlt : D (ψ true τ) + D (ψ false τ) < 2 * D τ :=
      interfaces_descent Cell.Adjacent (Cell.reflection axis a) (Cell.reflect_involutive axis a)
        (Cell.half axis a) (Cell.half_reflect axis a) (Cell.adjacent_reflect axis a)
        (Cell.crossed_neighbors axis a) τ (x := x) (y := x+step axis) ⟨axis,Or.inl rfl⟩
        (Cell.step_crosses x axis) he.symm
    have h₁ := hm _ _ hh
    rw [mul_comm] at hh
    have h₂ := hm _ _ hh
    omega
  have hu : F τ ≤ 1 := by
    obtain ⟨a,rfl⟩ := hc
    exact (div_le_one (hW _)).mpr (by simpa [W] using hconst a)
  exact (div_le_one (hW σ)).mp ((hmax σ).trans hu)

/-- Summing all assignments retains just the sum of the individual
per-cell costs, raised to the number of cells. -/
theorem sum_mixed (Z : (Site d n → A) → ℝ) (w : A → ℝ)
    (hZ : ∀ σ, 0 ≤ Z σ) (hw : ∀ a, 0 < w a)
    (hconst : ∀ a, Z (fun _ => a) ≤ w a ^ Fintype.card (Site d n))
    (hfold : ∀ (axis : Fin (d+1)) (a : ZMod (2*n+1+3)) (σ : Site d n → A),
      Z σ ^ 2 ≤ Z (copy (Cell.reflection axis a) (Cell.half axis a) true σ) *
        Z (copy (Cell.reflection axis a) (Cell.half axis a) false σ)) :
    ∑ σ, Z σ ≤ (∑ a, w a) ^ Fintype.card (Site d n) := by
  refine (sum_le_sum (s := univ) (fun σ _ => mixed_bound Z w hZ hw hconst hfold σ)).trans_eq ?_
  simpa using (Fintype.prod_sum (fun (_ : Site d n) (a : A) => w a)).symm

open Filter Topology

/-- Exact, root-free comparison with homogeneously reflected patterns.
A zero on the right forces the mixed weight to vanish. -/
theorem mixed_power (Z : (Site d n → A) → ℝ)
    (hZ : ∀ σ, 0 ≤ Z σ)
    (hfold : ∀ (axis : Fin (d+1)) (a : ZMod (2*n+1+3)) (σ : Site d n → A),
      Z σ ^ 2 ≤ Z (copy (Cell.reflection axis a) (Cell.half axis a) true σ) *
        Z (copy (Cell.reflection axis a) (Cell.half axis a) false σ))
    (σ : Site d n → A) :
    (Z σ) ^ Fintype.card (Site d n) ≤ ∏ x, Z (fun _ => σ x) := by
  let m := Fintype.card (Site d n)
  have hc : Continuous (fun t : ℝ => ∏ x, (Z (fun _ => σ x) + t)) := by fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  simp only [add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  refine mixed_bound (fun ρ => Z ρ ^ m) (fun a => Z (fun _ => a) + t)
    (fun ρ => pow_nonneg (hZ _) _) (fun _ => add_pos_of_nonneg_of_pos (hZ _) ht)
    (fun a => pow_le_pow_left₀ (hZ _) (le_add_of_nonneg_right ht.le) _) ?_ σ
  intro axis a ρ
  rw [← mul_pow,pow_right_comm]
  exact pow_le_pow_left₀ (sq_nonneg _) (hfold axis a ρ) _

end Mettapedia.QuantumTheory.YangMills.WilsonReflectionPositivity.Chessboard
