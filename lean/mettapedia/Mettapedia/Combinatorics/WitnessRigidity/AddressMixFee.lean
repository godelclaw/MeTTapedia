import Mathlib.LinearAlgebra.Dual.Lemmas
import Mettapedia.Combinatorics.WitnessRigidity.LabelAffine
import Mettapedia.Combinatorics.WitnessRigidity.FrameCountHyperplane

/-!
# A finite exponential moment for binary linear tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead
open scoped Classical

noncomputable section

abbrev 𝔽 := ZMod 2

variable {V W : Type} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
variable {Y : Type} {d : ℕ} {u : Y → V}

variable [Fintype V]

@[instance_reducible]
def dualType (V : Type) [AddCommGroup V] [Module 𝔽 V] [Fintype V] :
    Fintype (Module.Dual 𝔽 V) :=
  Fintype.ofInjective (fun f : Module.Dual 𝔽 V => ⇑f)
    (fun _ _ h => LinearMap.ext (congrFun h))

theorem dual_size [Fintype (Module.Dual 𝔽 V)] : Fintype.card (Module.Dual 𝔽 V) = Fintype.card V := by
  rw [Module.card_eq_pow_finrank (K := 𝔽) (V := Module.Dual 𝔽 V),
    Module.card_eq_pow_finrank (K := 𝔽) (V := V),Subspace.dual_finrank_eq]

def fee (f : Module.Dual 𝔽 V) (b : 𝔽) (x : V) : ℕ :=
  if f x = b then 6 else 4

theorem charge {f : Module.Dual 𝔽 V} (hf : f ≠ 0) (b : 𝔽) :
    (∑ x, fee f b x) = 5 * Fintype.card V := by
  have he : Function.Surjective f := by
    obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
      by_contra! h
      exact hf (LinearMap.ext h)
    intro a
    exact ⟨(a / f x) • x,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hx]⟩
  have hh := LabelCover.uniform f (map_add f) he b
  rw [show Fintype.card 𝔽 = 2 from ZMod.card _] at hh
  have hc (x) : fee f b x = 4 + 2 * LabelCover.tick (f x = b) := by
    by_cases h : f x = b <;> simp [fee,h]
  simp_rw [hc]
  rw [sum_add_distrib,← mul_sum,hh,sum_const,card_univ,smul_eq_mul]
  omega

variable [Fintype Y]

def weight (u : Y → V) (z : Module.Dual 𝔽 V × 𝔽) :=
  if z.1 = 0 then 0 else ∏ j, fee z.1 z.2 (u j)

def cells (u : Y → V) (f : Module.Dual 𝔽 V) (a : 𝔽) :=
  univ.filter fun j => f (u j) = a

theorem expected (Y : Type) [Fintype Y] (z : Module.Dual 𝔽 V × 𝔽) :
    (∑ u : Y → V, weight u z) ≤ 5^Fintype.card Y * Fintype.card (Y → V) := by
  by_cases h : z.1 = 0
  · simp [weight,h]
  simp only [weight,ite_eq_right h]
  rw [← Fintype.prod_sum (fun _ : Y => fee z.1 z.2)]
  simp [charge h,mul_pow]

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
