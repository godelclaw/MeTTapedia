import Mettapedia.Combinatorics.WitnessRigidity.CirculationRoundingSupport

/-!
# Lifting a circulation to a doubly stochastic matrix

The mass of a vertex is spread across unit slots in order. Distribute
each edge proportionally at both ends. Retain the unused portion at its
own slot. A supported permutation rounds the mass at every vertex.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CirculationRounding
open Finset
open scoped Classical

variable {X Y : Type*} {m g : ℕ}

variable [Fintype X]

structure Flow (M : X → ℚ) (g : ℕ) (f : X → X → ℚ) : Prop where
  positive : ∀ x, 0 < M x
  bounded : ∀ x, M x ≤ g
  nonneg : ∀ x y, 0 ≤ f x y
  out : ∀ x, ∑ y, f x y = M x
  inc : ∀ y, ∑ x, f x y = M y

variable {M : X → ℚ} {f : X → X → ℚ}

theorem Flow.reverse (h : Flow M g f) : Flow M g (fun x y => f y x) :=
  ⟨h.positive, h.bounded, fun _ _ => h.nonneg _ _, h.inc, h.out⟩

abbrev Slot (X : Type*) (g : ℕ) := X × Fin g

def between (M : X → ℚ) (f : X → X → ℚ) (u v : Slot X g) :=
  share g (M u.1) u.2 * f u.1 v.1 * share g (M v.1) v.2

noncomputable def transport (M : X → ℚ) (f : X → X → ℚ) (u v : Slot X g) :=
  between M f u v + if u = v then 1 - portion (M u.1) u.2 else 0

theorem Flow.between_out (h : Flow M g f) (u : Slot X g) :
    ∑ v, between M f u v = portion (M u.1) u.2 := by
  rw [Fintype.sum_prod_type]
  simp only [between, ← mul_sum, share_total (h.positive _) (h.bounded _), mul_one, h.out]
  exact div_mul_cancel₀ _ (h.positive _).ne'

theorem Flow.transport_out (h : Flow M g f) (u : Slot X g) :
    ∑ v, transport M f u v = 1 := by
  simp only [transport, sum_add_distrib, h.between_out, sum_ite_eq, mem_univ, ↓reduceIte]
  linarith

theorem Flow.transport_in (h : Flow M g f) (v : Slot X g) :
    ∑ u, transport M f u v = 1 := by
  rw [← h.reverse.transport_out v]
  apply sum_congr rfl
  intro u _
  unfold transport between
  by_cases eq : u = v
  · subst u; rfl
  simp only [eq, Ne.symm eq, ↓reduceIte]
  ac_rfl

theorem Flow.transport_nonneg (h : Flow M g f) (u v : Slot X g) :
    0 ≤ transport M f u v := by
  apply add_nonneg
  · exact mul_nonneg (mul_nonneg (share_nonneg (h.positive _).le _) (h.nonneg _ _))
      (share_nonneg (h.positive _).le _)
  split
  · exact sub_nonneg.mpr (portion_bounds _ _).2
  exact le_rfl

theorem Flow.permutation (h : Flow M g f) :
    ∃ σ : Equiv.Perm (Slot X g), ∀ u, 0 < transport M f u (σ u) :=
  supported _ h.transport_nonneg h.transport_out h.transport_in

end Mettapedia.Combinatorics.WitnessRigidity.CirculationRounding
