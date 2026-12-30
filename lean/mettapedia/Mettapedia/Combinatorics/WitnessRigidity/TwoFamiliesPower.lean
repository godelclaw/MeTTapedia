import Mathlib.Data.Sym.Card
import Mathlib.Data.Real.Basic
import Mettapedia.Combinatorics.WitnessRigidity.PriorityRank

/-!
# Homogeneous products of a finite family of observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

def product (w : Fin (b+1) → J → ℝ) (s : Sym (Fin (b+1)) a) : J → ℝ :=
  (s.1.map w).prod

def layer (w : Fin (b+1) → J → ℝ) (a : ℕ) :=
  Submodule.span ℝ (Set.range (product w (a := a)))

instance finiteLayer (w : Fin (b+1) → J → ℝ) (a : ℕ) : Module.Finite ℝ (layer w a) := by
  unfold layer
  exact Module.Finite.span_of_finite ℝ (Set.finite_range _)

theorem dimension (w : Fin (b+1) → J → ℝ) (a : ℕ) :
    finrank ℝ (layer w a) ≤ (a+b).choose a := by
  apply (finrank_range_le_card (product w (a := a))).trans
  rw [Sym.card_sym_eq_choose,Fintype.card_fin,show b+1+a-1 = a+b by omega]

theorem start (w : Fin (b+1) → J → ℝ) : (1 : J → ℝ) ∈ layer w 0 := by
  apply Submodule.subset_span
  exact ⟨⟨0,rfl⟩,by simp [product]⟩

theorem prepend (i : Fin (b+1)) (h : f ∈ layer w a) : w i*f ∈ layer w (a+1) := by
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨s,rfl⟩ := h
    apply Submodule.subset_span
    exact ⟨⟨i ::ₘ s.1,by rw [Multiset.card_cons,s.2]⟩,by simp [product]⟩
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih

theorem linear (c : Fin (b+1) → ℝ) (h : f ∈ layer w a) :
    (∑ i, c i • w i)*f ∈ layer w (a+1) := by
  rw [sum_mul]
  apply Submodule.sum_mem
  intro i _
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ _ (prepend i h)

theorem powers (w : Fin (b+1) → J → ℝ) (a : ℕ) : w 0 ^ a ∈ layer w a := by
  induction a with
  | zero => rw [pow_zero]; exact start w
  | succ a ih => rw [pow_succ']; exact prepend _ ih

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
