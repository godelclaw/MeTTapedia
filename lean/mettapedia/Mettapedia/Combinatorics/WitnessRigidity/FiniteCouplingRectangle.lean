import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingCoin

/-!
# Exact compatibility on a rectangle of conflicts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset Real Concentration ReadProduct
open scoped Classical BigOperators

noncomputable section

variable {I X : Type*} [Fintype I] [Fintype X] [Nonempty X]
variable {P : X → Prop} {S T : Finset I} {i : I} {p q : ℝ}

variable {R : I → I → Prop} {U : Finset I}

def Avoids (P : X → Prop) (R : I → I → Prop) (x y : I → X) :=
  ∀ i j, R i j → P (x i) → ¬ P (y j)

def Matches (P : X → Prop) (R : I → I → Prop) :=
  ∃ σ : Equiv.Perm (I → X), ∀ x, Avoids P R x (σ x)

theorem rectangle_bound (hm : Matches P R)
    (hr : ∀ i ∈ S, ∀ j ∈ T, R i j) :
    1 ≤ (1-prob P)^S.card + (1-prob P)^T.card := by
  obtain ⟨σ,hσ⟩ := hm
  have he (x : I → X) (_ : x ∈ univ) :
      1 ≤ hit (count P S x = 0) + hit (count P T (σ x) = 0) := by
    by_cases h : count P S x = 0
    · rw [hit_true h]
      exact le_add_of_nonneg_right (hit_nonneg _)
    have hh := mt count_zero.mpr h
    push Not at hh
    obtain ⟨i,hi,hx⟩ := hh
    have hu := count_zero.mpr (fun j hj => hσ x i j (hr i hi j hj) hx)
    simp [hu,h]
  have hl := expect_le_expect he
  rw [Fintype.expect_const,expect_add_distrib,
    Fintype.expect_equiv σ (fun x => hit (count P T (σ x) = 0))
      (fun x => hit (count P T x = 0)) (fun _ => rfl)] at hl
  rwa [← zero_count,← zero_count]

theorem rectangle_iff (P : X → Prop) (S T : Finset I) :
    Matches P (fun i j => i ∈ S ∧ j ∈ T) ↔
      1 ≤ (1-prob P)^S.card + (1-prob P)^T.card := by
  refine ⟨fun h => rectangle_bound h (fun _ hi _ hj => ⟨hi,hj⟩),fun h => ?_⟩
  let f (x : I → X) := (count P S x : ℝ)
  have he : Quantile (fun x => count P T x = 0) f 0 := by
    constructor
    · have hq : (fun x => 0 < f x) = (fun x => ¬ count P S x = 0) := by
        ext x;simp [f,Nat.pos_iff_ne_zero]
      rw [hq,complement,zero_count,zero_count]
      linarith
    rw [prob_le]
    exact card_le_card fun _ _ => mem_filter.mpr ⟨mem_univ _,Nat.cast_nonneg _⟩
  obtain ⟨σ,hσ⟩ := he.sort
  refine ⟨σ.symm,fun x i j hij hx => ?_⟩
  have hh : 0 < f (σ (σ.symm x)) := by
    rw [σ.apply_symm_apply]
    have hn : count P S x ≠ 0 := fun h => count_zero.mp h i hij.1 hx
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  exact count_zero.mp ((hσ _).1 hh) j hij.2

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
