import Mathlib.Logic.Equiv.Fintype
import Mettapedia.Combinatorics.WitnessRigidity.ReadProductCondition

/-!
# Sorting a finite score against an event of prescribed mass
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset Real Concentration ReadProduct
open scoped Classical BigOperators

noncomputable section

variable {X I : Type*} [Fintype X] {f : X → ℝ} {a : ℝ} {P Q : X → Prop}

def prob (P : X → Prop) := 𝔼 x, hit (P x)

def selected (P : X → Prop) (f : X → ℝ) (σ : Equiv.Perm X) :=
  𝔼 x, hit (P x) * f (σ x)

def tail (P : X → Prop) (f : X → ℝ) (a : ℝ) :=
  prob P * a + 𝔼 x, max (f x - a) 0

def Quantile (P : X → Prop) (f : X → ℝ) (a : ℝ) :=
  prob (fun x => a < f x) ≤ prob P ∧ prob P ≤ prob (fun x => a ≤ f x)

theorem prob_card (P : X → Prop) :
    prob P = ((univ.filter P).card : ℝ) / Fintype.card X := by
  simp only [prob,Fintype.expect_eq_sum_div_card,hit,← sum_filter,sum_const,nsmul_eq_mul,
    mul_one]

theorem selected_le (P : X → Prop) (f : X → ℝ) (σ : Equiv.Perm X) (a : ℝ) :
    selected P f σ ≤ tail P f a := by
  have he (x) (_ : x ∈ univ) :
      hit (P x) * f (σ x) ≤ hit (P x) * a + max (f (σ x) - a) 0 := by
    by_cases h : P x
    · rw [hit_true h,one_mul,one_mul];linarith [le_max_left (f (σ x) - a) 0]
    simp [h]
  have hh := expect_le_expect he
  rw [expect_add_distrib,← expect_mul] at hh
  exact hh.trans_eq (congrArg (_ + ·) (Fintype.expect_equiv σ
    (fun x => max (f (σ x) - a) 0) (fun x => max (f x-a) 0) (fun x => rfl)))

variable [Nonempty X]

theorem prob_le : prob P ≤ prob Q ↔ (univ.filter P).card ≤ (univ.filter Q).card := by
  rw [prob_card,prob_card,div_le_div_iff_of_pos_right (by exact_mod_cast Fintype.card_pos (α := X))]
  exact_mod_cast Iff.rfl

theorem Quantile.sort (h : Quantile P f a) :
    ∃ σ : Equiv.Perm X, ∀ x, (a < f (σ x) → P x) ∧ (P x → a ≤ f (σ x)) := by
  obtain ⟨S,hl,hr,hc⟩ := exists_subsuperset_card_eq
    (show (univ.filter fun x => a < f x) ⊆ (univ.filter fun x => a ≤ f x) from
      fun _ hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.le⟩)
    (prob_le.mp h.1) (prob_le.mp h.2)
  let e : ↥(univ.filter P) ≃ ↥S := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hc.symm)
  refine ⟨e.extendSubtype,fun x => ⟨fun h => ?_,fun h => ?_⟩⟩
  · by_contra hn
    exact e.extendSubtype_not_mem x (fun he => hn (mem_filter.mp he).2)
      (hl (mem_filter.mpr ⟨mem_univ _,h⟩))
  exact (mem_filter.mp (hr (e.extendSubtype_mem x (mem_filter.mpr ⟨mem_univ _,h⟩)))).2

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
