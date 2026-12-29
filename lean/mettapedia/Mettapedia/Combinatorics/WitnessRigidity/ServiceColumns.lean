import Mettapedia.Combinatorics.WitnessRigidity.ServiceTrim

/-!
# Projecting a list of edited product columns onto single-copy offers
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {Z : Type*} {n : ℕ} {a b : Fin n → Z} {k : ℚ} {w : Z → ℚ}
variable {A B : Z → Z → Prop} {E : Fin n → Finset Z}

/-- Each column is unchanged or uses its extra matches on one coordinate. -/
abbrev Policy (n : ℕ) (Z : Type*) := (Fin n → Z) → Option (Fin n)

def stepAt (A B : Z → Z → Prop) (σ : Policy n Z) (a b : Fin n → Z) :=
  ∀ i, A (a i) (b i) ∨ σ b = some i ∧ B (a i) (b i)

def Drops (A B : Z → Z → Prop) (w : Z → ℚ) (k : ℚ) (σ : Policy n Z) :=
  ∃ a b, k < weight n w a ∧ weight n w b < k ∧ Relation.ReflTransGen (stepAt A B σ) a b

def Pattern (A B : Z → Z → Prop) (w : Z → ℚ) (k : ℚ) (E : Fin n → Finset Z) :=
  ∃ a b, k < weight n w a ∧ weight n w b < k ∧ ∀ i, pathOn A B (E i) (a i) (b i)

variable [Fintype Z] {σ : Policy n Z}

def edits (σ : Policy n Z) := univ.filter (fun t => σ t ≠ none)

def charges (σ : Policy n Z) (i : Fin n) :=
  ((edits σ).filter (fun t => σ t = some i)).image (fun t => t i)

theorem charge (σ : Policy n Z) : (∑ i, (charges σ i).card) ≤ (edits σ).card := by
  calc
    _ ≤ ∑ i, ((edits σ).filter fun t => σ t = some i).card := sum_le_sum fun _ _ => card_image_le
    _ = (edits σ).card := by
      simp only [card_filter]
      rw [sum_comm]
      suffices hh : ∀ t ∈ edits σ, (∑ i, if σ t = some i then 1 else 0 : ℕ) = 1 by
        rw [sum_congr rfl hh]
        simp
      intro t ht
      cases hj : σ t with
      | none => exact ((mem_filter.mp ht).2 hj).elim
      | some j => simp

theorem project {σ : Policy n Z} (hd : Drops A B w k σ) :
    Pattern A B w k (charges σ) := by
  obtain ⟨x,y,hx,hy,hp⟩ := hd
  refine ⟨x,y,hx,hy,?_⟩
  clear hy
  induction hp with
  | refl => exact fun _ => Relation.ReflTransGen.refl
  | @tail z t _ h ih =>
    intro i
    refine Relation.ReflTransGen.tail (ih i) ((h i).imp_right fun hh => ⟨?_,hh.2⟩)
    exact mem_image.mpr ⟨t,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,by simp [hh.1]⟩,hh.1⟩,rfl⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
