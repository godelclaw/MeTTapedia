import Mettapedia.Combinatorics.WitnessRigidity.ThreePointBasis

/-!
# Minimum observations on finite products of arbitrary chains
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
open Finset JointTest LinearBudget
open scoped Classical

variable {X I : Type*} [Lattice X]
variable {f : X → ℝ} {x y z : X}

noncomputable section

variable {J : Type*} {B : J → Type*} [∀ i, LinearOrder (B i)] [∀ i, OrderBot (B i)]

/-- Total mass and one tail probability for every nonminimum level. -/
abbrev Tails (B : J → Type*) [∀ i, LinearOrder (B i)] [∀ i, OrderBot (B i)] :=
  Option (Σ i, {t : B i // t ≠ ⊥})

def observe : Tails B → (∀ i, B i) → ℝ
  | none => 1
  | some ⟨i,t⟩ => bit (fun x => t.val ≤ x i)

theorem observe_modular (j : Tails B) : Modular (observe j) := by
  rintro x y
  rcases j with _|⟨i,t⟩
  · rfl
  · exact unary (bit (t.val ≤ ·)) (x i) (y i)

def coordinate (j : Tails B) : ∀ i, B i :=
  match j with
  | none => ⊥
  | some ⟨i,t⟩ => Function.update ⊥ i t.val

theorem coordinate_le (j : Tails B) (x : ∀ i, B i) :
    coordinate j ≤ x ↔ observe j x = 1 := by
  rcases j with _|⟨i,t⟩
  · simp [coordinate,observe]
  · simp only [coordinate,observe,bit,ite_eq_left_iff,zero_ne_one,imp_false,not_not]
    constructor
    · intro h
      simpa using h i
    · intro h k
      by_cases he : k = i
      · subst k
        simpa
      · simp [Function.update_of_ne he]

theorem coordinate_inj : Function.Injective (coordinate (B := B)) := by
  have one (i : J) (t : {a : B i // a ≠ ⊥}) :
      coordinate (B := B) (some ⟨i,t⟩) ≠ ⊥ := by
    intro he
    exact t.property (by simpa [coordinate] using congrFun he i)
  rintro (_|⟨i,t⟩) (_|⟨k,s⟩) hh
  · rfl
  · exact (one _ _ hh.symm).elim
  · exact (one _ _ hh).elim
  by_cases he : i = k
  · subst k
    have hu : t = s := Subtype.ext (by simpa [coordinate] using congrFun hh i)
    rw [hu]
  · exact (t.property (by simpa [coordinate,he] using congrFun hh i)).elim

theorem coordinate_prime (j : Tails B) : Prime (coordinate j) := by
  intro x y he
  rw [coordinate_le] at he ⊢
  rw [coordinate_le]
  rcases j with _|⟨i,t⟩
  · exact .inl rfl
  simp [observe,bit] at he ⊢
  exact or_iff_not_imp_left.mpr fun hn => he (lt_of_not_ge hn)

variable [Fintype J] [∀ i, Fintype (B i)]

theorem observe_exact : Exact (observe (B := B)) := by
  refine fun _ => iff_test observe_modular ?_
  intro p q hp hq hs ht he
  apply recovered hp hq hs ht _ (he none)
  intro x y hn
  obtain ⟨i,hi⟩ : ∃ i, ¬ x i ≤ y i := by
    by_contra! h
    exact hn h
  have hx : x i ≠ ⊥ := fun h => hi (h.le.trans bot_le)
  exact ⟨fun z => x i ≤ z i,fun a b ha hb => hb.trans (ha i),le_rfl,hi,he (some ⟨i,x i,hx⟩)⟩

theorem tails_card :
    Fintype.card (Tails B) = 1 + ∑ i, (Fintype.card (B i) - 1) := by
  have hh (i : J) : Fintype.card {b : B i // b ≠ ⊥} = Fintype.card (B i) - 1 := by
    simp
  simp [Tails,Fintype.card_sigma,hh,add_comm]

theorem observe_minimum [Fintype I] {A : I → (∀ i, B i) → ℝ} (h : Exact A) :
    1 + ∑ i, (Fintype.card (B i) - 1) ≤ Fintype.card I := by
  rw [← tails_card]
  apply le_trans _ (minimum h)
  exact Fintype.card_le_of_injective (fun j => ⟨coordinate j,coordinate_prime j⟩)
    (fun _ _ he => coordinate_inj (congrArg Subtype.val he))

end

end Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
