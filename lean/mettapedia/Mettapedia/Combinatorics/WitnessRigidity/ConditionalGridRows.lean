import Mettapedia.Combinatorics.WitnessRigidity.ConditionalGridSpectrum

/-!
# The order-independent condition forbidding a two-unit change
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ConditionalGrid
open Finset JointTest ThreePoint
open scoped Classical

variable {X : Type*} [Lattice X]
variable {f g : X → ℝ} {x y : X}

noncomputable section

variable {U V : Type*} [LinearOrder U] [LinearOrder V]
variable {C S : U × V → Prop} {a b : ℝ}

def box (C : U × V → Prop) (x u : U) (y v : V) :=
  bit C (x,y) + bit C (u,v) - (bit C (x,v) + bit C (u,y))

def Nested (C : U × V → Prop) :=
  ∀ x u, (∀ y, C (x,y) → C (u,y)) ∨ (∀ y, C (u,y) → C (x,y))

theorem Small.neg {d : ℝ} (hd : Small d) : Small (-d) := by
  rcases hd with rfl|rfl|rfl <;> norm_num [Small]

omit [LinearOrder U] [LinearOrder V] in
theorem nested_iff : Nested C ↔ ∀ x u y v, Small (box C x u y v) := by
  constructor
  · intro hn x u y v
    unfold box Small bit
    rcases hn x u with h|h <;> split_ifs <;> first | norm_num1; done | grind
  intro h x u
  by_contra! hn
  obtain ⟨⟨y,hx,hu⟩,⟨v,hv,hw⟩⟩ := hn
  have he := h x u y v
  norm_num [Small,box,bit,hx,hu,hv,hw] at he

theorem mild_iff : Mild C ↔ Nested C := by
  rw [nested_iff]
  constructor
  · intro h x u y v
    have h₀ := h (x,v) (u,y)
    have h₁ := (h (x,y) (u,v)).neg
    rcases le_total x u with hx|hx <;> rcases le_total y v with hy|hy
    · simpa [change,box,Prod.inf_def,Prod.sup_def,inf_eq_left.mpr hx,sup_eq_right.mpr hx,
        inf_eq_right.mpr hy,sup_eq_left.mpr hy] using h₀
    · simpa [change,box,Prod.inf_def,Prod.sup_def,inf_eq_left.mpr hx,sup_eq_right.mpr hx,
        inf_eq_right.mpr hy,sup_eq_left.mpr hy] using h₁
    · simpa [change,box,Prod.inf_def,Prod.sup_def,inf_eq_right.mpr hx,sup_eq_left.mpr hx,
        inf_eq_left.mpr hy,sup_eq_right.mpr hy,add_comm] using h₁
    · simpa [change,box,Prod.inf_def,Prod.sup_def,inf_eq_right.mpr hx,sup_eq_left.mpr hx,
        inf_eq_left.mpr hy,sup_eq_right.mpr hy,add_comm] using h₀
  rintro h ⟨x,y⟩ ⟨u,v⟩
  have h₀ := (h x u y v).neg
  rcases le_total x u with hx|hx <;> rcases le_total y v with hy|hy
  · simp [change,Small,Prod.inf_def,Prod.sup_def,inf_eq_left.mpr hx,sup_eq_right.mpr hx,
      inf_eq_left.mpr hy,sup_eq_right.mpr hy]
  · simpa [change,box,Prod.inf_def,Prod.sup_def,inf_eq_left.mpr hx,sup_eq_right.mpr hx,
      inf_eq_right.mpr hy,sup_eq_left.mpr hy] using h₀
  · simpa [change,box,Prod.inf_def,Prod.sup_def,inf_eq_right.mpr hx,sup_eq_left.mpr hx,
      inf_eq_left.mpr hy,sup_eq_right.mpr hy,add_comm] using h₀
  · simp [change,Small,Prod.inf_def,Prod.sup_def,inf_eq_right.mpr hx,sup_eq_left.mpr hx,
      inf_eq_right.mpr hy,sup_eq_left.mpr hy,add_comm]

theorem rectangle (P : U → Prop) (Q : V → Prop) : Mild (fun z : U × V => P z.1 ∧ Q z.2) := by
  apply mild_iff.mpr
  intro x u
  by_cases hx : P x
  · exact .inr fun _ h => ⟨hx,h.2⟩
  · exact .inl fun _ h => (hx h.1).elim

end

end Mettapedia.Combinatorics.WitnessRigidity.ConditionalGrid
