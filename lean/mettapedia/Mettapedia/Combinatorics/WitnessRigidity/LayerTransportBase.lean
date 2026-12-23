import Mettapedia.Combinatorics.WitnessRigidity.PairedTransportStructure

/-!
# Two opposite shifts on triples isolate the signed mass of each layer
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport ObservationLaw
open scoped Classical


abbrev Level (n : ℕ) := Fin (n+1)
abbrev World (n : ℕ) := Level n × Bool × Fin 3

variable {n : ℕ}

def shift (i : Fin 3) (z : World n) :=
  (z.1, if z.2.1 then z.2.2 else z.2.2 + i)

def change (p q : World n → ℝ) (l : Level n) (b : Bool) (x : Fin 3) :=
  p (l,b,x) - q (l,b,x)

def Flat (p q : World n → ℝ) :=
  ∀ l b x, change p q l b x =
    if b then - change p q l false 0 else change p q l false 0

theorem shift_mass (p : World n → ℝ) (i : Fin 3) (l : Level n) (x : Fin 3) :
    mass p (shift i) (l,x) = p (l,false,x-i) + p (l,true,x) := by
  simp only [mass,Fintype.sum_prod_type,shift,Prod.mk.injEq]
  rw [sum_eq_single l]
  · simp [← eq_sub_iff_add_eq]
    try ring
  · intro l' _ hne
    simp [hne]
  simp

variable {p q : World n → ℝ}

theorem shift_change (i : Fin 3) :
    Equal p q (shift i) (shift i) ↔
      ∀ l x, change p q l false x = -change p q l true (x+i) := by
  constructor
  · intro h l x
    have hh := h (l,x+i)
    rw [shift_mass,shift_mass,add_sub_cancel_right] at hh
    unfold change
    linarith
  rintro h ⟨l,x⟩
  have hh := h l (x-i)
  rw [sub_add_cancel] at hh
  unfold change at hh
  rw [shift_mass,shift_mass]
  linarith

theorem two_shifts :
    Equal p q (shift 1) (shift 1) ∧ Equal p q (shift 2) (shift 2) ↔ Flat p q := by
  rw [shift_change,shift_change]
  constructor
  · rintro ⟨h₁,h₂⟩ l b x
    have a := h₁ l 0
    have b' := h₁ l 1
    have c := h₁ l 2
    have d := h₂ l 0
    have e := h₂ l 1
    change change p q l false 0 = -change p q l true 1 at a
    change change p q l false 1 = -change p q l true 2 at b'
    change change p q l false 2 = -change p q l true 0 at c
    change change p q l false 0 = -change p q l true 2 at d
    change change p q l false 1 = -change p q l true 0 at e
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 by revert x; decide) with rfl|rfl|rfl <;>
      cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> linarith
  intro h
  have hh (i : Fin 3) (l : Level n) (x : Fin 3) :
      change p q l false x = -change p q l true (x+i) := by
    rw [h l true (x+i)]
    simpa using h l false x
  exact ⟨hh 1,hh 2⟩

end Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
