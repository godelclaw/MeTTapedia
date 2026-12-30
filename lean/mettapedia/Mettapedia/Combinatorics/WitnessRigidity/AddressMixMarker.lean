import Mettapedia.Combinatorics.WitnessRigidity.AddressMixBits

/-!
# Rigidity of the marked address table under translations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead
open scoped Classical

noncomputable section

abbrev Addr (X : Type) := 𝔽 × 𝔽 × X

variable {X : Type} [AddCommGroup X] {x y : Bits X} {a b : Addr X}

def value {X : Type} [Zero X] (x : Bits X) (p : Addr X) : Bool :=
  if p.1 = 0 then
    if p.2.1 = 0 then x p.2.2 else decide (p.2.2 = 0)
  else decide (p.2.1 ≠ 0)

def yes (X : Type) [Zero X] : Addr X := (1,1,0)

def no (X : Type) [Zero X] : Addr X := (1,0,0)

theorem hit {X : Type} [Zero X] (x : Bits X) : value x (yes X) = true := by simp [value,yes]

theorem miss {X : Type} [Zero X] (x : Bits X) : value x (no X) = false := by simp [value,no]

theorem cases₂ (t : 𝔽) : t = 0 ∨ t = 1 := by decide +revert

theorem shift [Nontrivial X] (h : ∀ p : Addr X, value x p = value y (p + a)) :
    a = 0 ∧ x = y := by
  obtain ⟨u,v,w⟩ := a
  obtain ⟨z,hz⟩ := exists_ne (0 : X)
  have he : (1:𝔽)+1 = 0 := by decide
  rcases cases₂ u with rfl|rfl <;> rcases cases₂ v with rfl|rfl
  · have hh := h (0,1,0)
    have hw : w = 0 := by simpa [value] using hh
    subst w
    refine ⟨rfl,?_⟩
    funext j
    simpa [value] using h (0,0,j)
  · have hh := h (1,0,0)
    simp [value] at hh
  · have hh := h (0,1,z)
    simp [value,hz] at hh
  · have hh := h (0,1,0)
    simp [value,he] at hh

theorem rigid [Nontrivial X] (h : ∀ p, value x (a+p) = value y (b+p)) : a = b ∧ x = y := by
  have hh : ∀ p, value x p = value y (p + (b-a)) := by
    intro p
    have := h (p-a)
    rwa [show a+(p-a) = p by abel,show b+(p-a) = p+(b-a) by abel] at this
  obtain ⟨he,hx⟩ := shift hh
  exact ⟨(sub_eq_zero.mp he).symm,hx⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
