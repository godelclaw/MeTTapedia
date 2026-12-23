import MettapediaFourColor.LocalPortRibbonParity
import MettapediaFourColor.LocalPortSpacing

/-!
# Two responses to the same separating cut

Start at the edge from 1 to 2. On the arc containing the initial
slot, either exchange 2 with 3, or exchange 0 with 1. Both options
lift to sequences of whole components in the actual exterior.
-/
namespace FourColor.Augment.Local.Port.Wheel.Ribbon
open Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {n : ℕ} {a x y : ℕ → Ink} {u v : Ink}
open Fin.NatCast
variable {k : ℕ} [NeZero k] {w : Word k} {j : Fin k}

def low (t : Ink) := if t = 0 then ink 1 else if t = ink 1 then 0 else t

def act (f : Ink → Ink) (j : Fin k) (w : Word k) : Word k :=
  fun i => if between 1 j i then w i else f (w i)

theorem legal (w : Word k) (j : Fin k) {f : Ink → Ink} (use : f = swap ∨ f = low) :
    Dual.Fits w (act f j w) (ink 1) 1 j 1 j := by
  have move : ∀ t, f t = t ∨ f t = t + ink 1 := by
    rcases use with rfl|rfl <;> decide +kernel
  have same : ∀ c d, bit (ink 1) c = bit (ink 1) d → f c ≠ c → f d ≠ d := by
    rcases use with rfl|rfl <;> decide +kernel
  constructor
  · intro i
    unfold act
    split
    · exact .inl rfl
    exact move _
  intro i l yes no eq side _
  unfold act at yes no
  by_cases h : between 1 j i
  · exact yes (ite_eq_left h)
  rw [ite_eq_right h] at yes
  rw [ite_eq_right (mt side.mpr h)] at no
  exact same _ _ eq yes no

structure Named (w : Word k) : Prop where
  length : 4 ≤ k
  zero : w 0 = 0
  one : w 1 = ink 1
  two : w 2 = ink 2
  three : w 3 = 0

theorem Named.turn (p : Named w) : Turn w (ink 1) 1 := by
  unfold Turn
  rw [one_add_one_eq_two,p.one,p.two]
  decide +kernel

theorem returns (p : Named w) (e : GoodEnd w (ink 1) 1 j) : 1 < j := by
  have d := p.length
  have pos : j ≠ 0 := by
    intro eq
    have t := e.2
    unfold Turn at t
    rw [eq,zero_add,p.zero,p.one] at t
    exact t (by decide +kernel)
  have f : (1 : Fin k).val = 1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
  have g : j.val ≠ 1 := fun h => e.1 (Fin.ext (h.trans f.symm))
  have b : j.val ≠ 0 := fun h => pos (Fin.ext h)
  change 1 % k < j.val
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem inside (p : Named w) (lt : (1 : Fin k) < j) : between 1 j 2 := by
  have d := p.length
  have one : (1 : Fin k).val = 1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
  have two : (2 : Fin k).val = 2 := by
    change 2 % k = 2
    exact Nat.mod_eq_of_lt (by omega)
  exact Or.inl (by omega)

theorem fresh (p : Named w) (lt : (1 : Fin k) < j) : Named (act swap j w) := by
  refine ⟨p.length,?_,?_,?_,?_⟩
  · rw [act,p.zero]
    split <;> decide +kernel
  · rw [act,p.one]
    split <;> decide +kernel
  · rw [act,ite_eq_left (inside p lt),p.two]
  rw [act,p.three]
  split <;> decide +kernel

theorem lift {P : Word k → Prop} (p : Named w)
    (test : ∀ j : Fin k, 1 < j → P w ∨ P (act swap j w) ∨ P (act low j w)) :
    Reaches P w := by
  intro W _ H z div q ok eq
  subst w
  obtain ⟨i,ne,t,h⟩ := div q (ink 1) 1 p.turn
  have apply_move {f : Ink → Ink} (use : f = swap ∨ f = low)
      (g : P (act f i (q ∘ z))) : ∃ q', Vertex.Route H q q' ∧ P (q' ∘ z) := by
    obtain ⟨v,path,r⟩ := Dual.realize ok (by decide +kernel : ink 1 ≠ 0) h h (legal _ _ use)
    exact ⟨v,path,r.symm ▸ g⟩
  rcases test i (returns p ⟨ne,t⟩) with a|b|c
  · exact ⟨q,.refl,a⟩
  · exact apply_move (.inl rfl) b
  exact apply_move (.inr rfl) c

end
end FourColor.Augment.Local.Port.Wheel.Ribbon
