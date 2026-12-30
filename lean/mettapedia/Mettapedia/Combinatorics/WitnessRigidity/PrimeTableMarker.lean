import Mettapedia.Combinatorics.WitnessRigidity.WalkMixPowers

/-!
# A translation-rigid address table with no parity coordinate
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
open Finset CrossRead
open scoped Classical

noncomputable section

variable {p : ℕ}

abbrev Addr (p : ℕ) := ZMod p × ZMod p

def value (x : Bits (ZMod p)) (a : Addr p) : Bool :=
  if a.1 = 0 then x a.2 else if a.1 = 1 then decide (a.2 = 0) else decide (a.1 = 2)

theorem numerals (hp : 3 < p) :
    (1:ZMod p) ≠ 0 ∧ (2:ZMod p) ≠ 0 ∧ (3:ZMod p) ≠ 0 ∧
    (2:ZMod p) ≠ 1 ∧ (3:ZMod p) ≠ 1 ∧ (3:ZMod p) ≠ 2 := by
  have he (n : ℕ) (hn : 0 < n) (hl : n < p) : (n : ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff n p).not.mpr (Nat.not_dvd_of_pos_of_lt hn hl)
  have h₁ : (1:ZMod p) ≠ 0 := by simpa using he 1 (by decide) (by omega)
  have h₂ : (2:ZMod p) ≠ 0 := by simpa using he 2 (by decide) (by omega)
  have h₃ : (3:ZMod p) ≠ 0 := by simpa using he 3 (by decide) hp
  refine ⟨h₁,h₂,h₃,fun h => h₁ ?_,fun h => h₂ ?_,fun h => h₁ ?_⟩ <;> linear_combination h

theorem hit (hp : 3 < p) (x : Bits (ZMod p)) (t : ZMod p) :
    value x (2,t) = true := by
  obtain ⟨_,h₂,_,ha,_⟩ := numerals hp
  simp [value,h₂,ha]

theorem miss (hp : 3 < p) (x : Bits (ZMod p)) (t : ZMod p) :
    value x (3,t) = false := by
  obtain ⟨_,_,h₃,_,hb,hc⟩ := numerals hp
  simp [value,h₃,hb,hc]

variable {x y : Bits (ZMod p)} {a b : Addr p}

theorem shift (hp : 3 < p) (h : ∀ t, value x t = value y (t+a)) :
    a = 0 ∧ x = y := by
  obtain ⟨i,j⟩ := a
  obtain ⟨h₁,h₂,h₃,ha,hb,hc⟩ := numerals hp
  have hi : i = 0 := by
    have hh := h (2,1-j)
    rw [hit hp] at hh
    by_cases hz : 2+i = 0
    · have he := h (1,0)
      have hs : 1+i ≠ 0 := fun h => h₁ (by linear_combination hz - h)
      have ht : 1+i ≠ 1 := fun h => h₂ (by linear_combination hz - h)
      have hu : 1+i ≠ 2 := fun h => h₃ (by linear_combination hz - h)
      simp [value,h₁,hs,ht,hu] at he
    by_cases he : 2+i = 1
    · simp [value,he,h₁] at hh
    simpa [value,hz,he] using hh
  subst i
  have hh := h (1,0)
  have hj : j = 0 := by simpa [value,h₁] using hh
  subst j
  refine ⟨rfl,?_⟩
  funext k
  simpa [value] using h (0,k)

theorem rigid (hp : 3 < p) (h : ∀ t, value x (a+t) = value y (b+t)) :
    a = b ∧ x = y := by
  have hh : ∀ t, value x t = value y (t+(b-a)) := by
    intro t
    have := h (t-a)
    rwa [show a+(t-a) = t by abel,show b+(t-a) = t+(b-a) by abel] at this
  obtain ⟨he,hx⟩ := shift hp hh
  exact ⟨(sub_eq_zero.mp he).symm,hx⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
