import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionCovering

/-!
# Exact success criteria for random and approximate recovery of the response vector
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies
variable {I : Type} [Fintype I] {V A B : Finset (Finset I)}
variable {i x y : I} {d : ℕ} {u : Bool}
variable {C : Family I I} {t : ℕ}
variable {M : Type} [Fintype M]
variable [Nonempty M] {s : ℝ} {a b : I → Bool}


def diffSet (a b : I → Bool) := univ.filter fun i => a i ≠ b i
def closeWord (t : ℕ) (a b : I → Bool) := (diffSet a b).card ≤ t

def flipWord (a : I → Bool) : (I → Bool) ≃ (I → Bool) where
  toFun w i := xor (a i) (w i)
  invFun w i := xor (a i) (w i)
  left_inv w := by funext i; dsimp only; cases a i <;> cases w i <;> rfl
  right_inv w := by funext i; dsimp only; cases a i <;> cases w i <;> rfl

theorem flip_diff (a b w : I → Bool) : diffSet (flipWord a w) b = diffSet a (flipWord b w) := by
  ext i
  simp only [diffSet,mem_filter,mem_univ,true_and]
  change xor (a i) (w i) ≠ b i ↔ a i ≠ xor (b i) (w i)
  cases a i <;> cases b i <;> cases w i <;> decide

def translateWords (t : ℕ) : Shuffle (closeWord (I := I) t) where
  mix := flipWord
  back w z := flipWord z w
  sound y w z h := by
    unfold closeWord at h ⊢
    rwa [flip_diff] at h

theorem zero_error : closeWord (I := I) 0 = Eq := by
  funext a b
  apply propext
  simp [closeWord,diffSet,Finset.filter_eq_empty_iff,funext_iff]

theorem coverage_iff (C : Family I I) (h : C.label = id) (t : ℕ) :
    Protocol Minimum (bit C.weight) joint M
      (Reliable (closeWord (I := I) t) (uniformMass (I → Bool)) s) ↔
      Attain M (closeWord (I := I) t) s :=
  (translateWords t).sharp (C.section_of_grid h)

theorem chance (C : Family I I) (h : C.label = id) :
    Protocol Minimum (bit C.weight) joint M
      (Reliable (@Eq (I → Bool)) (uniformMass (I → Bool)) s) ↔
      s ≤ 1 ∧ (2 : ℝ)^Fintype.card I*s ≤ Fintype.card M := by
  have hh := coverage_iff (M := M) (s := s) C h 0
  rw [zero_error,exact_chance] at hh
  simpa [Fintype.card_fun] using hh

omit [Nonempty M] in
theorem any_seed {Ω : Type} [Fintype Ω] (C : Family I I) (h : C.label = id)
    (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (ht : ∑ w, p w = 1)
    (hs : Protocol Minimum (bit C.weight) joint M (Reliable (@Eq (I → Bool)) p s)) :
    s ≤ 1 ∧ (2 : ℝ)^Fintype.card I*s ≤ Fintype.card M := by
  have he := exact_chance.mp ((C.section_of_grid h).bound _ p hp ht s hs)
  simpa [Fintype.card_fun] using he

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
