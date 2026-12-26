import Mettapedia.Combinatorics.WitnessRigidity.PowerElementaryDegrees

/-!
# How the two local shapes compose
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PowerElementary
open Finset PrefixRank
open scoped Classical

variable {n m q k r : ℕ}

variable (u : Fin m → ℕ) (v : Fin q → ℕ)

theorem mass_append : mass (Fin.append u v) = mass u + mass v := by
  rw [mass,Fin.sum_univ_add]
  simp [mass]

theorem plain_append : Plain (Fin.append u v) ↔ Plain u ∧ Plain v := by
  unfold Plain
  rw [Fin.forall_fin_add]
  simp only [Fin.append_left,Fin.append_right]

theorem high_append : High r (Fin.append u v) ↔
    (High r u ∧ Plain v) ∨ (Plain u ∧ High r v) := by
  constructor
  · rintro ⟨j,⟨peak,h⟩,big⟩
    cases j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left] at peak big
      left
      refine ⟨⟨j,⟨peak,?_⟩,big⟩,?_⟩
      · intro i ne
        simpa only [Fin.append_left] using h (Fin.castAdd q i) (by simp [Fin.ext_iff] at *; omega)
      · intro i
        simpa only [Fin.append_right] using h (Fin.natAdd m i) (by simp [Fin.ext_iff] at *; omega)
    | right j =>
      simp only [Fin.append_right] at peak big
      right
      refine ⟨?_,⟨j,⟨peak,?_⟩,big⟩⟩
      · intro i
        simpa only [Fin.append_left] using h (Fin.castAdd q i) (by simp [Fin.ext_iff] at *; omega)
      · intro i ne
        simpa only [Fin.append_right] using h (Fin.natAdd m i) (by simp [Fin.ext_iff] at *; omega)
  · rintro (⟨⟨j,⟨peak,h⟩,big⟩,p⟩|⟨p,⟨j,⟨peak,h⟩,big⟩⟩)
    · refine ⟨Fin.castAdd q j,⟨by simpa only [Fin.append_left],?_⟩,
        by simpa only [Fin.append_left]⟩
      intro i ne
      cases i using Fin.addCases with
      | left i => rw [Fin.append_left]; exact h i (fun e => ne (by rw [e]))
      | right i => rw [Fin.append_right]; exact p i
    · refine ⟨Fin.natAdd m j,⟨by simpa only [Fin.append_right],?_⟩,
        by simpa only [Fin.append_right]⟩
      intro i ne
      cases i using Fin.addCases with
      | left i => rw [Fin.append_left]; exact p i
      | right i => rw [Fin.append_right]; exact h i (fun e => ne (by rw [e]))

theorem exponent_append {D : ℕ} (a : Word (Powers D) m) (b : Word (Powers D) q) :
    ⇑(exponent (Fin.append a b)) = Fin.append (⇑(exponent a)) (⇑(exponent b)) := by
  funext i
  rw [exponent_apply]
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left,Fin.append_left]; rfl
  | right i => rw [Fin.append_right,Fin.append_right]; rfl

theorem shape_unique {a b : Bool} (ha : Shape r u a) (hb : Shape r u b) : a = b := by
  cases a <;> cases b
  · rfl
  · exact ((show High r u from hb).not_plain ha).elim
  · exact ((show High r u from ha).not_plain hb).elim
  · rfl

end Mettapedia.Combinatorics.WitnessRigidity.PowerElementary
