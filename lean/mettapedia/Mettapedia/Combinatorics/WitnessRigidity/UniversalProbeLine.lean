import Mettapedia.Combinatorics.WitnessRigidity.LocalProbeSharp

/-!
# Vanishing on three points of an affine line
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
open scoped Classical
open Finset Cross Cross.Ternary Turn LocalProbe
variable {I Y : Type*} [DecidableEq I] [AddCommGroup Y] [Module F Y]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {x : Word I} {i j : I}

/-- Over three trits the union of two proper affine zero sets misses a point. -/
theorem line {a b u v : Y}
    (h : ∀ t : F, a + t • u = 0 ∨ b + t • v = 0) :
    (a = 0 ∧ u = 0) ∨ (b = 0 ∧ v = 0) := by
  have p := h 0
  have q := h 1
  have r := h (-1)
  simp only [zero_smul,add_zero,one_smul,neg_one_smul] at p q r
  have two {x y : Y} (s : x + y = 0) (t : x + -y = 0) : x = 0 ∧ y = 0 := by
    have e : y = -y := add_left_cancel (s.trans t.symm)
    have z : y = 0 := no_two (eq_neg_iff_add_eq_zero.mp e)
    exact ⟨by simpa [z] using s,z⟩
  rcases p with e|e
  · subst a
    rcases q with g|g
    · exact Or.inl ⟨rfl,by simpa using g⟩
    rcases r with f|f
    · exact Or.inl ⟨rfl,by simpa using f⟩
    exact Or.inr (two g f)
  subst b
  rcases q with g|g
  · rcases r with f|f
    · exact Or.inl (two g f)
    exact Or.inr ⟨rfl,by simpa using f⟩
  exact Or.inr ⟨rfl,by simpa using g⟩

theorem along (n : j ≠ i) (h : ∀ t : F, ¬active L B i (rise x j t)) :
    (D L B x i = 0 ∧ crossTerm B (upright j) (upright i) = 0) ∨
    (A L B x i = 0 ∧ R B x i j = 0) := by
  apply line
  intro t
  by_contra! e
  apply h t
  simpa only [active,rise_D,rise_A,n.symm,↓reduceIte,add_zero] using e

end Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
