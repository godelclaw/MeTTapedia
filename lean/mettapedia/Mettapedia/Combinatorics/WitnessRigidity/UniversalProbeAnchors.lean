import Mettapedia.Combinatorics.WitnessRigidity.UniversalProbeLine

/-!
# The three constant words used as centres
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
open scoped Classical
open Finset Cross Cross.Ternary Turn LocalProbe
variable {I Y : Type*} [DecidableEq I] [AddCommGroup Y] [Module F Y]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {x : Word I} {i j : I}

def anchor (z : F × F) : Word I := fun _ => z

def chosen (z : F × F) : Prop := z = (0,1) ∨ z = (1,0) ∨ z = (0,-1)

omit [DecidableEq I] in
theorem chosen.sign {z : F × F} (e : chosen z) : signs (anchor z : Word I) := by
  intro i
  rcases e with rfl|rfl|rfl <;> simp [anchor]

/-- At each of three anchors test all vertical lines and each single sign change.
Also test the six constant sign words. -/
structure Pass (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y) : Prop where
  constant : ∀ z : F × F, z.1 + z.2 ≠ 0 → ∀ i, ¬active L B i (anchor z)
  vertical : ∀ z, chosen z → ∀ j t i, ¬active L B i (rise (anchor z) j t)
  change : ∀ z, chosen z → ∀ j i, ¬active L B i (act (j,true) (anchor z))

theorem radial_sum (B : Word I →ₗ[F] Word I →ₗ[F] Y) (i j : I) :
    R B (anchor (1,0)) i j = crossTerm B (horizontal i) (upright j) +
      crossTerm B (upright i) (upright j) := by
  have r : ray (anchor (1,0)) i = horizontal i + upright i := by
    funext k
    by_cases h : k = i <;> simp [ray,anchor,horizontal,upright,h]
  rw [R,r]
  simp only [crossTerm,map_add,LinearMap.add_apply]
  abel

theorem Pass.vertical_pair (p : Pass L B) (n : j ≠ i) :
    crossTerm B (upright j) (upright i) = 0 := by
  by_contra v
  have h : crossTerm B (horizontal i) (upright j) = 0 :=
    ((along n (x := anchor (0,1)) (fun t => p.vertical _ (Or.inl rfl) _ t _)).resolve_left
      (fun a => v a.2)).2
  have g := ((along n (x := anchor (1,0)) (fun t => p.vertical _ (Or.inr (Or.inl rfl)) _ t _)).resolve_left
    (fun a => v a.2)).2
  rw [radial_sum,h,zero_add] at g
  exact v (by simpa only [crossTerm,add_comm] using g)

end Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
