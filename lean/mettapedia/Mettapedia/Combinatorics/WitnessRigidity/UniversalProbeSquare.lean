import Mettapedia.Combinatorics.WitnessRigidity.UniversalProbeDimension

/-!
# Hiding a square from first derivatives on an affine hyperplane
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
open scoped Classical
open Finset Cross Cross.Ternary Turn LocalProbe
variable {I : Type*} [DecidableEq I] {a : F} {f : Word I →ₗ[F] F} {i : I} {x : Word I}

abbrev Output (I : Type*) := (I → F) × F

def scalar (z w : F × F) := z.1 * w.1 - (z.1+z.2)*(w.1+w.2)

def offset (I : Type*) (a : F) : Output I := (0, a^2)

def slope (a : F) (f : Word I →ₗ[F] F) : Word I →ₗ[F] Output I where
  toFun x := (0, 2*a*f x)
  map_add' x y := by simp [mul_add]
  map_smul' t x := by
    ext <;> simp
    ring

def form (f : Word I →ₗ[F] F) : Word I →ₗ[F] Word I →ₗ[F] Output I :=
  LinearMap.mk₂ F (fun x y => ((fun i => scalar (x i) (y i)),f x * f y))
    (by intros; ext <;> simp [scalar] <;> ring)
    (by intros; ext <;> simp [scalar] <;> ring)
    (by intros; ext <;> simp [scalar] <;> ring)
    (by intros; ext <;> simp [scalar] <;> ring)

omit [DecidableEq I] in
theorem value (a : F) (f : Word I →ₗ[F] F) (x : Word I) :
    eval (offset I a) (slope a f) (form f) x =
    (fun i => scalar (x i) (x i), (a+f x)^2) := by
  ext <;> simp [eval,offset,slope,form]
  ring

omit [DecidableEq I] in
theorem derivative (a : F) (f : Word I →ₗ[F] F) (x w : Word I) :
    jacobian (slope a f) (form f) x w =
    (fun i => 2 * scalar (x i) (w i), 2*(a+f x)*f w) := by
  ext <;> simp [jacobian,slope,form,scalar] <;> ring

omit [DecidableEq I] in
theorem hidden (e : a + f x = 0) :
    eval (offset I a) (slope a f) (form f) x =
      eval (offset I 0) (slope 0 0) (form 0) x ∧
    jacobian (slope a f) (form f) x = jacobian (slope 0 0) (form 0) x := by
  constructor
  · simp [value,e]
  exact LinearMap.ext (fun w => by simp [derivative,e])

omit [DecidableEq I] in
theorem separates (a : F) (f : Word I →ₗ[F] F) :
    ∀ x, legal x → ∀ y, ¬legal y →
    eval (offset I a) (slope a f) (form f) x ≠ eval (offset I a) (slope a f) (form f) y := by
  intro x u y v e
  apply v
  intro i
  rw [value,value] at e
  exact (by decide : ∀ z w : F × F, z ≠ (1,2) ∧ z ≠ (2,1) → scalar z z = scalar w w →
    w ≠ (1,2) ∧ w ≠ (2,1)) _ _ (u i) (congrArg (fun q : Output I => q.1 i) e)

end Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
