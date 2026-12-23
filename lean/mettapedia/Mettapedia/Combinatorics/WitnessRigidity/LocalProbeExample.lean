import Mettapedia.Combinatorics.WitnessRigidity.LocalProbeTest

/-!
# A quadratic separator attaining the quarter bound
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalProbe
open scoped Classical
open Finset Cross Cross.Ternary Turn


abbrev PairOutput := (Bool → F × F) × F

def total (x : Word Bool) (i : Bool) : F := (x i).1 + (x i).2

def simple : Word Bool →ₗ[F] PairOutput where
  toFun x := (x, total x false + total x true)
  map_add' x y := by
    ext <;> simp [total]
    ring
  map_smul' t x := by ext <;> simp [total,mul_add]

def together : Word Bool →ₗ[F] Word Bool →ₗ[F] PairOutput where
  toFun x := {
    toFun := fun y => (fun i => total x i • y i, total x false * total y true)
    map_add' := by
      intros
      ext <;> simp [total,smul_add,mul_add]
      ring
    map_smul' := by intros; ext <;> simp [total,smul_smul] <;> ring_nf <;> simp }
  map_add' x y := by ext <;> simp [total,add_mul,add_smul] <;> ring
  map_smul' t x := by ext <;> simp [total,smul_smul] <;> ring_nf <;> simp

theorem example_sep :
    ∀ x, legal x → ∀ y, ¬legal y → eval 0 simple together x ≠ eval 0 simple together y := by
  intro x a y b e
  apply b
  intro i
  have g : x i + ((x i).1 + (x i).2) • x i = y i + ((y i).1 + (y i).2) • y i := by
    simpa [eval,simple,together,total] using congrArg (fun z : PairOutput => z.1 i) e
  exact (by decide : ∀ x y : F × F, x+(x.1+x.2) • x = y+(y.1+y.2) • y →
    (x ≠ (1,2) ∧ x ≠ (2,1)) → y ≠ (1,2) ∧ y ≠ (2,1)) _ _ g (a i)

theorem example_active : ∀ x : Word Bool, signs x → ∀ i : Bool,
    active simple together i x ↔ total x false = 1 ∧ total x true = 1 := by
  unfold active A D radial Ternary.vertical signs
  decide +kernel

end Mettapedia.Combinatorics.WitnessRigidity.LocalProbe
