import Mettapedia.Combinatorics.WitnessRigidity.PencilSign

/-!
# Letter coordinates and the vertical linear part
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Pencil
open scoped Classical
open Finset Module Cross Cross.Ternary
variable {I Y : Type*} [AddCommGroup Y] [Module F Y]

def base (t : I → F) : Word I := fun i => (0,t i)

def up (I : Type*) : (I → F) →ₗ[F] Word I where
  toFun y i := (y i,-y i)
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' c y := by ext <;> simp

theorem mem (t y : I → F) : legal (base t + up I y) ↔ ∀ i, t i = 0 → y i = 0 := by
  exact forall_congr' fun i => (by decide : ∀ t y : F,
    (((0,t) : F × F) + (y,-y) ≠ (1,2) ∧ ((0,t) : F × F) + (y,-y) ≠ (2,1)) ↔
      (t = 0 → y = 0)) (t i) (y i)

variable (d : Y) (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)

def part (t : I → F) := (jacobian L B (base t)).comp (up I)

theorem part_affine : Affine (part L B) := by
  intro s t c
  have e : base (s+c•(t-s)) = base s + c • (base t - base s) := by ext <;> simp [base]
  apply LinearMap.ext
  intro y
  simp only [part,e,jacobian,LinearMap.comp_apply,map_add,map_smul,map_sub,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.smul_apply]
  simp only [smul_add,smul_sub]
  abel

def Flat (B : Word I →ₗ[F] Word I →ₗ[F] Y) := ∀ y, B (up I y) (up I y) = 0

theorem split (a : Flat B) (t y : I → F) : eval d L B (base t + up I y) =
    eval d L B (base t) + part L B t y := by
  rw [Cross.Ternary.expand,a y,add_zero]
  rfl

theorem support (a : Flat B) (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y) :
    Supported (part L B) := by
  intro t y e
  apply (mem t y).mp
  by_contra v
  have b : legal (base t) := by
    simpa only [map_zero,add_zero] using (mem t 0).mpr (fun _ _ => rfl)
  exact sep _ b _ v (by rw [split d L B a t y,e,add_zero])

end Mettapedia.Combinatorics.WitnessRigidity.Pencil
