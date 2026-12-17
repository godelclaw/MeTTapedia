import Mettapedia.Combinatorics.WitnessRigidity.EnergyColors

/-!
# Transport to pairs with forbidden nonzero opposites
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Energy

open Lift

variable {I X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]

def back (I : Type*) : (I → Site) ≃ₗ[F] (I → Site) where
  toFun p i := ((p i).2,(p i).1 - (p i).2)
  invFun p i := ((p i).1 + (p i).2,(p i).1)
  left_inv p := by ext i <;> simp
  right_inv p := by ext i <;> simp
  map_add' a b := by ext i <;> simp; abel
  map_smul' t a := by ext i <;> simp [mul_sub]

theorem back_ok (a : I → Site) : allowed a ↔
    ∀ i, back I a i ≠ (1,2) ∧ back I a i ≠ (2,1) := by
  apply forall_congr'
  intro i
  exact (by decide : ∀ p : Site, good p ↔ (p.2,p.1-p.2) ≠ (1,2) ∧
    (p.2,p.1-p.2) ≠ (2,1)) (a i)

omit [Module F Y] in
theorem change_inputs {P : X → Y} (h : Quadratic P) (e : X ≃ₗ[F] X) :
    Quadratic (P ∘ e) := by
  intro u v w
  simpa only [polar,Function.comp_apply,map_add,map_zero] using h (e u) (e v) (e w)

omit [Module F X] [Module F Y] in
theorem second {P : X → Y}
    (a : ∀ f g u v, P f - P (f+u) - (P (f+v) - P (f+v+u)) =
      P g - P (g+u) - (P (g+v) - P (g+v+u))) : Quadratic P := by
  intro u v w
  have b := a v 0 u w
  simp only [zero_add,add_comm v u,add_comm w u,add_comm (v+w) u] at b
  unfold polar
  linear_combination (norm := abel) b

theorem affine_bilinear (b : Y) (L : X →ₗ[F] Y) (B : X →ₗ[F] X →ₗ[F] Y) :
    Quadratic (fun x => b + L x + B x x) := by
  intro u v w
  simp only [polar,map_add,map_zero,LinearMap.add_apply]
  abel

end Energy
end Mettapedia.Combinatorics.WitnessRigidity
