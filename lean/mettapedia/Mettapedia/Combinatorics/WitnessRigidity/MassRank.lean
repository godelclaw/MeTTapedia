import Mettapedia.Combinatorics.WitnessRigidity.MassRows
import Mettapedia.Combinatorics.WitnessRigidity.PlaneSix

/-!
# A linear reading and a varying quadratic along its kernel
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mass
open Finset
open scoped Classical
open Jet

variable {H : Form} {e u : P}

theorem limited (g : P → P) (r : P →ₗ[F] F) (z : P)
    (w : r u = 1) (k : ∀ t v, g t = g v → r t = r v) : #(cell g z) ≤ 3 := by
  let f : F × cell g z → P := fun t => t.1 • u + t.2.val
  have t : Function.Injective f := by
    rintro ⟨a,x⟩ ⟨b,y⟩ l
    change a • u + x.val = b • u + y.val at l
    have d := k _ _ ((in_cell.mp x.property).trans (in_cell.mp y.property).symm)
    have c := congrArg r l
    rw [map_add,map_add,map_smul,map_smul,w,smul_eq_mul,smul_eq_mul,mul_one,mul_one,d] at c
    have eq := add_right_cancel c
    subst b
    exact Prod.ext rfl (Subtype.ext (add_left_cancel l))
  have a := Fintype.card_le_of_injective f t
  rw [Fintype.card_prod,size,Fintype.card_coe,
    show Fintype.card P = 9 by simp [P,Point]] at a
  omega

theorem third (a : Plane.Axes ⊤ H e u) (h : ∀ x y, H x y = H y x)
    (L : P →ₗ[F] P) {p : P →ₗ[F] F} (b : p e = 0) (l : p (L u) = 1) :
    Plan (Plane.quad L H) 6 := by
  let _ : DecidableEq P := Classical.typeDecidableEq _
  have j (x y : P) : p (H x y) = 0 := a.zero b (Submodule.mem_top) (Submodule.mem_top)
  let t := p (L e)
  let v := e - t • u
  have f : p (L v) = 0 := by
    simp [v,map_sub,l,t]
  have change_row (s : F) :
      Plane.shift L H (s • u) v = L v + s • (H u v + H u v) := by
    simp only [Plane.shift,map_smul,LinearMap.smul_apply,h v u,smul_add]
    abel
  apply Plan.shares
  apply six
  · apply Plane.rows (a := fun s => Plane.quad L H (s • u))
      (v := fun s => Plane.shift L H (s • u) v) (z := H v v) p
    · intro s r
      rw [← Plane.expand]
      refine ⟨mem_image_of_mem _ (mem_univ _),?_⟩
      simp [Plane.quad,map_add,map_smul,j,f,l]
    rcases a.nonzero h t with n|n
    · exact Or.inl n
    right
    have nz : H u v + H u v ≠ 0 := by
      rw [← two_smul F]
      exact smul_ne_zero (by decide) n
    intro s d c
    simp only [change_row,add_right_inj] at c
    exact smul_left_injective F nz c
  intro z
  apply limited _ (p.comp L) z (u := u) l
  intro t v d
  have c := congrArg p d
  simpa only [Plane.quad,map_add,j,add_zero,LinearMap.comp_apply] using c

end Mettapedia.Combinatorics.WitnessRigidity.Mass
