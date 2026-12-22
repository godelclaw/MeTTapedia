import Mettapedia.Combinatorics.WitnessRigidity.MassRank
import Mettapedia.Combinatorics.WitnessRigidity.MassIndependent

/-!
# Lifting a plane when a product of three elements survives
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mass
open Finset
open scoped Classical
open Jet

variable {Y Z : Type*} {n : ℕ} {H : Form} {g : Point (n+2) → Z}

def family (H : Form) (D : Point n →ₗ[F] P →ₗ[F] P) (x : Point n) :=
  Plane.quad (LinearMap.id + D x) H

def Extends (g : Point (n+2) → Z) (H : Form) (D : Point n →ₗ[F] P →ₗ[F] P) :=
  ∀ (x : Point n) (t v : P), g (join x t) = g (join x v) →
    family H D x t = family H D x v

theorem single_price {e u : P} (a : Plane.Axes ⊤ H e u)
    (h : ∀ x y, H x y = H y x) (q : ∃ v, H v v ≠ 0)
    (L : P →ₗ[F] P) {p : P →ₗ[F] F} (b : p e = 0) :
    Plan (Plane.quad L H) (price (p (L u)) 0 * 2) := by
  rw [aligned]
  split_ifs with t
  · rw [one_mul]
    obtain ⟨v,j⟩ := q
    exact any_square L j
  rw [show (3:ℚ)*2 = 6 by norm_num]
  exact third a h L (p := (p (L u))⁻¹ • p)
    (by rw [LinearMap.smul_apply,b,smul_zero])
    (by rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ t])

def entry (D : Point n →ₗ[F] P →ₗ[F] P) (p : P →ₗ[F] F) (e : P) : Point n →ₗ[F] F :=
  p.comp (D.flip e)

theorem Shared.thirdStep {f : Point n → Y} (v : Shared f)
    (read : Z → Y) (old : ∀ x t, read (g (join x t)) = f x)
    (D : Point n →ₗ[F] P →ₗ[F] P) (w : Extends g H D)
    (h : ∀ x y, H x y = H y x) (q : ∃ v, H v v ≠ 0)
    {e u : P} (a : Plane.Axes ⊤ H e u) : Shared g := by
  obtain ⟨p,b,l⟩ := Plane.separate a.free
  let A := entry D p u
  apply v.step g read old (fun x => price (1 + A x) 0 * 2)
  · intro x
    have r := single_price a h q (LinearMap.id + D x) b
    rw [LinearMap.add_apply,LinearMap.id_apply,map_add,l] at r
    exact r.refine (w x)
  intro μ u v
  have t := v.shear u (by positivity) (fun x => 1 + A x) (0 : Point n →ₗ[F] F)
    (affine_test A 0)
  have l := t.scale (show (0:ℚ) ≤ 2 by norm_num)
  rw [mul_assoc,← pow_two,← pow_add] at l
  simpa only [LinearMap.zero_apply,mul_assoc] using l

end Mettapedia.Combinatorics.WitnessRigidity.Mass
