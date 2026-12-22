import Mettapedia.Combinatorics.WitnessRigidity.MassRadical

/-!
# An arbitrary normalized plane with arbitrary earlier cross terms
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mass
open Finset
open scoped Classical
open Jet

variable {Y Z : Type*} {n k : ℕ}

theorem Shared.normal {f : Point n → Y} (h : Shared f)
    (g : Point (n+k) → Z) (read : Z → Y)
    (old : ∀ x t, read (g (join x t)) = f x)
    (D : Point n →ₗ[F] Point k →ₗ[F] Point k)
    (e : ∀ (x : Point n) (t v : Point k), g (join x t) = g (join x v) →
       t + D x t = v + D x v) : Shared g := by
  obtain ⟨M,z,b,r⟩ := Jet.pencil D
  apply h.batch g read old z (det_degree M b) (affine_cover g M ?_)
  intro x t v a
  rw [r,r]
  exact e x t v a

theorem Shared.plane {f : Point n → Y} (v : Shared f)
    (g : Point (n+2) → Z) (read : Z → Y)
    (old : ∀ x t, read (g (join x t)) = f x)
    (H : Form) (D : Point n →ₗ[F] P →ₗ[F] P) (w : Extends g H D)
    (h : ∀ x y, H x y = H y x) : Shared g := by
  by_cases q : ∀ u, H u u = 0
  · apply v.normal g read old D
    intro x t y e
    simpa only [family,Plane.quad,q,add_zero,LinearMap.add_apply,LinearMap.id_apply] using
      w x t y e
  push Not at q
  by_cases a : Plane.Two ⊤ H
  · apply v.steady g read old
    intro x
    rw [show (2:ℚ)^2 = 4 by norm_num]
    exact (independent h a (LinearMap.id + D x)).refine (w x)
  by_cases b : Plane.Third ⊤ H
  · obtain ⟨e,u,l⟩ := b.axes h a (fun _ _ _ => Submodule.mem_top)
      (by simp [P,Point])
    exact v.thirdStep read old D w h q l
  obtain ⟨u,i⟩ := q
  apply v.radical read old D w h i
  exact fun y => by_contra fun t => b ⟨u,Submodule.mem_top,y,Submodule.mem_top,t⟩

end Mettapedia.Combinatorics.WitnessRigidity.Mass
