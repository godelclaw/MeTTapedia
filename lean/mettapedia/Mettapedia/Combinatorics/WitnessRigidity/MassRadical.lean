import Mettapedia.Combinatorics.WitnessRigidity.MassThird

/-!
# A square in the annihilator of the plane

The new variables can be expressed in the basis consisting of the
square and its chosen root. The readings in this basis have the
form handled by the two-pivot bound.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mass
open Finset
open scoped Classical
open Jet

variable {Y Z : Type*} {n : ℕ} {H : Form} {g : Point (n+2) → Z}

theorem nil_coords (h : ∀ x y, H x y = H y x)
    {e u : P} (d : H u u = e) (j : ∀ y, H e y = 0)
    {B : P ≃ₗ[F] P} (r : ∀ t, B t = t 0 • e + t 1 • u)
    {p : P →ₗ[F] F} (z : ∀ t, p (B t) = t 0)
    {q : P →ₗ[F] F} (l : ∀ t, q (B t) = t 1)
    (D : P →ₗ[F] P) :
    Reads (Plane.quad (LinearMap.id + D) H ∘ B) (1 + p (D e)) (p (D u))
      (q (D e)) (1 + q (D u)) 1 := by
  have sq (t : P) : H (B t) (B t) = (t 1)^2 • e := by
    rw [r]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      h u e,j,d,smul_zero,zero_add,smul_smul,pow_two]
  have first : p e = 1 := by
    have a := z ![1,0]
    simpa [r] using a
  have second : q e = 0 := by
    have a := l ![1,0]
    simpa [r] using a
  let L : P →ₗ[F] P := LinearMap.id + D
  have m (t : P) : (p (Plane.quad L H (B t)), q (Plane.quad L H (B t))) =
      pair (1 + p (D e)) (p (D u)) (q (D e)) (1 + q (D u)) 1 t := by
    simp only [Plane.quad,L,LinearMap.add_apply,LinearMap.id_apply,sq,
      map_add,map_smul,z,l,first,second,smul_eq_mul]
    rw [r]
    simp only [map_add,map_smul,smul_eq_mul,pair]
    ext <;> ring
  intro t v a
  rw [← m,← m]
  exact congrArg (fun y => (p y,q y)) a

theorem Shared.radical {f : Point n → Y} (v : Shared f)
    (read : Z → Y) (old : ∀ x t, read (g (join x t)) = f x)
    (D : Point n →ₗ[F] P →ₗ[F] P) (w : Extends g H D)
    (h : ∀ x y, H x y = H y x) {u : P} (i : H u u ≠ 0)
    (j : ∀ y, H (H u u) y = 0) : Shared g := by
  let e := H u u
  have d : u ∉ Submodule.span F {e} := by
    intro a
    obtain ⟨l,r⟩ := Submodule.mem_span_singleton.mp a
    apply i
    calc H u u = H (l • e) u := by rw [r]
         _ = 0 := by rw [map_smul,LinearMap.smul_apply,j,smul_zero]
  obtain ⟨B,r⟩ := axes i d
  let p := (LinearMap.proj 0 : P →ₗ[F] F).comp B.symm.toLinearMap
  let q := (LinearMap.proj 1 : P →ₗ[F] F).comp B.symm.toLinearMap
  let A := entry D p e
  let C := entry D q e
  let T := entry D q u
  apply v.step g read old (fun x => price (1 + A x) (C x) * price (1 + T x) (C x))
  · intro x
    have t : Reads (family H D x ∘ B) (1 + A x) (p (D x u)) (C x) (1 + T x) 1 :=
      nil_coords h rfl j r (p := p) (q := q)
        (fun s => by simp [p]) (fun s => by simp [q]) (D x)
    refine Plan.refine (f := family H D x) (Plan.transport B.toEquiv ?_) (w x)
    apply Plan.shares
    apply cost
    · intro a
      rw [a] at t
      exact t.parallel
    exact t.turn one_ne_zero
  intro μ u v
  have l := v.shear u (by positivity) (fun x => 1+A x) C (affine_test A C)
  have f := l.shear (fun x => mul_nonneg (u x) (price_pos _ _).le) (by positivity)
    (fun x => 1+T x) C (affine_test T C)
  simp_rw [mul_assoc] at f
  rw [pow_add,pow_two]
  exact f

end Mettapedia.Combinatorics.WitnessRigidity.Mass
