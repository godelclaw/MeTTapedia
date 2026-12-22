import Mettapedia.Combinatorics.WitnessRigidity.FlagSequence

/-!
# Scalar quadratics at the first visible coordinate

A nonzero square term gives two values along every parallel line.
With no square term, the linear coefficient is nonzero at the origin
and stays constant on the kernel of one linear functional.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Flag
open Finset Module
open scoped Classical

open Peirce
variable {V : Type*} [AddCommGroup V] [Module F V]

theorem scalar : ∀ a b c : F, c ≠ 0 →
    2 ≤ #(univ.image (fun t : F => a + t*b + t^2*c)) := by decide

theorem affine (a b : F) (n : b ≠ 0) :
    3 ≤ #(univ.image (fun t : F => a + t*b)) := by
  have i : Function.Injective (fun t : F => a + t*b) := by
    intro x y g
    exact mul_right_cancel₀ n (add_left_cancel g)
  rw [card_image_of_injective _ i,card_univ,ZMod.card]

theorem variation {f : V → F} {d : V} {u : F} (n : u ≠ 0) (b : V →ₗ[F] F) (c : F)
    (v : ∀ x t, f (x + t • d) = f x + t*(u+b x) + t^2*c) : Gain f d := by
  have l (x : V) : line f x d = univ.image (fun t : F => f x + t*(u+b x) + t^2*c) := by
    unfold line
    rw [show (fun t : F => f (x+t • d)) = _ from funext (v x)]
    congr 1
    exact Subsingleton.elim _ _
  by_cases k : c = 0
  · right
    refine ⟨b,fun x i => ?_⟩
    simp only [l,k,i,add_zero,mul_zero]
    exact affine (f x) u n
  left
  intro x
  simp only [l]
  exact scalar (f x) (u+b x) c k

theorem quadratic (l : V →ₗ[F] F) (B : V →ₗ[F] V →ₗ[F] V)
    {d : V} (n : l d ≠ 0) :
    Gain (fun x => l (value B x)) d := by
  apply variation n (l.comp (B d + B.flip d)) (l (B d d))
  intro x t
  simp only [value,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.comp_apply,LinearMap.flip_apply,smul_eq_mul]
  ring

/-- Each kernel of the exposed coordinates is a two-sided ideal.
The order of coordinates can be chosen independently of any original basis. -/
def Triangular (l : ℕ → V →ₗ[F] F) (B : V →ₗ[F] V →ₗ[F] V) (n : ℕ) : Prop :=
  ∀ i < n, ∀ d ∈ tail l (i+1), ∀ x, l i (B x d) = 0 ∧ l i (B d x) = 0

variable {l : ℕ → V →ₗ[F] F} {B : V →ₗ[F] V →ₗ[F] V} {n : ℕ}

theorem Triangular.ordered (p : Triangular l B n) :
    Ordered l (fun i x => l i (value B x)) n := by
  intro i j
  refine ⟨?_,fun d _ k => quadratic _ _ k⟩
  intro x d t
  have z := in_tail.mp t i i.lt_succ_self
  have r := p i j d t
  simp only [value,map_add,LinearMap.add_apply,z,(r x).1,(r x).2,(r d).1,add_zero]

variable [Fintype V]

theorem Triangular.subspace (p : Triangular l B n) (S : Submodule F V) :
    2 ^ visible S (tail l n) ≤ #((points S).image (value B)) := by
  have h : Refines (value B) (take (fun i x => l i (value B x)) n) :=
    fun _ _ t => funext (fun i => congrArg (l i) t)
  exact (p.ordered.wide S).trans (h.mono S)

theorem Triangular.sharp (p : Triangular l B n) (z : tail l n = ⊥) :
    2 ^ finrank F V ≤ #(univ.image (value B)) :=
  p.ordered.bound z (fun _ _ t => funext (fun i => congrArg (l i) t))

end Mettapedia.Combinatorics.WitnessRigidity.Flag
