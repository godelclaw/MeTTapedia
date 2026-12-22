import Mettapedia.Combinatorics.WitnessRigidity.FlagIdeal
import Mettapedia.Combinatorics.WitnessRigidity.PeirceFlat

/-!
# Consequences for normalized ternary quadratics and legal flats
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Flag
open Finset Module
open scoped Classical

open Peirce
variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
  {B : V →ₗ[F] V →ₗ[F] V}

theorem Smaller.rank (s : Smaller V) (h : ∀ x y, B x y = B y x)
    (n : #(univ.image (value B)) < 2 ^ finrank F V)
    {d : V} (a : d ≠ 0) (b : d ∈ (B d).range) : 2 ≤ finrank F (B d).range := by
  by_contra! p
  have t := (Submodule.span_singleton_le_iff_mem d (B d).range).mpr b
  have q := Submodule.eq_of_le_of_finrank_le t (by rw [finrank_span_singleton a];omega)
  exact n.not_ge (s.line h a (fun x => by rw [q]; exact ⟨x,rfl⟩))

theorem Smaller.four (s : Smaller V) (h : ∀ x y, B x y = B y x) (m : finrank F V = 4)
    (n : #(univ.image (value B)) < 16) :
    ∃ d : V, d ≠ 0 ∧ d ∈ (B d).range ∧ finrank F (B d).range = 2 := by
  obtain ⟨d,a,b,r⟩ := Axis.four m h n.le
  exact ⟨d,a,b,le_antisymm r (s.rank h (by rw [m];exact n) a b)⟩

open Cross.Ternary (Word jacobian eval)
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq Y]
    {E : V →ₗ[F] Word I} {R : Y →ₗ[F] V} {c : Word I} {d : Y}
    {L : Word I →ₗ[F] Y} {Q : Word I →ₗ[F] Word I →ₗ[F] Y}

theorem flat {l : ℕ → V →ₗ[F] F} {n : ℕ}
    (G : Finset (Word I)) (g : ∀ x, c + E x ∈ G)
    (j : ∀ x, R (jacobian L Q c (E x)) = x)
    (p : Triangular l (normalized Q E R) n) (z : tail l n = ⊥) :
    2 ^ finrank F V ≤ #(G.image (eval d L Q)) := by
  have t := projected (d := d) G g j
  rw [show points (⊤ : Submodule F V) = univ by ext; simp] at t
  exact (p.sharp z).trans t

end Mettapedia.Combinatorics.WitnessRigidity.Flag
