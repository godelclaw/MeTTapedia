import Mettapedia.Combinatorics.WitnessRigidity.NormalSpaceParity

/-!
# A parity constraint on the sites touched by a vertical displacement
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.NormalSpace
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I}

def polar (B : Word I →ₗ[F] Word I →ₗ[F] Y) (w : I → F) (i : I) :=
  crossTerm B (up I w) (upright i)

def change (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (c : Word I) (w : I → F) (i : I) :=
  crossTerm B (up I w) (ray c i) + w i • D L B c i

theorem shiftD (w : I → F) (s : F) (i : I) :
    D L B (c + s • up I w) i = D L B c i + s • polar B w i := by
  simp [D,vertical,polar,jac_add,crossTerm,smul_add,upright]

theorem shiftA (w : I → F) (s : F) (i : I) :
    A L B (c + s • up I w) i =
      A L B c i + s • change L B c w i + (s*s*w i) • polar B w i := by
  have e : ray (c+s • up I w) i = ray c i + (s*w i) • upright i := by
    funext j
    by_cases v : j = i
    · subst j
      ext <;> simp [ray,up,upright]
    simp [ray,v,upright]
  change jacobian L B _ (ray _ i) = _
  rw [e,map_add,map_smul,jac_add]
  have z : jacobian L B (c+s • up I w) (upright i) = D L B c i + s • polar B w i :=
    shiftD w s i
  rw [z,smul_add,smul_smul,change,smul_add,smul_smul,mul_right_comm s (w i) s]
  simp only [A,radial,crossTerm,ray,map_smul,LinearMap.smul_apply,smul_add]
  abel

omit [DecidableEq I] in
theorem signs_shift (h : signs c) (w : I → F) (s : F) : signs (c + s • up I w) := by
  intro i
  simpa [up,add_add_add_comm] using h i

def pulse (t x y z : F) := color t (x+y) z + color t (x-y) z

variable [Fintype I]

theorem law (p : Test d L B) (s : signs c) (a : ∀ i, μ (A L B c i) = 0)
    (b : ∀ i, ν (D L B c i) = 0) (w : I → F) {t : F} (n : t ≠ 0) :
    ∑ i, pulse t (μ (change L B c w i)) (w i * μ (polar B w i)) (ν (polar B w i)) = 0 := by
  have x := probe (p.pattern (signs_shift s w 1)) μ ν n
  have y := probe (p.pattern (signs_shift s w (-1))) (-μ) ν n
  simp only [shiftA,shiftD,LinearMap.neg_apply,map_add,map_smul,smul_eq_mul,a,b,
    zero_add,one_mul,neg_mul,neg_neg,neg_zero,mul_neg] at x y
  simp only [pulse,sum_add_distrib, x,zero_add]
  have e : ∀ t x y z : F, color t (x-y) z = color t (x + -y) (-z) := by decide
  simp_rw [e]
  exact y

end Mettapedia.Combinatorics.WitnessRigidity.NormalSpace
