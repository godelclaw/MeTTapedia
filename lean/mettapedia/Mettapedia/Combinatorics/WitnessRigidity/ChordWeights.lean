import Mettapedia.Combinatorics.WitnessRigidity.ChordDiagonal

/-!
# Recovering every one-site square and its independent output direction
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Chord
open scoped Classical
open Finset Module Cross Cross.Ternary Turn
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ : Form Y} {i j : I} {c : Word I}

def total (x : F × F) := x.1 + x.2

theorem decompose (x : Word I) (i : I) (t : I → F) :
    ray x i = total (x i) • tilted t i + ((x i).1 - t i * total (x i)) • upright i := by
  ext j <;> by_cases n : j = i <;>
    simp [tilted,upright,horizontal,ray,total,n] <;> ring

theorem plain (x : Word I) (i : I) :
    ray x i = total (x i) • axis i true + (x i).1 • axis i false := by
  simpa [tilted,axis] using decompose x i 0

omit [DecidableEq I] in
theorem symmetry (B : Word I →ₗ[F] Word I →ₗ[F] Y) (x y : Word I) :
    crossTerm B x y = crossTerm B y x := add_comm _ _

variable [Fintype I] {t : I → F}

theorem Split.unmixed (h : Split B t) (p : Test d 0 B) (x : Word I) (n : j ≠ i) :
    crossTerm B (ray x j) (ray x i) = 0 := by
  have z (b : Bool) : crossTerm B (axis j b) (ray x i) = 0 := by
    rw [symmetry,plain,cross_add,(p.rigidity.mp (h.diagonal p)) _ _ n.symm,
      (p.rigidity.mp (h.diagonal p)) _ _ n.symm,smul_zero,smul_zero,add_zero]
  rw [plain,cross_add,z,z,smul_zero,smul_zero,add_zero]

theorem Split.localize (h : Split B t) (p : Test d 0 B) (x : Word I) (i : I) :
    A 0 B x i = -B (ray x i) (ray x i) := by
  have e : x = ∑ j, ray x j := by
    funext j
    simp [ray,Finset.sum_apply,Pi.single_apply]
  change jacobian 0 B x (ray x i) = _
  rw [polar]
  conv_lhs => lhs;rw [e]
  simp only [crossTerm,map_sum,LinearMap.sum_apply,← sum_add_distrib]
  change ∑ j, crossTerm B (ray x j) (ray x i) = _
  rw [sum_eq_single i (fun j _ n => h.unmixed p x n) (by simp)]
  exact twice _

theorem Split.weights (h : Split B t) (p : Test d 0 B) (i : I) :
    A 0 B (centre t) i = square B i := by
  have e : D 0 B (rise (centre t) i 1) i = -square B i := by
    rw [rise_D,h.base_zero,zero_add,one_smul,diagonal_value]
  have n : D 0 B (rise (centre t) i 1) i ≠ 0 := by
    rw [e,← diagonal_value]
    exact square_ne p i
  have g : A 0 B (rise (centre t) i 1) i = 0 :=
    (p.quiet (h.diagonal p) _ (rise_signs (centre_signs t) i 1) i).resolve_left n
  rw [rise_A,R,centre_ray,h.vanish,smul_zero,add_zero,ite_eq_left rfl,e,one_smul] at g
  exact eq_of_add_neg_eq_zero g

theorem Split.independent (h : Split B t) (p : Test d 0 B) :
    LinearIndependent F (square B) := by
  rw [← show A 0 B (centre t) = square B from funext (h.weights p)]
  exact h.free p

theorem Split.negative (h : Split B t) (p : Test d 0 B) (i : I) :
    B (tilted t i) (tilted t i) = -square B i := by
  rw [← h.weights p,h.localize p,centre_ray,neg_neg]

end Mettapedia.Combinatorics.WitnessRigidity.Chord
