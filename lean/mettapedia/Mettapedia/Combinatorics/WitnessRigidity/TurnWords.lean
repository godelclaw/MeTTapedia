import Mettapedia.Combinatorics.WitnessRigidity.TurnRise

/-!
# A legal word and a forbidden change on a pair of sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Turn
open Finset Module Cross Cross.Ternary
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
variable {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {c : Word I} {i j k : I}

def adjust (c : Word I) (i j : I) (a b : F) :=
  c + (a • ray c i + b • ray c j)

def drift (i j : I) (t : F) := t • upright i - upright j

theorem adjust_legal (s : signs c) (n : j ≠ i) (a b : F) :
    legal (adjust c i j a b) := by
  intro k
  have good (t : F) : c k + t • c k ≠ (1,2) ∧ c k + t • c k ≠ (2,1) := by
    simpa using (letter _ t 0 (s k)).1.mpr (fun _ => rfl)
  by_cases u : k = i
  · subst k
    simpa [adjust,ray,n.symm] using good a
  by_cases v : k = j
  · subst k
    simpa [adjust,ray,n] using good b
  simpa [adjust,ray,u,v] using good 0

theorem adjust_forbidden (c : Word I) (n : j ≠ i) {t a b : F} (nz : t ≠ 0)
    (w : a = -1 ∨ b = -1) :
    ¬legal (adjust c i j a b + drift i j t) := by
  intro h
  have bad : ∀ t : F, t ≠ 0 → ¬(t • ((1,-1) : F × F) ≠ (1,2) ∧
      t • ((1,-1) : F × F) ≠ (2,1)) := by decide
  rcases w with rfl|rfl
  · apply bad t nz
    simpa [adjust,ray,drift,upright,n.symm] using h i
  · apply bad (-1) (neg_ne_zero.mpr one_ne_zero)
    simpa [adjust,ray,drift,upright,n] using h j

omit [DecidableEq I] in
theorem cross_add (B : Word I →ₗ[F] Word I →ₗ[F] Y) (x y z : Word I) (a b : F) :
    crossTerm B (a • x + b • y) z = a • crossTerm B x z + b • crossTerm B y z := by
  simp only [crossTerm,map_smul,map_add,LinearMap.add_apply,LinearMap.smul_apply,smul_add]
  abel

theorem cross_drift (B : Word I →ₗ[F] Word I →ₗ[F] Y) (x : Word I) (i j : I) (t : F) :
    crossTerm B x (drift i j t) =
      t • crossTerm B x (upright i) - crossTerm B x (upright j) := by
  simp only [drift,crossTerm,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_add]
  abel

theorem drift_square (u : flat B i) (v : flat B j) (t : F) :
    B (drift i j t) (drift i j t) = 0 := by
  have h : crossTerm B (drift i j t) (drift i j t) = 0 := by
    conv_lhs => arg 2; rw [drift,sub_eq_add_neg,← neg_one_smul F (upright j)]
    rw [cross_add,cross_drift,cross_drift,u i,u j,v i,v j]
    simp
  rwa [crossTerm,twice,neg_eq_zero] at h

end Mettapedia.Combinatorics.WitnessRigidity.Turn
