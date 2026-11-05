import MettapediaFourColor.EulerianDartGeometry
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# The six oriented darts around a flippable diagonal

Two incident triangular faces and four distinct actual vertices supply
the local chart. No absence of an exterior parallel edge is required:
the original diagonal keeps its edge identity when its endpoints change.
-/

namespace FourColor.TriangularFlip

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor EulerianSphere EulerianDartGeometry

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D)

def corner : Fin 4 → V :=
  ![R.vertOf d, R.vertOf (R.alpha d),
    R.vertOf (R.phi (R.phi d)), R.vertOf (R.phi (R.phi (R.alpha d)))]

def chart : Fin 6 → R.D :=
  ![d, R.phi d, R.phi (R.phi d),
    R.alpha d, R.phi (R.alpha d), R.phi (R.phi (R.alpha d))]

def sourceIndex : Fin 6 → Fin 4 := ![0, 1, 2, 1, 0, 3]
def targetIndex : Fin 6 → Fin 4 := ![1, 2, 0, 0, 3, 1]
def oldNext : Fin 6 → Fin 6 := ![1, 2, 0, 4, 5, 3]
def newNext : Fin 6 → Fin 6 := ![5, 0, 4, 2, 3, 1]

theorem face_source (x : R.D) : R.vertOf (R.phi x) = R.vertOf (R.alpha x) :=
  R.vert_rho (R.alpha x)

theorem chart_source (i : Fin 6) :
    R.vertOf (chart R d i) = corner R d (sourceIndex i) := by
  fin_cases i <;> simp [chart, corner, sourceIndex, R.vert_rho, R.alpha_involutive]

variable (geometry : Geometry R)
include geometry

theorem chart_next (i : Fin 6) : R.phi (chart R d i) = chart R d (oldNext i) := by
  fin_cases i <;> first | rfl | exact triangular R geometry _

theorem chart_target (i : Fin 6) :
    R.vertOf (R.alpha (chart R d i)) = corner R d (targetIndex i) := by
  rw [← face_source, chart_next R d geometry, chart_source]
  congr 1
  fin_cases i <;> decide

theorem chart_injective (distinct : Function.Injective (corner R d)) :
    Function.Injective (chart R d) := by
  intro i j same
  have source := congrArg R.vertOf same
  rw [chart_source, chart_source] at source
  have target := congrArg (fun x => R.vertOf (R.alpha x)) same
  rw [chart_target R d geometry, chart_target R d geometry] at target
  have hs := distinct source
  have ht := distinct target
  have indices : Function.Injective (fun k : Fin 6 => (sourceIndex k, targetIndex k)) := by
    decide +kernel
  exact indices (Prod.ext hs ht)

def embedding (distinct : Function.Injective (corner R d)) : Fin 6 ↪ R.D :=
  ⟨chart R d, chart_injective R d geometry distinct⟩

def localShuffle : Perm (Fin 6) := swap 1 2 * swap 1 4 * swap 1 5

def shuffle (distinct : Function.Injective (corner R d)) : Perm R.D :=
  localShuffle.viaEmbedding (embedding R d geometry distinct)

theorem shuffle_chart (distinct : Function.Injective (corner R d)) (i : Fin 6) :
    shuffle R d geometry distinct (chart R d i) = chart R d (localShuffle i) :=
  Perm.viaEmbedding_apply _ _ i

theorem shuffle_inverse_chart (distinct : Function.Injective (corner R d)) (i : Fin 6) :
    (shuffle R d geometry distinct).symm (chart R d i) = chart R d (localShuffle.symm i) := by
  apply (shuffle R d geometry distinct).injective
  rw [Equiv.apply_symm_apply, shuffle_chart, Equiv.apply_symm_apply]

def flippedFace (distinct : Function.Injective (corner R d)) : Perm R.D :=
  shuffle R d geometry distinct * R.phi * (shuffle R d geometry distinct).symm

theorem flippedFace_chart (distinct : Function.Injective (corner R d)) (i : Fin 6) :
    flippedFace R d geometry distinct (chart R d i) = chart R d (newNext i) := by
  simp only [flippedFace, Perm.mul_apply, shuffle_inverse_chart,
    chart_next R d geometry, shuffle_chart]
  congr 1
  fin_cases i <;> decide +kernel

theorem flippedFace_cube (distinct : Function.Injective (corner R d)) (x : R.D) :
    flippedFace R d geometry distinct
      (flippedFace R d geometry distinct (flippedFace R d geometry distinct x)) = x := by
  simp only [flippedFace, Perm.mul_apply, Equiv.symm_apply_apply, triangular R geometry,
    Equiv.apply_symm_apply]

theorem face_away (x : R.D) (away : x ∉ Set.range (chart R d)) :
    R.phi x ∉ Set.range (chart R d) := by
  rintro ⟨i, same⟩
  have back : R.phi (R.phi (R.phi x)) = R.phi (R.phi (chart R d i)) :=
    congrArg (fun y => R.phi (R.phi y)) same.symm
  rw [triangular R geometry, chart_next R d geometry, chart_next R d geometry] at back
  exact away ⟨_, back.symm⟩

theorem flippedFace_away (distinct : Function.Injective (corner R d))
    (x : R.D) (away : x ∉ Set.range (chart R d)) :
    flippedFace R d geometry distinct x = R.phi x := by
  have fixed : shuffle R d geometry distinct x = x :=
    Perm.viaEmbedding_apply_of_notMem _ _ _ away
  have inverse : (shuffle R d geometry distinct).symm x = x :=
    (Equiv.symm_apply_eq _).mpr fixed.symm
  simp only [flippedFace, Perm.mul_apply, inverse]
  exact Perm.viaEmbedding_apply_of_notMem _ _ _ (face_away R d geometry x away)

end
end FourColor.TriangularFlip
