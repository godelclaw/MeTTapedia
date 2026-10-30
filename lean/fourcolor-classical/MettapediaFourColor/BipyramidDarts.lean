import MettapediaFourColor.EulerianDartGeometry
import Mettapedia.GraphTheory.FourColor.GoertzelV24RotationSpliceConstructor
import Mathlib.GroupTheory.Perm.Fin

/-!
# Bipyramids from a cyclic rim

Six dart types per rim vertex describe the two pole edges and the rim
edge, in both orientations. The rotations and faces are explicit uniform
formulas. No colouring data or case catalogue enters the construction.
-/

namespace FourColor.BipyramidDarts

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24RotationSpliceConstructor

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] [DecidableEq I] (c : Equiv.Perm I)

abbrev Vertex (I : Type*) := I ⊕ Bool
abbrev Dart (I : Type*) := Fin 6 × I

def source : Dart I → Vertex I
  | (0,_) => .inr false
  | (1,i) => .inl i
  | (2,_) => .inr true
  | (3,i) => .inl i
  | (4,i) => .inl i
  | (5,i) => .inl (c i)

def flip : Dart I → Dart I
  | (0,i) => (1,i)
  | (1,i) => (0,i)
  | (2,i) => (3,i)
  | (3,i) => (2,i)
  | (4,i) => (5,i)
  | (5,i) => (4,i)

def turn : Dart I → Dart I
  | (0,i) => (0,c.symm i)
  | (1,i) => (4,i)
  | (2,i) => (2,c i)
  | (3,i) => (5,c.symm i)
  | (4,i) => (3,i)
  | (5,i) => (1,c i)

def unturn : Dart I → Dart I
  | (0,i) => (0,c i)
  | (1,i) => (5,c.symm i)
  | (2,i) => (2,c.symm i)
  | (3,i) => (4,i)
  | (4,i) => (1,i)
  | (5,i) => (3,c i)

theorem flip_flip (d : Dart I) : flip (flip d) = d := by
  rcases d with ⟨k,i⟩
  fin_cases k <;> rfl

theorem turn_unturn (d : Dart I) : turn c (unturn c d) = d := by
  rcases d with ⟨k,i⟩
  fin_cases k <;> simp [turn,unturn]

theorem unturn_turn (d : Dart I) : unturn c (turn c d) = d := by
  rcases d with ⟨k,i⟩
  fin_cases k <;> simp [turn,unturn]

def alpha : Equiv.Perm (Dart I) := ⟨flip,flip,flip_flip,flip_flip⟩
def rho : Equiv.Perm (Dart I) := ⟨turn c,unturn c,unturn_turn c,turn_unturn c⟩

theorem source_turn (d : Dart I) : source c (turn c d) = source c d := by
  rcases d with ⟨k,i⟩
  fin_cases k <;> simp [source,turn]

def raw (root : I) (noFixed : ∀ i, c i ≠ i) : RewiredDartSystem (Vertex I) (Dart I) where
  vertOf := source c
  alpha := alpha
  rho := rho c
  alpha_involutive := flip_flip
  alpha_fixfree := by
    rintro ⟨k,i⟩ eq
    have kinds := congrArg (fun d : Dart I => d.1.val) eq
    fin_cases k <;> norm_num [alpha,flip] at kinds
  vert_rho := source_turn c
  outer := (0,root)
  no_self_loops := by
    rintro ⟨k,i⟩
    fin_cases k <;> simp [source,alpha,flip,Ne.symm (noFixed i),noFixed i]

def system (root : I) (noFixed : ∀ i, c i ≠ i) :
    RotationSystem (Vertex I) (raw c root noFixed).Edge :=
  (raw c root noFixed).toRotationSystem

def face : Dart I → Dart I := fun d => turn c (flip d)

theorem face_cube (d : Dart I) : face c (face c (face c d)) = d := by
  rcases d with ⟨k,i⟩
  fin_cases k <;> simp [face,flip,turn]

theorem face_ne (d : Dart I) : face c d ≠ d := by
  rcases d with ⟨k,i⟩
  intro eq
  have kinds := congrArg (fun d : Dart I => d.1.val) eq
  fin_cases k <;> norm_num [face,flip,turn] at kinds

theorem face_two_ne (d : Dart I) : face c (face c d) ≠ d := by
  intro eq
  have once := congrArg (face c) eq
  rw [face_cube] at once
  exact face_ne c d once.symm

theorem source_pair_injective
    (noFixed : ∀ i, c i ≠ i) (noTwo : ∀ i, c (c i) ≠ i) :
    Function.Injective (fun d : Dart I => (source c d,source c (flip d))) := by
  rintro ⟨k,i⟩ ⟨l,j⟩ eq
  have first := congrArg Prod.fst eq
  have second := congrArg Prod.snd eq
  fin_cases k <;> fin_cases l <;> simp [source,flip] at first second ⊢
  all_goals try first | exact first | exact second | exact c.injective first | exact c.injective second
  all_goals subst_vars
  all_goals first | exact False.elim (noTwo _ second) |
    exact False.elim (noTwo _ first) |
    exact False.elim (noTwo _ (c.injective second))

end
end FourColor.BipyramidDarts
