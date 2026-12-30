import MettapediaFourColor.EdgeTurnSigns

/-!
# The six possible effects of an open fan
-/
namespace FourColor.EdgeTurn
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24StellarDualStructure EulerianSphere
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SphericalTurns

abbrev Effect := F2 × K

/-- Compose two consecutive fans in their order of appearance.
The second walk runs backward in colour space if the first
reversed the sign. -/
def join (x y : Effect) : Effect :=
  (x.1 + y.1, x.2 + sign x.1 * y.2)

def undo (x : Effect) : Effect := (x.1, -(sign x.1 * x.2))

theorem join_assoc (x y z : Effect) : join (join x y) z = join x (join y z) := by
  simp only [join,sign_add,add_assoc,mul_assoc,mul_add]

@[simp] theorem zero_join (x : Effect) : join 0 x = x := by simp [join,sign]
@[simp] theorem join_zero (x : Effect) : join x 0 = x := by simp [join]

@[simp] theorem undo_left : ∀ x, join (undo x) x = 0 := by decide +kernel
@[simp] theorem undo_right : ∀ x, join x (undo x) = 0 := by decide +kernel

/-- An unmarked edge turns one step. A marked edge turns then reflects. -/
def run : List F2 → Effect
  | [] => 0
  | b :: w => join (b,1) (run w)

theorem append (u v : List F2) : run (u ++ v) = join (run u) (run v) := by
  induction u with
  | nil => simp [run]
  | cons a u ih => simp only [List.cons_append,run,ih,join_assoc]

theorem snoc (u : List F2) (b : F2) :
    run (u ++ [b]) = ((run u).1 + b,(run u).2 + sign (run u).1) := by
  rw [append,run,run,join_zero]
  simp [join]

theorem cyclic (u v : List F2) : run (u ++ v) = 0 ↔ run (v ++ u) = 0 := by
  simp only [append]
  exact (by decide : ∀ x y, join x y = 0 ↔ join y x = 0) _ _

def backward (x : Effect) : Effect := (x.1,1 + sign x.1 * (x.2 - 1))

theorem reverse (w : List F2) : run w.reverse = backward (run w) := by
  induction w with
  | nil => exact (by decide : (0 : Effect) = backward 0)
  | cons b w h =>
    rw [List.reverse_cons,append,h,run,run,run,join_zero]
    exact (by decide : ∀ x b, join (backward x) (b,1) = backward (join (b,1) x)) _ _

theorem flip (w : List F2) : run w.reverse = 0 ↔ run w = 0 := by
  rw [reverse]
  exact (by decide : ∀ x, backward x = 0 ↔ x = 0) _

/-- Every effect is achieved by a word of length at most three. -/
def exhibit (x : Effect) : List F2 :=
  if x.1 = 0 then
    (if x.2 = 0 then [] else if x.2 = 1 then [0] else [0,0])
  else
    (if x.2 = 0 then [0,0,1] else if x.2 = 1 then [1] else [0,1])

theorem represent : ∀ x, run (exhibit x) = x ∧ (exhibit x).length ≤ 3 := by decide +kernel

/-- Even a test restricted to continuations of length at most three
distinguishes all six states. -/
theorem distinguish (u v : List F2) : run u = run v ↔
    ∀ w : List F2, w.length ≤ 3 → (run (u ++ w) = 0 ↔ run (v ++ w) = 0) := by
  constructor
  · intro h w _
    rw [append,append,h]
  · intro h
    obtain ⟨eq,len⟩ := represent (undo (run u))
    have z := h _ len
    rw [append,append,eq,undo_right,eq_self, true_iff] at z
    have e := congrArg (fun y => join y (run u)) z
    simpa only [join_assoc,undo_left,join_zero,zero_join] using e.symm

theorem all_six {T : Type*} [Fintype T] (f : List F2 → T)
    (faithful : ∀ u v, f u = f v →
      ∀ w : List F2, w.length ≤ 3 → (run (u ++ w) = 0 ↔ run (v ++ w) = 0)) :
    6 ≤ Fintype.card T := by
  have inj : Function.Injective (fun x => f (exhibit x)) := by
    intro x y e
    simpa only [(represent x).1,(represent y).1] using
      (distinguish _ _).mpr (faithful _ _ e)
  exact (by decide : 6 = Fintype.card Effect).trans_le (Fintype.card_le_of_injective _ inj)

end
end FourColor.EdgeTurn
