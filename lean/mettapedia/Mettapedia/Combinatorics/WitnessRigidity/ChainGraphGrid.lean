import Mettapedia.Combinatorics.WitnessRigidity.ChainGraphRecover

/-!
# Turning a split of the literals into a communication board
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ChainGraph
open Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
open Mettapedia.Combinatorics.WitnessRigidity.Comparison
open Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open scoped Classical

variable {A X Y : Type*}

noncomputable section

abbrev Share (o : A → Bool) (b : Bool) := {i : A // o i = b} → Bool

def combine (o : A → Bool) (x : Share o true) (y : Share o false) : Input A :=
  fun i => if h : o i = true then x ⟨i,h⟩ else y ⟨i,Bool.eq_false_iff.mpr h⟩

def takeSide (o : A → Bool) (b : Bool) (x : Input A) : Share o b :=
  fun i => x i.val

variable {o : A → Bool}

theorem left_read (x : Share o true) (y : Share o false) (i : A) (h : o i = true) :
    combine o x y i = x ⟨i,h⟩ := by simp [combine,h]

theorem right_read (x : Share o true) (y : Share o false) (i : A) (h : o i = false) :
    combine o x y i = y ⟨i,h⟩ := by simp [combine,h]

theorem reconstruct (o : A → Bool) (x : Input A) :
    combine o (takeSide o true x) (takeSide o false x) = x := by
  funext i
  cases t : o i <;> simp [combine,t,takeSide]

theorem local_iff {B : Type*} {f : Input A → B} :
    privateMap o f ↔ oneParty (fun x y => f (combine o x y)) := by
  constructor
  · apply substitute (o := o)
    intro i
    cases t : o i
    · exact fun y x z => (right_read x y i t).trans (right_read z y i t).symm
    exact fun x y w => (left_read x y i t).trans (left_read x w i t).symm
  rintro ⟨p,h⟩
  refine ⟨p,?_⟩
  intro x y g
  have e : takeSide o p x = takeSide o p y := by
    funext i
    exact g i.val i.property
  cases p
  · have t := h (takeSide o false x) (takeSide o true x) (takeSide o true y)
    dsimp only at t
    rw [reconstruct,e,reconstruct] at t
    exact t
  have t := h (takeSide o true x) (takeSide o false x) (takeSide o false y)
  dsimp only at t
  rw [reconstruct,e,reconstruct] at t
  exact t

abbrev Vert (s : List A) := {v : Node A // used s v}

def board (o : A → Bool) (s : List A) (C : Table A)
    (x : Share o true) (y : Share o false) (v : Vert s) : Colour :=
  C v.val (combine o x y)

variable {s : List A} {C : Table A}

theorem board_input (e : ∀ z, agrees z (fun u => C u z))
    (x : Share o true) (y : Share o false) (i : A) :
    decode (board o s C x y ⟨.input i,trivial⟩) = combine o x y i := by
  have t : C (.input i) (combine o x y) = paint (combine o x y i) := (e _).2 i
  rw [board,t,from_bool]

theorem retains [Fintype A] (e : ∀ z, agrees z (fun u => C u z)) :
    passes (indicators (board o s C)) ↔ ∀ v, used s v → privateMap o (C v) := by
  rw [colour_test]
  · exact ⟨fun h v u => local_iff.mpr (h ⟨v,u⟩),fun h v => local_iff.mp (h _ v.property)⟩
  · intro x y w g
    funext i
    have q := congrArg decode (congrFun g ⟨.input i.val,trivial⟩)
    rw [board_input e,board_input e,right_read _ _ _ i.property,right_read _ _ _ i.property] at q
    exact q
  intro y x z g
  funext i
  have q := congrArg decode (congrFun g ⟨.input i.val,trivial⟩)
  rw [board_input e,board_input e,left_read _ _ _ i.property,left_read _ _ _ i.property] at q
  exact q

end

end Mettapedia.Combinatorics.WitnessRigidity.ChainGraph
