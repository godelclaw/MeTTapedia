import Mettapedia.Combinatorics.WitnessRigidity.WalkMixRows

/-!
# Changing the bits of a prescribed collection of disjoint blocks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WalkMix
open Finset CrossRead
open scoped Classical

noncomputable section

variable {D K Y V : Type} {e : D × K ↪ Y}

def mask (e : D × K ↪ Y) (z : D → Bits K) (j : Y) : Bool :=
  if h : ∃ r, e r = j then z h.choose.1 h.choose.2 else false

theorem mask_at (e : D × K ↪ Y) (z : D → Bits K) (i : D) (t : K) :
    mask e z (e (i,t)) = z i t := by
  have he : ∃ r, e r = e (i,t) := ⟨_,rfl⟩
  rw [mask,dite_eq_left he,e.injective he.choose_spec]

def move (e : D × K ↪ Y) (w : Bits Y) (z : D → Bits K) (j : Y) :=
  w j ^^ mask e z j

def flip (e : D × K ↪ Y) (w : Bits Y) : Equiv.Perm (D → Bits K) where
  toFun z i t := w (e (i,t)) ^^ z i t
  invFun z i t := w (e (i,t)) ^^ z i t
  left_inv z := by funext i t; simp
  right_inv z := by funext i t; simp

theorem move_at (e : D × K ↪ Y) (w : Bits Y) (z : D → Bits K) (i : D) (t : K) :
    move e w (flip e w z) (e (i,t)) = z i t := by simp [move,mask_at,flip]

theorem move_off (e : D × K ↪ Y) (w : Bits Y) (z : D → Bits K) {j : Y}
    (hj : ¬∃ r, e r = j) : move e w z j = w j := by simp [move,mask,hj]

theorem permute (e : D × K ↪ Y) (z : D → Bits K) :
    Function.Bijective (fun w => move e w z) := by
  have he : Function.Involutive (fun w => move e w z) := by
    intro w
    funext j
    simp [move]
  exact he.bijective

end

end Mettapedia.Combinatorics.WitnessRigidity.WalkMix
