import Mettapedia.Combinatorics.WitnessRigidity.ArrayPlaneFrequency

/-!
# Simultaneous translation of tuples of line covers
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayPlane
open Finset Nibble Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}

variable {d s m q w u' : ℕ} {α β γ : ℝ}


variable {i j : Fin d} {x y : Pt s} {a b : Line s d}

variable [NeZero s]


abbrev Piece (s d m : ℕ) [NeZero s] := ↥(covers (trace (s := s) d) m)

theorem Piece.covers_all (P : Piece s d m) : Covers (trace d) P.val :=
  (covers_mem.mp P.property).1

theorem Piece.weight (P : Piece s d m) : P.val.card = m :=
  (covers_mem.mp P.property).2

def move (t : Pt s) (P : Piece s d m) : Piece s d m := by
  refine ⟨P.val.image (fun x => t+x),covers_mem.mpr ⟨?_,?_⟩⟩
  · intro a
    obtain ⟨x,hx,he⟩ := Piece.covers_all P (a.1,a.2-height a.1 t)
    refine ⟨t+x,mem_image_of_mem _ hx,trace_mem.mpr ?_⟩
    rw [height_add,show height a.1 x = a.2-height a.1 t from trace_mem.mp he]
    abel
  rw [card_image_of_injective _ (fun _ _ h => add_left_cancel h),Piece.weight]

theorem move_mem (t : Pt s) (P : Piece s d m) (x : Pt s) (h : x ∈ P.val) :
    t+x ∈ (move t P).val := mem_image_of_mem _ h

theorem move_add (t u : Pt s) (P : Piece s d m) :
    move t (move u P) = move (t+u) P := by
  apply Subtype.ext
  simp only [move,image_image,Function.comp_def,add_assoc]

theorem move_zero (P : Piece s d m) : move 0 P = P := by
  apply Subtype.ext
  simp [move]

variable {J : Type}

def shift (t : Pt s) (A : J → Piece s d m) (j : J) := move t (A j)

theorem shift_add (t u : Pt s) (A : J → Piece s d m) :
    shift t (shift u A) = shift (t+u) A :=
  funext fun _ => move_add ..

theorem shift_zero (A : J → Piece s d m) : shift 0 A = A :=
  funext fun _ => move_zero _

theorem shift_inj (t : Pt s) : Function.Injective (shift (J := J) (d := d) (m := m) t) := by
  intro A B he
  have hh := congrArg (shift (-t)) he
  simpa only [shift_add,neg_add_cancel,shift_zero] using hh

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayPlane
