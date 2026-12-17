import Mettapedia.Combinatorics.WitnessRigidity.HexagonWord

/-!
# The two sets of representable words
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Hexagon

open Lift

open Routing

def blank (v : Word) (b : Bool) : Prop := ∀ j, v (b,j) = 0

def full (v : Word) : Prop := ∀ i, v i = 1

def Shape (h : F) (v : Word) : Prop :=
  (∀ i, Bit (v i)) ∧
  ((h = 0 ∧ (blank v false ∨ blank v true ∨ full v)) ∨
   (h = 1 ∧ ((blank v false ∧ blank v true) ∨
     (total v false = 1 ∧ total v true = 1))))

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 600000 in
theorem shape (h : F) (v : Word) : Bit h → (Accepts h v ↔ Shape h v) := by
  simp only [Accepts,uniform,Shape,full,blank,Prod.forall,Bool.forall_bool,
    Fin.forall_fin_succ,Fin.forall_fin_zero, and_true,row,total,center,side,Bit,
    Bool.not_true,Bool.not_false,show (0 : Fin 2).succ = 1 by rfl, show (1 : Fin 2).succ = 2 by rfl, show (0 : Fin 1).succ = 1 by rfl]
  generalize v (false,0) = a; generalize v (false,1) = b; generalize v (false,2) = c
  generalize v (true,0) = d; generalize v (true,1) = e; generalize v (true,2) = f
  revert a b c d e f h
  decide

end Hexagon
end Mettapedia.Combinatorics.WitnessRigidity
