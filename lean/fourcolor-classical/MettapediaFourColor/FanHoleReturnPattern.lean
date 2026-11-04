import MettapediaFourColor.FanHoleFaces

/-!
# Short return patterns for a fan filling

The root edge joins two vertex cycles. Deleting its six specified darts
requires at most three steps of this joined rotation to reach the next
retained dart. These finite incidence identities leave every exterior
rotation unrestricted.
-/

namespace FourColor.FanHoleStar

open Equiv Equiv.Perm

variable {n : ℕ} [NeZero n]

def joinFlip : Perm (Position n) := swap (0,0) (1,0)

def rotatePosition (p : Position n) : Position n :=
  if p.1 = 0 then (0,p.2+1) else if p.1 = 1 then (2,p.2) else (1,p.2-1)

def localStep (p : Position n) : Position n := rotatePosition (joinFlip p)

def returnLength (p : Position n) : ℕ :=
  if p.1 = 0 ∧ p.2 = -2 then 3
  else if p.1 = 3 ∧ p.2 = 0 then 2
  else if p.1 = 3 ∧ p.2 = 1 then 3
  else if p.1 = 3 ∧ p.2 = 2 then 2
  else 1

/-- The known predecessor of a position moved by the face swap. -/
def swapPredecessor (p : Position n) : Position n :=
  if p = (1,1) then (3,2)
  else if p = (2,1) then (1,1)
  else if p = (0,-1) then (0,-2)
  else (1,0)

def ReturnFacts (m : ℕ) [NeZero m] : Prop :=
  (∀ p : Position m, p.1 ≠ 2 → (joinFlip p).1 ≠ 2) ∧
  (∀ p : Position m, p.1 = 2 → joinFlip p = p ∧
    faceSwap (reversePosition p) = reversePosition p) ∧
  (∀ p : Position m, faceSwap p ≠ p →
    (swapPredecessor p).1 ≠ 2 ∧ rotatePosition (swapPredecessor p) = p) ∧
  (∀ p : Position m, p ∉ erasedPositions → p.1 ≠ 2 →
    0 < returnLength p ∧ returnLength p ≤ 3 ∧
    (faceSwap (reversePosition p)).1 ≠ 3 ∧
    (localStep^[returnLength p]) p = faceSwap (innerFace (faceSwap (reversePosition p))) ∧
    (∀ j : Fin 4, j.val < returnLength p → ((localStep^[j.val]) p).1 ≠ 2) ∧
    (∀ j : Fin 4, 0 < j.val → j.val < returnLength p →
      (localStep^[j.val]) p ∈ erasedPositions))

private theorem fiveReturnFacts : ReturnFacts 5 := by
  unfold ReturnFacts
  refine ⟨?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem sixReturnFacts : ReturnFacts 6 := by
  unfold ReturnFacts
  refine ⟨?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem returnFacts (allowed : n = 5 ∨ n = 6) : ReturnFacts n := by
  rcases allowed with rfl | rfl
  · exact fiveReturnFacts
  · exact sixReturnFacts

end FourColor.FanHoleStar
