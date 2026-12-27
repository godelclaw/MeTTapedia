import Mettapedia.Combinatorics.WitnessRigidity.AssignmentTraceRectangles
import Mettapedia.Combinatorics.WitnessRigidity.CrossExchangeSwap

/-!
# A variable outside the reachable directions must avoid every free position
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AssignmentTrace
open Finset Matrix MvPolynomial PrimitiveRows WideMinors GenericCompletion
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

open LaminarMinors MonomialChart ReachableRows

variable [Field K] {s : Finset (Fin r)} {j : Fin r → J} {D : Table r J K} {B : Table r J (Poly σ K)} [Fintype σ] {U : σ → Set (Fin r × J)}

variable {A : Table r J (Poly σ K)} {φ : Poly σ K →+* Poly σ K}

theorem form (f : Frame A s B) (transfer : A.map φ = board K U)
    (fixed : ∀ i : s, (B.map φ) i.val = C ∘ D i.val) :
    Form s D (B.map φ) (powers U) := by
  refine ⟨fixed,fun i hi l => ?_⟩
  have eq := board_power K U i l
  rw [← transfer] at eq
  simpa only [Matrix.map_apply,f.keep i hi] using eq

theorem updated (f : Frame A s B) (transfer : A.map φ = board K U)
    (fixed : ∀ i : s, (B.map φ) i.val = C ∘ D i.val) (i : Fin r) {k : Fin r} (hk : k ∉ s) :
    Form s D ((B.updateRow k (A i)).map φ) (replace U i k) := by
  rw [map_updateRow]
  constructor
  · intro l
    have ne : l.val ≠ k := fun eq => hk (eq ▸ l.property)
    rw [updateRow_ne ne]
    exact fixed l
  intro t ht l
  by_cases eq : t = k
  · subst t
    rw [updateRow_self,replace,ite_eq_left rfl]
    have h := board_power K U i l
    rw [← transfer] at h
    exact h
  rw [updateRow_ne eq,replace,ite_eq_right eq]
  exact (form f transfer fixed).mono t ht l

variable [Fintype J]

theorem blocked (big : Large A) (f : Frame A s B) (sat : Closed A s B)
    (dirs : Directions A) (root : 1 ∈ outputs A) (transfer : A.map φ = board K U)
    (fixed : ∀ i : s, (B.map φ) i.val = C ∘ D i.val) (hj : Function.Injective j)
    (size : (minors (B.map φ) j).support.card = (minors (hybrid s D) j).support.card)
    {e : σ} {L : Set (Fin r)} {R : Set J} (rect : U e = L ×ˢ R) (out : flag K L ∉ outputs A)
    {x : Finset (Fin r)} (card : x.card = s.card) (free : FreeOn s D j x)
    {l : Fin r} (hl : l ∉ x) : j l ∉ R := by
  obtain ⟨i,_,k,hk,diff,large⟩ := CrossExchange.crossing big f sat root out
  have eq := CrossExchange.support φ big f sat dirs hk large j
  have power := AssignmentTrace.compare (form f transfer fixed) (updated f transfer fixed i hk)
    hj size eq e (ordered rect i k) card free hl hk
  exact exclude rect diff power

end Mettapedia.Combinatorics.WitnessRigidity.AssignmentTrace
