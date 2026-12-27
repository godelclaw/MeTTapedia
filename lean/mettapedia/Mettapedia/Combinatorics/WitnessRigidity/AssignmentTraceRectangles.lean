import Mettapedia.Combinatorics.WitnessRigidity.AssignmentTraceOutside
import Mettapedia.Combinatorics.WitnessRigidity.KernelDerivativeRectangles

/-!
# Changing one row of rectangle exponents is coordinatewise monotone
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AssignmentTrace
open Finset Matrix MvPolynomial PrimitiveRows WideMinors GenericCompletion
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

open LaminarMinors MonomialChart ReachableRows

variable [Field K] {s : Finset (Fin r)} {j : Fin r → J} {D : Table r J K} {B : Table r J (Poly σ K)} [Fintype σ] {U : σ → Set (Fin r × J)}

noncomputable def powers (U : σ → Set (Fin r × J)) (i : Fin r) (l : J) : σ →₀ ℕ :=
  ∑ e ∈ through U (i,l), Finsupp.single e 1

theorem board_power (K : Type*) [Field K] (U : σ → Set (Fin r × J)) (i : Fin r) (l : J) :
    board K U i l = monomial (powers U i l) 1 := by
  have eq := product_term (through U (i,l)) (fun e => Finsupp.single e 1) (fun _ => (1 : K))
  rw [prod_const_one] at eq
  exact eq

theorem power_at (U : σ → Set (Fin r × J)) (i : Fin r) (l : J) (e : σ) :
    powers U i l e = if (i,l) ∈ U e then 1 else 0 := by
  simp [powers,Finsupp.finsetSum_apply,Finsupp.single_apply,through_iff]

noncomputable def replace (U : σ → Set (Fin r × J)) (i k t : Fin r) :=
  if t = k then powers U i else powers U t

theorem ordered {e : σ} {L : Set (Fin r)} {R : Set J} (rect : U e = L ×ˢ R) (i k : Fin r) :
    (∀ t ∉ s, ∀ l, powers U t l e ≤ replace U i k t l e) ∨
    (∀ t ∉ s, ∀ l, replace U i k t l e ≤ powers U t l e) := by
  by_cases hk : k ∈ L
  · right
    intro t _ l
    by_cases h : t = k
    · subst t
      by_cases hl : l ∈ R <;> by_cases hi : i ∈ L <;> simp [replace,power_at,rect,hi,hk,hl]
    simp [replace,h]
  left
  intro t _ l
  by_cases h : t = k
  · subst t; simp [replace,power_at,rect,hk]
  simp [replace,h]

theorem exclude {e : σ} {L : Set (Fin r)} {R : Set J} (rect : U e = L ×ˢ R)
    {i k : Fin r} (diff : flag K L k ≠ flag K L i) {l : J}
    (eq : powers U k l e = replace U i k k l e) : l ∉ R := by
  intro hl
  apply diff
  by_cases hi : i ∈ L <;> by_cases hk : k ∈ L <;>
    simp [replace,power_at,rect,flag,hk,hi,hl] at eq ⊢

end Mettapedia.Combinatorics.WitnessRigidity.AssignmentTrace
