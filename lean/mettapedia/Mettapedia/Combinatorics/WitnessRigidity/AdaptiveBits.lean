import Mettapedia.Combinatorics.WitnessRigidity.AdaptiveResolve

/-!
# The counting lower bound for exact recovery and an application to pairs
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Adaptive

open Observation

open Circuit
variable {Y X B : Type*} {D : Submodule F (Y → F)} {A : Finset Y}
  {p : B → X → F} {w : B → ℕ} {S : Set X} {V : Set (X → F)}
  {u : X → Y} {n : ℕ}

theorem Resolves.count (tree : Resolves D A n) : #A ≤ 3^n := by
  induction tree with
  | done e => simpa
  | @step T q f _ ih =>
    have t : #T = #(part T f.val 0) + #(part T f.val (0+1)) + #(part T f.val (0-1)) :=
      by simpa using split_sum (A := T) f.val 0 (fun _ => 1)
    rw [pow_succ]
    have := ih 0
    have := ih (0+1)
    have := ih (0-1)
    omega

variable [Fintype B] [DecidableEq B]

def rightBits (x : Finset (B × Bool)) := univ.filter (fun b => (b,true) ∈ x)

omit [Fintype B] in
theorem separates_bits : Separates (power (bits F (id : Finset B → _)) 1) := by
  intro x y ne
  obtain ⟨i,t⟩ : ∃ i, ¬ (i ∈ x ↔ i ∈ y) := by
    by_contra! h
    exact ne (Finset.ext h)
  refine ⟨⟨_,read_bit F id i⟩,?_⟩
  change bit F i x ≠ bit F i y
  by_cases a : i ∈ x <;> by_cases b : i ∈ y <;> simp [bit,a,b] at t ⊢

theorem cheap :
    Affordable (power (bits F id) 1) (bits F id) (rightBits (B := B)) := by
  intro f
  apply pullback (e := 1) (d := 1) _ _ f.property
  rintro _ ⟨i,rfl⟩
  convert read_bit F id (i,true) using 1
  funext x
  simp [bit,rightBits]

end Adaptive
end Mettapedia.Combinatorics.WitnessRigidity
