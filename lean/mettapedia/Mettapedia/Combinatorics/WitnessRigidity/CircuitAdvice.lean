import Mettapedia.Combinatorics.WitnessRigidity.CircuitPhase

/-!
# Simultaneous agreement with arbitrary shared advice

Each label can choose its own circuit, branching policy, gate alphabets
and terminal costs. Labels have nonnegative integer prices.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Circuit

open Observation

open Access
variable {X I B K : Type*} [Field K] [DecidableEq K] [Fintype I] [DecidableEq I]
  {p : X → Finset I} {r : B → I → K} {w : B → ℕ} {S : Set X} {d c : ℕ}
variable [Fintype B]

def capacity (r : B → I → K) (w : B → ℕ) (c : ℕ) :=
  #(survivors (active r) (expense w c))

theorem Runs.bound (inj : Function.Injective p) (ok : ∀ b i, r b i ≠ 0)
    (code : Runs (target r p) w (bits K p) S c) [Fintype S] :
    Fintype.card S ≤ capacity r w c :=
  overlap (p := fun x : S => p x) (A := active r) (r := combined r)
    (inj.comp Subtype.val_injective)
    (fun T i hi => ⟨combined_unit ok T i,(mem_filter.mp hi).2⟩)
    (fun T => (code.collection T).restrict)

theorem Runs.finite_bound (inj : Function.Injective p) (ok : ∀ b i, r b i ≠ 0)
    (A : Finset X) (code : Runs (target r p) w (bits K p) (A : Set X) c) :
    #A ≤ capacity r w c := by
  simpa using code.bound inj ok

variable {H : Type*} [Fintype H] [DecidableEq X] [Fintype X]

theorem priced (inj : Function.Injective p) (ok : ∀ b i, r b i ≠ 0)
    (A : H → Finset X) (price : H → ℕ) (cost : H → ℕ) (out : H → B → ℕ)
    (codes : ∀ h, Runs (target r p) (out h) (bits K p) (A h : Set X) (cost h)) :
    ∑ x, ∑ h with x ∈ A h, price h ≤ ∑ h, price h * capacity r (out h) (cost h) := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro h _
  rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
  apply Nat.mul_le_mul_left
  simpa using (codes h).finite_bound inj ok (A h)

theorem advice (inj : Function.Injective p) (ok : ∀ b i, r b i ≠ 0)
    (A : H → Finset X)
    (codes : ∀ h, Runs (target r p) w (bits K p) (A h : Set X) c)
    (cover : ∀ x, ∃ h, x ∈ A h) :
    Fintype.card X ≤ Fintype.card H * capacity r w c := by
  have t := priced inj ok A (fun _ => 1) (fun _ => c) (fun _ => w) codes
  have low : (∑ _x : X, 1) ≤ ∑ x, ∑ h with x ∈ A h, (1 : ℕ) := by
    refine sum_le_sum fun x _ => ?_
    obtain ⟨h,p⟩ := cover x
    simpa using card_pos.mpr (show (univ.filter fun a => x ∈ A a).Nonempty from
      ⟨h,mem_filter.mpr ⟨mem_univ _,p⟩⟩)
  simpa using low.trans t

end Circuit
end Mettapedia.Combinatorics.WitnessRigidity
