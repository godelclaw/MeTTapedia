import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingHall

/-!
# Hall inequalities for supplies with separate capacities
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset
open scoped Classical BigOperators

noncomputable section


variable {X Y Z : Type*} [Fintype X] [Fintype Z] [Preorder Y]

def above (f : X → Y) (t : Y) := univ.filter (fun x => t ≤ f x)

def Thresholds (d : X → Y) (s : Z → Y) :=
  ∀ t, (above d t).card ≤ (above s t).card

/-- Each supplier has its own slots, consumed once across all requests. -/
def Routes (d : X → Y) (s : Z → Y) (cap : Z → ℕ) :=
  ∃ f : X → (Σ z, Fin (cap z)), Function.Injective f ∧ ∀ x, d x ≤ s (f x).1

def access (d : X → Y) (s : Z → Y) (u : Finset X) :=
  u.biUnion (fun x => above s (d x))

omit [Fintype X] in
theorem mem_access {d : X → Y} {s : Z → Y} {u : Finset X} {z : Z} :
    z ∈ access d s u ↔ ∃ x ∈ u, d x ≤ s z := by
  simp [access,above]

theorem routes_iff (d : X → Y) (s : Z → Y) (cap : Z → ℕ) :
    Routes d s cap ↔ ∀ u : Finset X, u.card ≤ ∑ z ∈ access d s u, cap z := by
  let T (x : X) := (above s (d x)).sigma (fun z => (univ : Finset (Fin (cap z))))
  have hm (x : X) (w : Σ z, Fin (cap z)) : w ∈ T x ↔ d x ≤ s w.1 := by
    simp [T,above]
  have he (u : Finset X) :
      u.biUnion T = (access d s u).sigma (fun z => (univ : Finset (Fin (cap z)))) := by
    ext w
    simp only [mem_biUnion,hm,mem_sigma,mem_access,mem_univ,and_true]
  have hh (u : Finset X) : (u.biUnion T).card = ∑ z ∈ access d s u, cap z := by
    simp [he,card_sigma]
  have ht := all_card_le_biUnion_card_iff_existsInjective' T
  simp_rw [hh,hm] at ht
  exact ht.symm

theorem routes_one {d s : X → Y} [Nonempty X] :
    Routes d s (fun _ => 1) ↔ Dominated d s := by
  rw [dominated_iff]
  constructor
  · rintro ⟨f,hf,h⟩
    have hg : Function.Injective (fun x => (f x).1) := by
      intro x y he
      apply hf
      exact Sigma.ext he (heq_of_eq (Subsingleton.elim (α := Fin 1) (f x).2 (f y).2))
    exact ⟨Equiv.ofBijective _ ⟨hg,Finite.surjective_of_injective hg⟩,h⟩
  rintro ⟨σ,h⟩
  exact ⟨fun x => ⟨σ x,0⟩,fun _ _ he => σ.injective (congrArg Sigma.fst he),h⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
