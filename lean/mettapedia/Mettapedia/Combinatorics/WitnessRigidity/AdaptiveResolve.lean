import Mettapedia.Combinatorics.WitnessRigidity.AdaptiveThree

/-!
# Finding a label from linear observations

Whenever the available linear observations separate the possible
messages and depend on the input only through the message, adaptive
queries recover it within two trits of the counting bound.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Adaptive

open Observation

open Circuit
variable {Y X B : Type*} {D : Submodule F (Y → F)} {A : Finset Y}
  {p : B → X → F} {w : B → ℕ} {S : Set X} {V : Set (X → F)}
  {u : X → Y} {n : ℕ}

inductive Resolves (D : Submodule F (Y → F)) : Finset Y → ℕ → Prop
  | done {T : Finset Y} (small : #T ≤ 1) : Resolves D T 0
  | step {T : Finset Y} {q : ℕ} (f : D)
      (rest : ∀ a, Resolves D (part T f.val a) q) : Resolves D T (q+1)

theorem split [Fintype D] (h : Separates D) (size : Room n #A) :
    Resolves D A (n+2) := by
  induction n generalizing A with
  | zero =>
    obtain ⟨f,t⟩ := split_six h (ends size)
    apply Resolves.step f
    intro b
    obtain ⟨g,r⟩ := small h (t b)
    exact Resolves.step g (fun c => .done (r c))
  | succ n ih =>
    obtain ⟨f,t⟩ := shrink h size
    exact .step f (fun b => ih (t b))

def Affordable (D : Submodule F (Y → F)) (V : Set (X → F)) (u : X → Y) :=
  ∀ f : D, (fun x => f.val (u x)) ∈ power V 1

theorem Resolves.run (tree : Resolves D A n) (cost : Affordable D V u)
    (vals : ∀ x ∈ S, u x ∈ A)
    (read : ∀ U : Set X, U ⊆ S → (∀ x ∈ U, ∀ y ∈ U, u x = u y) →
      ∀ b, Circuit.Fits V U (w b) (p b)) :
    Queries p w V S n := by
  induction tree generalizing S with
  | done size =>
    exact .leaf (read _ (Set.Subset.refl _)
      (fun x hx y hy => card_le_one.mp size _ (vals x hx) _ (vals y hy)))
  | step f _ ih =>
    apply Queries.node (fits (cost f))
    intro a
    exact ih a (fun x hx => mem_filter.mpr ⟨vals x hx.1,hx.2⟩)
      fun U sub => read U fun x hx => (sub hx).1

theorem recover [Fintype D] (h : Separates D) (size : #A ≤ 3^n)
    (cost : Affordable D V u) (vals : ∀ x ∈ S, u x ∈ A)
    (read : ∀ U : Set X, U ⊆ S → (∀ x ∈ U, ∀ y ∈ U, u x = u y) →
      ∀ b, Circuit.Fits V U (w b) (p b)) :
    Queries p w V S (n+2) :=
  (split h (starts size)).run cost vals read

end Adaptive
end Mettapedia.Combinatorics.WitnessRigidity
