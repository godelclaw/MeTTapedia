import Mettapedia.Combinatorics.WitnessRigidity.UniversalProbeCriterion

/-!
# Adaptive queries and the exact cost of certifying the diagonal example
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
open scoped Classical
open Finset Cross Cross.Ternary Turn LocalProbe


/-- A deterministic decision tree with arbitrary queries and replies. -/
inductive Tree (X R : Type*) where
  | answer (b : Bool)
  | ask (x : X) (k : R → Tree X R)

variable {X R : Type*}

def Tree.run (f : X → R) : Tree X R → List X × Bool
  | .answer b => ([],b)
  | .ask x k => let w := Tree.run f (k (f x))
                (x :: w.1,w.2)

theorem Tree.agree (t : Tree X R) (f g : X → R)
    (h : ∀ x ∈ (t.run f).1, g x = f x) : t.run g = t.run f := by
  induction t with
  | answer b => rfl
  | ask x k ih =>
    simp only [Tree.run] at h ⊢
    rw [h x (by simp),ih (f x) (fun y m => h y (by simp [m]))]

variable {I : Type*} [DecidableEq I] [Fintype I]

abbrev Response (I : Type*) := Output I × (Word I →ₗ[F] Output I)

def reply (d : Output I) (L : Word I →ₗ[F] Output I)
    (B : Word I →ₗ[F] Word I →ₗ[F] Output I) (x : Word I) : Response I :=
  (eval d L B x,jacobian L B x)

def base (I : Type*) := reply (offset I 0) (slope 0 0) (form 0)

/-- Correctness is required only on separating maps. -/
def correct (t : Tree (Word I) (Response I)) :=
  ∀ (d : Output I) (L : Word I →ₗ[F] Output I) (B : Word I →ₗ[F] Word I →ₗ[F] Output I),
    (∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y) →
    ((t.run (reply d L B)).2 = true ↔ Test d L B)

theorem transcript (t : Tree (Word I) (Response I)) (c : correct t) :
    certifies (t.run (base I)).1.get := by
  intro d L B sep h
  have e : (t.run (base I)).2 = true :=
    (c _ _ _ (separates 0 0)).mpr (square_iff.mpr rfl)
  apply (c _ _ _ sep).mp
  rw [t.agree (base I) (reply d L B) ?_]
  · exact e
  intro x m
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp m
  exact Prod.ext (h j).1 (h j).2

theorem adaptive [Nonempty I] (t : Tree (Word I) (Response I)) (c : correct t) :
    2 * Fintype.card I + 1 ≤ (t.run (base I)).1.length := by
  simpa using minimum (transcript t c)

end Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
