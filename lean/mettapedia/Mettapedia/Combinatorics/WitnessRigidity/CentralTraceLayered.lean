import Mettapedia.Combinatorics.WitnessRigidity.CutGapExtension

/-!
# Size of a homogeneous layered algebraic branching program

The output table lists coefficients on words. Each step adds a
layer of a vertices, with one scalar per letter and directed edge.
The sink contributes exactly one vertex.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
open Finset Matrix PrefixRank BezoutWidth
open scoped Classical

variable {E F R : Type*} [CommRing R] {n a b s t i j : ℕ}

inductive Layered {E R : Type*} [CommRing R] :
    {n a : ℕ} → (Fin a → Word E n → R) → ℕ → Prop where
  | stop : Layered (n := 0) (a := 1) (fun _ _ => 1) 1
  | step {n a b t : ℕ} {f : Fin a → Word E (n+1) → R}
      {g : Fin b → Word E n → R} (M : E → Matrix (Fin a) (Fin b) R)
      (next : Layered g t)
      (eq : ∀ i x y, f i (PrefixRank.cons x y) = ∑ j, M x i j * g j y) :
      Layered f (a+t)

def Produces (f : Word E n → R) (s : ℕ) :=
  Layered (a := 1) (fun _ => f) s

theorem single (f : Fin a → Word E 1 → R) : Layered f (a+1) := by
  refine Layered.step (n := 0) (b := 1)
    (fun x => Matrix.of fun i _ => f i (fun _ => x)) .stop ?_
  intro i x y
  have e : PrefixRank.cons x y = fun _ => x := by
    funext j
    rw [show j = 0 by omega]
    simp [PrefixRank.cons]
  simp [e]

theorem layered_cost {f : Fin a → Word E n → R} (p : Layered f s) : a ≤ s := by
  cases p with
  | stop => exact le_rfl
  | step => exact Nat.le_add_right _ _

theorem relabel {f : Fin a → Word E n → R} (p : Layered f s) (k : F → E) :
    Layered (fun i (x : Word F n) => f i (k ∘ x)) s := by
  induction p with
  | stop => exact .stop
  | step M _ eq ih =>
    refine Layered.step (M ∘ k) ih ?_
    intro i x y
    have e : k ∘ PrefixRank.cons x y = PrefixRank.cons (k x) (k ∘ y) := by
      funext j
      cases j using Fin.cases <;> simp [PrefixRank.cons]
    rw [e,eq]
    rfl

end Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
