import Mettapedia.Combinatorics.WitnessRigidity.CoincidentTable

/-!
# Substitution of variables and constants preserves formal gate bounds
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Coincident
open Finset MvPolynomial BooleanSlice
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {R : Type*} [CommRing R]

noncomputable section

variable {f g : Finset V → R} {n m : ℕ}

variable {W : Type*} {p : MvPolynomial V R}

def subst (u : V → MvPolynomial W R) := eval₂Hom C u

omit [DecidableEq V] [Fintype V] in
theorem route {S T : Set (MvPolynomial V R)} (h : Make S T n)
    (u : V → MvPolynomial W R) {B : Set (MvPolynomial W R)} (hu : ∀ i, Gate B (u i)) :
    Make (subst u '' S ∪ B) (subst u '' T ∪ B) n := by
  induction h with
  | sub h => exact .sub (Set.union_subset_union_left _ (Set.image_mono h))
  | @next S T f n g _ ih =>
    rw [Set.image_insert_eq,Set.insert_union] at ih
    refine Make.next ?_ ih
    cases g with
    | var i =>
      rw [subst,eval₂Hom_X']
      exact (hu i).mono Set.subset_union_right
    | const r =>
      rw [subst,eval₂Hom_C]
      exact .const r
    | add hf hg =>
      rw [map_add]
      exact .add (Or.inl (Set.mem_image_of_mem _ hf)) (Or.inl (Set.mem_image_of_mem _ hg))
    | mul hf hg =>
      rw [map_mul]
      exact .mul (Or.inl (Set.mem_image_of_mem _ hf)) (Or.inl (Set.mem_image_of_mem _ hg))

omit [DecidableEq V] [Fintype V] in
theorem transport {S T : Set (MvPolynomial V R)} (h : Make S T n)
    (u : V → MvPolynomial W R) (hu : ∀ i, Gate ∅ (u i)) :
    Make (subst u '' S) (subst u '' T) n := by
  simpa only [Set.union_empty] using route h u hu

omit [DecidableEq V] [Fintype V] in
theorem replacement (h : Cost p n) (u : V → MvPolynomial W R)
    (hu : ∀ i, Gate ∅ (u i)) : Cost (subst u p) n := by
  have hh := transport h u hu
  rw [Set.image_empty,Set.image_singleton] at hh
  exact hh

omit [DecidableEq V] [Fintype V] in
theorem subst_eval (p : MvPolynomial V R) (u : V → MvPolynomial W R) (x : W → R) :
    eval x (subst u p) = eval (fun i => eval x (u i)) p := by
  have he : (eval x).comp (subst u) = eval (fun i => eval x (u i)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,subst,eval₂Hom_C,eval_C]
    intro i
    simp only [RingHom.comp_apply,subst,eval₂Hom_X',eval_X]
  exact DFunLike.congr_fun he p

def wire (R : Type*) [CommRing R] : V ⊕ V → MvPolynomial V R :=
  Sum.elim X (fun _ => 1)

omit [DecidableEq V] [Fintype V] in
theorem wire_gate (i : V ⊕ V) : Gate ∅ (wire R i) := by
  cases i with
  | inl a => exact .var a
  | inr b => simpa [wire] using Gate.const (V := V) (S := ∅) (1 : R)

theorem wire_eval (s : Finset V) (p : MvPolynomial (V ⊕ V) R) :
    eval (point R s) (subst (wire R) p) = eval (point R (s.disjSum univ)) p := by
  rw [subst_eval]
  apply congrArg (fun x => eval x p)
  funext i
  cases i <;> simp [point,wire]

end

end Mettapedia.Combinatorics.WitnessRigidity.Coincident
