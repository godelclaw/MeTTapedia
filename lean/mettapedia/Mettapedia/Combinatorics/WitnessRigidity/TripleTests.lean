import Mettapedia.Combinatorics.WitnessRigidity.TripleWord

/-!
# Compiling all local patterns before choosing a witness
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TripleCNF
open Finset CrossRead ProbeProjection
open scoped Classical

noncomputable section

variable {V I : Type*} {m : ℕ}

abbrev Clauses (I : Type*) (m : ℕ) :=
  Unit ⊕ (I × Word m × (Unit ⊕ (Fin m × Fin 3)))

def tests (s : Slots I V m) : Grid (Var V I m) (Clauses I m)
  | .inl _ => unit none true
  | .inr (i,p,.inl _) => unit (test i p 0) true
  | .inr (i,p,.inr (a,j)) =>
      meet (test i p a.succ) (test i p a.castSucc,true) (input (s i a),p a) j

variable {s : Slots I V m} {z : Bits (Var V I m)}

theorem top_true (h : models (tests s) z) : z none = true :=
  (unit_iff _ _ _).mp (h (.inl ()))

theorem test_next (h : models (tests s) z) (i : I) (p : Word m) (a : Fin m) :
    z (test i p a.succ) = true ↔ z (test i p a.castSucc) = true ∧ word s (raw z) i a = p a := by
  have hm : models (meet (test i p a.succ) (test i p a.castSucc,true)
      (input (s i a),p a)) z := fun j => h (.inr (i,p,.inr (a,j)))
  simpa only [holds,read_input s (top_true h)] using (meet_iff _ _ _ _).mp hm

theorem computed (h : models (tests s) z) (i : I) (p : Word m) (l : Fin (m+1)) :
    z (test i p l) = true ↔ MatchesTo (word s (raw z) i) p l := by
  induction l using Fin.induction with
  | zero =>
    have h₀ : z (test i p 0) = true := (unit_iff _ _ _).mp (h (.inr (i,p,.inl ())))
    exact iff_of_true h₀ (prefix_zero _ _)
  | succ a ih => rw [test_next h,prefix_next,ih]

theorem unique_code (h : models (tests s) z) : encode s (raw z) = z := by
  funext b
  rcases b with _|v|⟨i,p,l⟩
  · exact (top_true h).symm
  · rfl
  · exact Bool.eq_iff_iff.mpr ((test_iff _ _ i p l).trans (computed h i p l).symm)

theorem code_models (s : Slots I V m) (y : Bits V) : models (tests s) (encode s y) := by
  rintro (_|⟨i,p,_|⟨a,j⟩⟩)
  · exact (unit_iff _ _ _).mpr rfl
  · exact (unit_iff _ _ _).mpr ((test_iff _ _ _ _ _).mpr (prefix_zero _ _))
  · have hh : models (meet (test i p a.succ) (test i p a.castSucc,true)
        (input (s i a),p a)) (encode s y) := by
      apply (meet_iff _ _ _ _).mpr
      simp only [holds,test_iff,read_input s (z := encode s y) rfl,raw_encode,prefix_next]
    exact hh j

def chosen (s : Slots I V m) (d : Bits V) (i : I) : Lit (Var V I m) :=
  (test i (word s d i) (Fin.last m),true)

def instanceGrid (s : Slots I V m) (d : Bits V) (x : Bits I) :=
  append (tests s) none (chosen s d) x

def respects (s : Slots I V m) (d : Bits V) (x : Bits I) (y : Bits V) :=
  ∀ i, x i = false → word s y i = word s d i

theorem instance_iff (s : Slots I V m) (d : Bits V) (x : Bits I) (z : Bits (Var V I m)) :
    models (instanceGrid s d x) z ↔ ∃ y, respects s d x y ∧ encode s y = z := by
  rw [instanceGrid,append_iff _ _ _ _ _ top_true]
  constructor
  · rintro ⟨h,hc⟩
    refine ⟨raw z,?_,unique_code h⟩
    intro i hi
    exact (prefix_all _ _).mp ((computed h i _ _).mp (hc i hi))
  · rintro ⟨y,hy,rfl⟩
    exact ⟨code_models _ _,fun i hi => (test_iff _ _ _ _ _).mpr ((prefix_all _ _).mpr (hy i hi))⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.TripleCNF
