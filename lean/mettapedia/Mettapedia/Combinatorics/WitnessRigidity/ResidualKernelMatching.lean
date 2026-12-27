import Mettapedia.Combinatorics.WitnessRigidity.ResidualKernelStar

/-!
# Complementary permanents and a distinguished row
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ResidualKernel
open Matrix Finset EdgeRank SubsetTest Equiv
open scoped Classical

variable {K V D R : Type*} [Field K] [Fintype V] [DecidableEq V] [Fintype D]
  [DecidableEq D] [CommRing R] {p t d : ℕ}

/-- Match every residual row injectively to a letter outside both sets.
The empty residual family contributes one to disjoint pairs. -/
def Allowed (I J : Finset V) (f : D → V) :=
  Disjoint I J ∧ Function.Injective f ∧ (∀ i, f i ∉ I) ∧ (∀ i, f i ∉ J)

noncomputable def matrix (t : ℕ) (B : D → V → R) :
    Matrix (Slice V t) (Slice V t) R :=
  of (fun I J => ∑ f : D → V, if Allowed I.val J.val f then ∏ i, B i (f i) else 0)

def Free (I : Finset V) (f : D → V) :=
  Function.Injective f ∧ ∀ i, f i ∉ I

def room (I : Finset V) (f : D → V) := univ \ (I ∪ univ.image f)

omit [DecidableEq D] in
theorem available (I : Finset V) (f : D → V) (x : V) :
    x ∈ room I f ↔ x ∉ I ∧ (∀ i, f i ≠ x) := by
  simp [room,not_or]

abbrev Other (a : D) := {i : D // i ≠ a}

def fill (a : D) (x : V) (f : Other a → V) :=
  (Equiv.piSplitAt a (fun _ => V)).symm (x,f)

omit [Fintype V] [DecidableEq V] [Fintype D] in
@[simp] theorem selected (a : D) (x : V) (f : Other a → V) : fill a x f a = x := by
  simp [fill,Equiv.piSplitAt_symm_apply]

omit [Fintype V] [DecidableEq V] [Fintype D] in
@[simp] theorem other (a : D) (x : V) (f : Other a → V) (i : Other a) :
    fill a x f i.val = f i := by
  simp [fill,Equiv.piSplitAt_symm_apply,i.property]

omit [Fintype V] [DecidableEq V] [Fintype D] in
theorem embed (a : D) (x : V) (f : Other a → V) :
    Function.Injective (fill a x f) ↔ Function.Injective f ∧ ∀ i, f i ≠ x := by
  constructor
  · intro h
    exact ⟨fun i j e => Subtype.ext (h (by simpa using e)),
      fun i eq => i.property (h (by simpa using eq))⟩
  rintro ⟨inj,ne⟩ i j e
  by_cases hi : i = a
  · subst i
    by_cases hj : j = a
    · exact hj.symm
    exact False.elim (ne ⟨j,hj⟩ ((other a x f ⟨j,hj⟩).symm.trans (e.symm.trans (selected a x f))))
  by_cases hj : j = a
  · subst j
    exact False.elim (ne ⟨i,hi⟩ ((other a x f ⟨i,hi⟩).symm.trans (e.trans (selected a x f))))
  exact congrArg Subtype.val (inj (show f ⟨i,hi⟩ = f ⟨j,hj⟩ by
    rw [← other a x f ⟨i,hi⟩,← other a x f ⟨j,hj⟩]; exact e))

omit [Fintype V] [DecidableEq V] [Fintype D] in
theorem misses (I : Finset V) (a : D) (x : V) (f : Other a → V) :
    (∀ i, fill a x f i ∉ I) ↔ x ∉ I ∧ ∀ i, f i ∉ I := by
  constructor
  · intro h
    exact ⟨by simpa using h a,fun i => by simpa using h i.val⟩
  intro h i
  by_cases hi : i = a
  · simpa [hi] using h.1
  have eq : fill a x f i = f ⟨i,hi⟩ := other a x f ⟨i,hi⟩
  rw [eq]
  exact h.2 _

end Mettapedia.Combinatorics.WitnessRigidity.ResidualKernel
