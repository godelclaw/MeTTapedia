import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Arithmetic circuits with all sources charged and unrestricted reuse
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
open Finset MvPolynomial
open scoped Classical

variable {V : Type*} {R : Type*} [CommRing R]

noncomputable section

variable {S T U : Set (MvPolynomial V R)} {f g : MvPolynomial V R} {n m k : ℕ}

inductive Gate (S : Set (MvPolynomial V R)) : MvPolynomial V R → Prop
  | var (v : V) : Gate S (X v)
  | const (a : R) : Gate S (C a)
  | add {f g : MvPolynomial V R} (hf : f ∈ S) (hg : g ∈ S) : Gate S (f + g)
  | mul {f g : MvPolynomial V R} (hf : f ∈ S) (hg : g ∈ S) : Gate S (f * g)

theorem Gate.mono (h : Gate S f) (hS : S ⊆ T) : Gate T f := by
  cases h with
  | var i => exact .var i
  | const a => exact .const a
  | add hf hg => exact .add (hS hf) (hS hg)
  | mul hf hg => exact .mul (hS hf) (hS hg)

inductive Make : Set (MvPolynomial V R) → Set (MvPolynomial V R) → ℕ → Prop
  | sub {S T : Set (MvPolynomial V R)} {n : ℕ} (h : T ⊆ S) : Make S T n
  | next {S T : Set (MvPolynomial V R)} {f : MvPolynomial V R} {n : ℕ} (g : Gate S f) (run : Make (insert f S) T n) : Make S T (n+1)

def Cost (f : MvPolynomial V R) (n : ℕ) := Make ∅ {f} n

theorem Make.more (h : Make S T n) (hn : n ≤ m) : Make S T m := by
  induction h generalizing m with
  | sub h => exact .sub h
  | next g _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .next g (ih (by omega))

theorem Make.target (h : Make S T n) (ht : U ⊆ T) : Make S U n := by
  induction h with
  | sub h => exact .sub (ht.trans h)
  | next g _ ih => exact .next g (ih ht)

theorem Make.lift (h : Make S T n) (hu : S ⊆ U) : Make U (T ∪ U) n := by
  induction h generalizing U with
  | sub h => exact .sub (Set.union_subset (h.trans hu) (Set.Subset.refl _))
  | @next S T f n g _ ih =>
    apply Make.next (g.mono hu)
    have hh := ih (show insert f S ⊆ insert f U from Set.insert_subset_insert hu)
    exact hh.target (Set.union_subset_union_right _ (Set.subset_insert _ _))

theorem Make.comp (h : Make S T n) (h' : Make T U m) : Make S U (n+m) := by
  induction h with
  | sub h => exact ((h'.lift h).target Set.subset_union_left).more (by omega)
  | next g _ ih =>
    rw [Nat.succ_add]
    exact .next g (ih h')

theorem Make.both (h : Make S T n) (h' : Make S U m) : Make S (T ∪ U) (n+m) := by
  refine (h.lift (Set.Subset.refl S)).comp ?_
  exact (h'.lift (U := T ∪ S) Set.subset_union_right).target
    (Set.union_subset (Set.subset_union_left.trans Set.subset_union_right) Set.subset_union_left)

theorem Gate.make (g : Gate S f) : Make S {f} 1 :=
  .next g (.sub (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
