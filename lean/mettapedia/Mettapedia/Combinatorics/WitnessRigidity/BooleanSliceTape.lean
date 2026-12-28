import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceModel

/-!
# Equivalence with indexed lists of gates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
open Finset MvPolynomial
open scoped Classical

variable {V : Type*} {R : Type*} [CommRing R]

noncomputable section

variable {S T U : Set (MvPolynomial V R)} {f g : MvPolynomial V R} {n m k : ℕ}

def before (a : ℕ → MvPolynomial V R) (n : ℕ) := {f | ∃ i < n, a i = f}

def Valid (a : ℕ → MvPolynomial V R) (n : ℕ) :=
  ∀ i < n, Gate (before a i) (a i)

theorem initial {a : ℕ → MvPolynomial V R} (ha : Valid a n) :
    Make ∅ (before a n) n := by
  induction n with
  | zero => exact .sub (by simp [before])
  | succ n ih =>
    have h := ih (fun i hi => ha i (by omega))
    have hg := ha n (by omega)
    refine h.comp (.next hg (.sub ?_))
    rintro f ⟨i,hi,rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact Or.inr ⟨i,hlt,rfl⟩
    exact Set.mem_insert _ _

theorem append {a : ℕ → MvPolynomial V R} (ha : Valid a n)
    (hg : Gate (before a n) f) :
    ∃ b, Valid b (n+1) ∧ insert f (before a n) ⊆ before b (n+1) := by
  let b := Function.update a n f
  have he (i) (hi : i < n) : b i = a i := Function.update_of_ne hi.ne _ _
  have hn : b n = f := Function.update_self _ _ _
  refine ⟨b,?_,?_⟩
  · intro i hi
    have hu : before a i ⊆ before b i := by
      rintro p ⟨j,hj,rfl⟩
      exact ⟨j,hj,he _ (by omega)⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [he _ hlt]
      exact (ha _ hlt).mono hu
    rw [hn]
    exact hg.mono hu
  rintro p (rfl | ⟨i,hi,rfl⟩)
  · exact ⟨n,by omega,hn⟩
  exact ⟨i,by omega,he _ hi⟩

theorem Make.extend (h : Make S T m) {a : ℕ → MvPolynomial V R} (ha : Valid a n)
    (hs : S ⊆ before a n) : ∃ b, Valid b (n+m) ∧ T ⊆ before b (n+m) := by
  induction h generalizing n a with
  | @sub S T m ht =>
    induction m with
    | zero => exact ⟨a,ha,ht.trans hs⟩
    | succ k ih =>
      obtain ⟨b,hb,hc⟩ := ih
      obtain ⟨c,hc',hd⟩ := append hb (.const 0)
      rw [Nat.add_succ]
      exact ⟨c,hc',hc.trans ((Set.subset_insert _ _).trans hd)⟩
  | next g _ ih =>
    obtain ⟨b,hb,hc⟩ := append ha (g.mono hs)
    rw [Nat.add_succ,← Nat.succ_add]
    exact ih hb ((Set.insert_subset_insert hs).trans hc)

theorem cost_iff : Cost f n ↔ ∃ a, Valid a n ∧ f ∈ before a n := by
  constructor
  · intro h
    obtain ⟨a,ha,hb⟩ := Make.extend h (a := fun _ => 0) (n := 0)
      (by simp [Valid]) (Set.empty_subset _)
    rw [zero_add] at ha hb
    exact ⟨a,ha,hb (Set.mem_singleton _)⟩
  rintro ⟨a,ha,hb⟩
  exact (initial ha).target (Set.singleton_subset_iff.mpr hb)

theorem gate_iff (a : ℕ → MvPolynomial V R) (n : ℕ) :
    Gate (before a n) f ↔ (∃ i : V, f = X i) ∨ (∃ r : R, f = C r) ∨
      (∃ i < n, ∃ j < n, f = a i + a j) ∨ (∃ i < n, ∃ j < n, f = a i * a j) := by
  constructor
  · intro hg
    cases hg with
    | var i => exact Or.inl ⟨i,rfl⟩
    | const r => exact Or.inr (Or.inl ⟨r,rfl⟩)
    | add hf hg =>
      obtain ⟨i,hi,rfl⟩ := hf
      obtain ⟨j,hj,rfl⟩ := hg
      exact Or.inr (Or.inr (Or.inl ⟨i,hi,j,hj,rfl⟩))
    | mul hf hg =>
      obtain ⟨i,hi,rfl⟩ := hf
      obtain ⟨j,hj,rfl⟩ := hg
      exact Or.inr (Or.inr (Or.inr ⟨i,hi,j,hj,rfl⟩))
  rintro (⟨i,rfl⟩ | ⟨r,rfl⟩ | ⟨i,hi,j,hj,rfl⟩ | ⟨i,hi,j,hj,rfl⟩)
  · exact .var i
  · exact .const r
  · exact .add ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩
  exact .mul ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
