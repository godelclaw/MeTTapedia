import Mettapedia.Combinatorics.WitnessRigidity.BezoutWidthRows

/-!
# Inner rank, row generators and recovery of the middle states

A matrix factors through w coordinates if its inner rank is at most w.
For a Bézout ring we can arrange that every generating row is itself
a linear combination of the given rows.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BezoutWidth
open Finset Matrix PrefixRank
open scoped Classical

variable {A B R : Type*} [CommRing R] {w : ℕ}

open Submodule

def Through (M : Matrix A B R) (w : ℕ) :=
  ∃ (L : Matrix A (Fin w) R) (G : Matrix (Fin w) B R), M = L * G

def Recoverable [Fintype A] (M : Matrix A B R) (w : ℕ) :=
  ∃ (L : Matrix A (Fin w) R) (C : Matrix (Fin w) A R), M = L * (C * M)

theorem Through.sub {U V : Type*} {M : Matrix A B R} (h : Through M w)
    (r : U → A) (c : V → B) : Through (M.submatrix r c) w := by
  obtain ⟨L,G,rfl⟩ := h
  exact ⟨L.submatrix r id,G.submatrix id c,by ext; rfl⟩

theorem Through.left [Fintype A] {U : Type*} {M : Matrix A B R} (h : Through M w)
    (C : Matrix U A R) : Through (C * M) w := by
  obtain ⟨L,G,rfl⟩ := h
  exact ⟨C * L,G,(Matrix.mul_assoc _ _ _).symm⟩

theorem Through.one (f : A → R) (g : B → R) :
    Through (Matrix.of fun i j => f i * g j) 1 := by
  refine ⟨Matrix.of fun i _ => f i,Matrix.of fun _ j => g j,?_⟩
  ext i j
  simp [Matrix.mul_apply]

theorem Recoverable.through [Fintype A] {M : Matrix A B R} (h : Recoverable M w) :
    Through M w := by
  obtain ⟨L,C,e⟩ := h
  exact ⟨L,C * M,e⟩

theorem coordinates [Fintype B] {D : Type*} (M : Matrix A D R) (G : Matrix B D R)
    (le : span R (Set.range M.row) ≤ span R (Set.range G.row)) :
    ∃ L : Matrix A B R, M = L * G := by
  have h (a : A) : M.row a ∈ span R (Set.range G.row) := le (subset_span ⟨a,rfl⟩)
  choose c hc using fun a => (mem_span_range_iff_exists_fun R).mp (h a)
  refine ⟨Matrix.of c,?_⟩
  ext a d
  simpa [Matrix.mul_apply] using (congrFun (hc a) d).symm

theorem recover [Fintype A] [IsBezout R] (M : Matrix A (Fin w) R) :
    Recoverable M w := by
  obtain ⟨g,e⟩ := generators M.row
  obtain ⟨L,hL⟩ := coordinates M (Matrix.of g) e.ge
  obtain ⟨C,hC⟩ := coordinates (Matrix.of g) M e.le
  exact ⟨L,C,hC ▸ hL⟩

theorem recoverable_iff [Fintype A] [IsBezout R] (M : Matrix A B R) :
    Recoverable M w ↔ Through M w := by
  refine ⟨Recoverable.through,?_⟩
  rintro ⟨L,G,rfl⟩
  obtain ⟨T,C,h⟩ := recover L
  refine ⟨T,C,?_⟩
  simpa only [Matrix.mul_assoc] using congrArg (fun U => U * G) h

/-- Testing recovery on columns indexed by finite subsets of R suffices. -/
theorem bezout_iff (R : Type*) [CommRing R] :
    IsBezout R ↔ ∀ (s : Finset R) (M : Matrix s (Fin 1) R), Recoverable M 1 := by
  constructor
  · intro h s M
    exact recover M
  · intro h
    constructor
    intro I fg
    obtain ⟨s,e⟩ := fg
    let M : Matrix s (Fin 1) R := Matrix.of fun i _ => i.val
    obtain ⟨L,C,eq⟩ := h s M
    let a := (C * M) 0 0
    refine ⟨⟨a,?_⟩⟩
    rw [← e]
    apply le_antisymm
    · refine span_le.mpr ?_
      intro x hx
      let i : s := ⟨x,hx⟩
      have ex : x = L i 0 * a := by
        have E := congrArg (fun N => N i 0) eq
        simpa [a,Matrix.mul_apply,M,i] using E
      exact mem_span_singleton.mpr ⟨L i 0,ex.symm⟩
    · rw [span_singleton_le_iff_mem]
      unfold a
      rw [Matrix.mul_apply]
      apply Submodule.sum_mem
      intro i _
      exact smul_mem _ (C 0 i) (subset_span (show i.val ∈ (s : Set R) from i.property))

end Mettapedia.Combinatorics.WitnessRigidity.BezoutWidth
