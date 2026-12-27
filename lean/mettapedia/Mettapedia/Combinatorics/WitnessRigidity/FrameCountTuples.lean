import Mettapedia.Combinatorics.WitnessRigidity.FrameCountExtension

/-!
# Independent tuples subject to one nonvanishing test per vector
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FrameCount
open Finset Submodule Module
open scoped Classical

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [Fintype V] {k n : ℕ}

noncomputable section

def tested (f : Fin k → V →ₗ[K] K) : Finset (Fin k → V) :=
  univ.filter (fun x => LinearIndependent K x ∧ ∀ i, f i (x i) ≠ 0)

def count (f : Fin k → V →ₗ[K] K) : ℚ := (tested f).card

omit [Fintype K] in
theorem mem_tested {f : Fin k → V →ₗ[K] K} {x : Fin k → V} :
    x ∈ tested f ↔ LinearIndependent K x ∧ ∀ i, f i (x i) ≠ 0 := by
  simp [tested]

omit [Fintype K] in
theorem empty (f : Fin 0 → V →ₗ[K] K) : count f = 1 := by
  have a : tested f = univ := by
    ext x
    exact mem_tested.trans (iff_of_true ⟨linearIndependent_empty_type,fun i => i.elim0⟩
      (mem_univ _))
  simp [count,a]

omit [Fintype K] in
theorem cons_iff (g : V →ₗ[K] K) (f : Fin k → V →ₗ[K] K) (v : V) (x : Fin k → V) :
    Fin.cons v x ∈ tested (Fin.cons g f) ↔ x ∈ tested f ∧ v ∈ extend g x := by
  simp only [mem_tested,linearIndependent_finCons,Fin.forall_fin_succ,Fin.cons_zero,
    Fin.cons_succ,extend,mem_filter,mem_hits]
  tauto

omit [Fintype K] in
theorem sum_extensions (g : V →ₗ[K] K) (f : Fin k → V →ₗ[K] K) :
    count (Fin.cons g f) = ∑ x ∈ tested f, ((extend g x).card : ℚ) := by
  unfold count
  rw [← Nat.cast_sum,← card_sigma]
  congr 1
  symm
  apply card_bij (fun (t : Σ _ : Fin k → V, V) _ => Fin.cons t.2 t.1)
  · intro t h
    exact (cons_iff ..).mpr (mem_sigma.mp h)
  · rintro ⟨x,v⟩ _ ⟨y,w⟩ _ e
    have a : v = w := congrFun e 0
    have b : x = y := funext fun i => by simpa using congrFun e i.succ
    subst w
    subst y
    rfl
  intro x h
  have e : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
  exact ⟨⟨Fin.tail x,x 0⟩,mem_sigma.mpr ((cons_iff ..).mp (e.symm ▸ h)),e⟩

omit [Fintype K] in
theorem zero_first (f : Fin k → V →ₗ[K] K) :
    count (Fin.cons (0 : V →ₗ[K] K) f) = 0 := by
  rw [sum_extensions]
  simp [extend,hits]

end

end Mettapedia.Combinatorics.WitnessRigidity.FrameCount
