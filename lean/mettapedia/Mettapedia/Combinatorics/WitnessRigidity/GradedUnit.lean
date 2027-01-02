import Mettapedia.Combinatorics.WitnessRigidity.GradedCover

/-!
# Relating the graded rank bound to observation degree

Unit prices recover the ordinary power filtration exactly. The
generators of each subsystem can be arbitrary field-valued functions.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity.Graded

open Observation

variable {I X K B : Type*} [Field K] [Fintype I] {v : I → X → K}
  {a : I →₀ ℕ} {d r : ℕ} {A : Finset I}

theorem word_single (v : I → X → K) (i : I) :
    word v (Finsupp.single i 1) = v i := by
  classical
  ext x
  simp [word,Finsupp.single_apply]

theorem word_sum {T : Type*} (v : I → X → K) (U : Finset T) (f : T → I →₀ ℕ) :
    word v (∑ i ∈ U, f i) = ∏ i ∈ U, word v (f i) := by
  classical
  induction U using Finset.induction_on with
  | empty => ext x; simp [word]
  | @insert i U hi ih => rw [sum_insert hi,prod_insert hi,word_add,ih]

theorem word_power (sub : a.support ⊆ A) :
    word v a ∈ power (v '' (A : Set I)) (Finsupp.degree a) := by
  let V := v '' (A : Set I)
  have gen (i) (m : i ∈ a.support) (n : ℕ) :
      (fun x => v i x ^ n) ∈ power V n := by
    induction n with
    | zero => simpa using constant (X := X) (V := V) (d := 0) 1
    | succ n ih =>
      have h := observe (show v i ∈ V from ⟨i,sub m,rfl⟩)
      simpa only [pow_succ] using multiply ih h
  rw [Finsupp.degree_apply]
  convert product a.support (fun i x => v i x ^ a i) a (fun i h => gen i h _) using 1
  funext x
  exact (Finsupp.prod_fintype a (fun i n => v i x ^ n) (by simp)).symm

theorem unit_space (v : I → X → K) (A : Finset I) (d : ℕ) :
    space v Finsupp.degree A d = power (v '' (A : Set I)) d := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,⟨sub,le⟩,rfl⟩
    exact power_mono le (word_power sub)
  apply Submodule.span_le.mpr
  rintro _ ⟨n,hn,u,hu,rfl⟩
  choose i m eq using hu
  let f (j : Fin n) : I →₀ ℕ := Finsupp.single (i j) 1
  refine Submodule.subset_span ⟨∑ j, f j,⟨?_,?_⟩,?_⟩
  · apply Finsupp.support_finsetSum.trans
    exact biUnion_subset.mpr fun j _ =>
      Finsupp.support_single_subset.trans (singleton_subset_iff.mpr (m j))
  · simpa [f,Finsupp.degree_single] using hn
  rw [word_sum]
  funext x
  simp only [f,word_single,Finset.prod_apply,eq]

theorem unit_all (v : I → X → K) (d : ℕ) :
    space v Finsupp.degree univ d = power (Set.range v) d := by simp [unit_space]

theorem observation_cover [Fintype X] [Fintype B] {A : B → Finset I}
    (v : I → X → K) (d : ℕ) (pos : 0 < r)
    (many : ∀ i, ∃ T : Finset B, #T = r ∧ ∀ b ∈ T, i ∈ A b) :
    finrank K (power (Set.range v) d) ^ r ≤ ∏ b, profile v Finsupp.degree (A b) d := by
  rw [← unit_all]
  exact cover v Finsupp.degree d pos many

end Mettapedia.Combinatorics.WitnessRigidity.Graded
