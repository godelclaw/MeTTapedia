import Mettapedia.Combinatorics.WitnessRigidity.ScalarAdviceTriple

/-!
# Closure under arbitrary reuse

A state is tested by the observer alone and after multiplication
by each generator. The triple identity proves stability of this
entire collection of tests.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ScalarAdvice
open Finset Module Submodule PrefixRank CutGap
open scoped Classical

variable {K A R I U : Type*} [Field K] [CommRing R] [Algebra K R]
variable [AddCommGroup A] [Module K A] {π : R →ₗ[K] K} {τ : R →ₗ[K] A}

def Stable (τ : R →ₗ[K] A) (V : Submodule K A) (g : I → R) (x : R) :=
  τ x ∈ V ∧ ∀ i, τ (g i * x) ∈ V

variable {V : Submodule K A} {g : I → R} {x y : R}

theorem generator (unit : π 1 = 1) (test : Cubic π τ) (zero : τ 1 = 0)
    (single : ∀ i, τ (g i) ∈ V) (pairs : ∀ i j, τ (g i * g j) ∈ V)
    (i : I) (h : Stable τ V g x) : Stable τ V g (g i * x) := by
  refine ⟨h.2 i,fun j => ?_⟩
  rw [← mul_assoc]
  exact triple_closed unit test zero (single j) (single i) h.1 (pairs j i) (h.2 j) (h.2 i)

theorem scalar (r : K) (h : Stable τ V g x) :
    Stable τ V g (algebraMap K R r * x) := by
  rw [← Algebra.smul_def]
  constructor
  · rw [map_smul]
    exact V.smul_mem _ h.1
  · intro j
    rw [mul_smul_comm,map_smul]
    exact V.smul_mem _ (h.2 j)

theorem add (h : Stable τ V g x) (t : Stable τ V g y) : Stable τ V g (x+y) := by
  refine ⟨?_,fun i => ?_⟩
  · rw [map_add]
    exact V.add_mem h.1 t.1
  · rw [mul_add,map_add]
    exact V.add_mem (h.2 i) (t.2 i)

theorem action (unit : π 1 = 1) (test : Cubic π τ) (zero : τ 1 = 0)
    (single : ∀ i, τ (g i) ∈ V) (pairs : ∀ i j, τ (g i * g j) ∈ V)
    (h : y ∈ Algebra.adjoin K (Set.range g)) :
    ∀ x, Stable τ V g x → Stable τ V g (y*x) := by
  induction h using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    exact fun _ => generator unit test zero single pairs i
  | algebraMap r => exact fun _ => scalar r
  | add z t _ _ l r =>
    intro x h
    rw [add_mul]
    exact add (l x h) (r x h)
  | mul z t _ _ l r =>
    intro x h
    rw [mul_assoc]
    exact l _ (r x h)

theorem closure (unit : π 1 = 1) (test : Cubic π τ) (zero : τ 1 = 0)
    (single : ∀ i, τ (g i) ∈ V) (pairs : ∀ i j, τ (g i * g j) ∈ V)
    (h : y ∈ Algebra.adjoin K (Set.range g)) : τ y ∈ V := by
  have one : Stable τ V g 1 :=
    ⟨zero.symm ▸ V.zero_mem,fun i => by simpa using single i⟩
  simpa using (action unit test zero single pairs h 1 one).1

end Mettapedia.Combinatorics.WitnessRigidity.ScalarAdvice
