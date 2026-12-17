import Mettapedia.Combinatorics.WitnessRigidity.PairReadSwitch

/-!
# Every affine observation has vanishing rectangle difference

The obstruction works for arbitrary nonlinear two-bit tables over
any output field. The fixed sketch below will be ternary.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace PairRead

open Observation

variable {I K : Type*} [Field K] [DecidableEq I] {u v : Bool → Finset I}

def Flat (u v : Bool → Finset I) (f : Finset I → K) :=
  f (u false ∪ v false) + f (u true ∪ v true) =
    f (u false ∪ v true) + f (u true ∪ v false)

theorem flat_law : LinearLaw (Flat u v (K := K)) := by
  refine ⟨by simp [Flat],?_,?_⟩
  · intro f g a b
    unfold Flat at *
    linear_combination a + b
  intro c f a
  unfold Flat at *
  rw [← mul_add,← mul_add,a]

theorem flat_bit (d : ∀ x y, Disjoint (u x) (v y)) (i : I) :
    Flat u v (bit K i) := by
  have split_bit (x y) : bit K i (u x ∪ v y) = bit K i (u x) + bit K i (v y) := by
    by_cases h : i ∈ u x
    · simp [bit,h,disjoint_left.mp (d x y) h]
    simp [bit,h]
  unfold Flat
  simp_rw [split_bit]
  abel

theorem affine_flat (d : ∀ x y, Disjoint (u x) (v y)) {f : Finset I → K}
    (h : f ∈ power (bits K id) 1) : Flat u v f := by
  refine power_induction flat_law ?_ h
  intro n hn g hg
  have s : n = 0 ∨ n = 1 := by omega
  rcases s with rfl|rfl
  · simp [Flat]
  obtain ⟨i,e⟩ := hg 0
  simpa only [Fin.prod_univ_one,← e,id_eq] using
    (show Flat u v (g 0) by rw [← e]; exact flat_bit d i)

def Coupled (p : Bool → Bool → K) :=
  p false false + p true true ≠ p false true + p true false

def value (p : Bool → Bool → K) (i j : I) (x : Finset I) :=
  p (decide (i ∈ x)) (decide (j ∈ x))

end PairRead
end Mettapedia.Combinatorics.WitnessRigidity
