import Mettapedia.Combinatorics.WitnessRigidity.BlockMobiusInterval
import Mathlib.Tactic.Tauto

/-!
# Weighted inversion on all subsets of a ground set
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BlockMobius
open Finset
open scoped Classical

variable {I J R : Type*} [DecidableEq I] [DecidableEq J] [CommRing R]

noncomputable section

open OrderedBlocks

variable {s : Finset J} {a : Finset J → R}

def Multiplicative (s : Finset J) (a : Finset J → R) :=
  a ∅ = 1 ∧ ∀ u ⊆ s, ∀ t ⊆ u, a (u \ t) * a t = a u

theorem telescope (h : Multiplicative s a) {u t : Finset J} (g : u ⊆ s) (b : t ⊆ u) :
    a (s \ u) * a (u \ t) = a (s \ t) := by
  have v : u \ t ⊆ s \ t := sdiff_subset_sdiff g Subset.rfl
  have e : (s \ t) \ (u \ t) = s \ u := by
    ext i
    simp only [mem_sdiff]
    have := @b i
    tauto
  rw [← e]
  exact h.2 _ sdiff_subset _ v

theorem expand (h : Multiplicative s a) (F : Finset J → R)
    {u : Finset J} (v : u ⊆ s) :
    (-1:R)^(s \ u).card * a (s \ u) * (∑ t ∈ u.powerset, a (u \ t) * F t) =
      ∑ t ∈ s.powerset, if t ⊆ u then (-1:R)^(s \ u).card * (a (s \ t) * F t) else 0 := by
  have g : u.powerset = s.powerset.filter (fun t => t ⊆ u) := by
    ext t
    simp only [mem_powerset,mem_filter]
    exact ⟨fun z => ⟨z.trans v,z⟩,And.right⟩
  rw [mul_sum,← sum_filter,← g]
  refine sum_congr rfl fun t e => ?_
  rw [mul_assoc,← mul_assoc (a _),telescope h v (mem_powerset.mp e)]

theorem inverse (h : Multiplicative s a) (F G : Finset J → R)
    (e : ∀ u ⊆ s, G u = ∑ t ∈ u.powerset, a (u \ t) * F t) :
    F s = ∑ u ∈ s.powerset, (-1:R)^(s \ u).card * a (s \ u) * G u := by
  have d (u) (hu : u ∈ s.powerset) :
      (-1:R)^(s \ u).card * a (s \ u) * G u =
      ∑ t ∈ s.powerset, if t ⊆ u then (-1:R)^(s \ u).card * (a (s \ t) * F t) else 0 := by
    rw [e _ (mem_powerset.mp hu),expand h F (mem_powerset.mp hu)]
  rw [sum_congr rfl d,sum_comm,sum_eq_single s]
  · rw [← sum_filter,← sum_mul,interval R Subset.rfl]
    simp [h.1]
  · intro t ht ne
    rw [← sum_filter,← sum_mul,interval R (mem_powerset.mp ht),ite_eq_right ne,zero_mul]
  simp

end

end Mettapedia.Combinatorics.WitnessRigidity.BlockMobius
