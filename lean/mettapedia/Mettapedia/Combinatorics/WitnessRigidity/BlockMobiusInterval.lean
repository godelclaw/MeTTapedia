import Mettapedia.Combinatorics.WitnessRigidity.OrderedBlocksCount

/-!
# Möbius cancellation on a Boolean interval over an arbitrary commutative ring
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BlockMobius
open Finset
open scoped Classical

variable {I J R : Type*} [DecidableEq I] [DecidableEq J] [CommRing R]

noncomputable section

open OrderedBlocks

variable {s t : Finset J}

theorem dual {u : Finset J} (a : u ⊆ s) (h : t ⊆ s) :
    t ⊆ u ↔ s \ u ⊆ s \ t :=
  ⟨fun g => sdiff_subset_sdiff Subset.rfl g,fun g => by
    simpa only [Finset.sdiff_sdiff_eq_self a,Finset.sdiff_sdiff_eq_self h] using
      sdiff_subset_sdiff (Subset.rfl : s ⊆ s) g⟩

theorem interval (R : Type*) [CommRing R] (h : t ⊆ s) :
    (∑ u ∈ s.powerset with t ⊆ u, (-1 : R)^(s \ u).card) =
      if t = s then 1 else 0 := by
  have e : (∑ u ∈ s.powerset with t ⊆ u, (-1 : R)^(s \ u).card) =
      ∑ v ∈ (s \ t).powerset, (-1 : R)^v.card := by
    refine sum_bij' (fun u _ => s \ u) (fun v _ => s \ v) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro u hu
      obtain ⟨a,b⟩ := mem_filter.mp hu
      exact mem_powerset.mpr ((dual (mem_powerset.mp a) h).mp b)
    · intro v hv
      have g := mem_powerset.mp hv
      refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,(dual sdiff_subset h).mpr ?_⟩
      rwa [Finset.sdiff_sdiff_eq_self (g.trans sdiff_subset)]
    · exact fun u hu => Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hu).1)
    exact fun v hv => Finset.sdiff_sdiff_eq_self ((mem_powerset.mp hv).trans sdiff_subset)
  rw [e]
  have z := congrArg (Int.cast : ℤ → R) (sum_powerset_neg_one_pow_card (x := s \ t))
  have a : s \ t = ∅ ↔ t = s :=
    ⟨fun g => Subset.antisymm h (sdiff_eq_empty_iff_subset.mp g),fun g => by simp [g]⟩
  simpa only [Int.cast_sum,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_zero,apply_ite,a] using z

end

end Mettapedia.Combinatorics.WitnessRigidity.BlockMobius
