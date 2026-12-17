import Mettapedia.Combinatorics.WitnessRigidity.HalfRank
import Mettapedia.Combinatorics.WitnessRigidity.FilteredRank

/-!
# A full half-support would lose the total mass

The exceptional case of twice the minimum is impossible for a
large space of affine multiples of a ternary table of nonzero mass.
Pair a minimum word with its defining affine reading.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Filtration

open Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x : Finset ι} {i : ι} {b : Bool} {m r : ℕ}
  {U V : Submodule F (Finset ι → F)} {S : Finset (Finset ι)}
variable {n j a : ℕ}

theorem full_half (lin : LinearForm g) (ord : Vanishes (f*g) n) (depth : 2 ≤ n)
    (live : ∀ x, (f*g) x ≠ 0 ↔ x ∈ (univ.filter fun z => f z ≠ 0).filter (onSide i b)) :
    face (cut F i b f) ∅ ∅ = 0 := by
  have eq : f*g*g = cut F i b f := by
    funext x
    by_cases h : (f*g) x ≠ 0
    · have a := (mem_filter.mp ((live x).mp h)).2
      have nz := right_ne_zero_of_mul (show f x * g x ≠ 0 from h)
      rw [cut_apply,ite_eq_left a,Pi.mul_apply,Pi.mul_apply,mul_assoc,
        (show ∀ v : F, v ≠ 0 → v*v = 1 by decide) _ nz,mul_one]
    rw [Pi.mul_apply,not_not.mp h,zero_mul,cut_apply]
    split
    · rename_i e
      exact Eq.symm (by
        by_contra v
        exact h ((live x).mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,v⟩,e⟩)))
    rfl
  rw [← eq]
  exact ord.mul_linear lin _ (by rw [card_empty]; omega)

theorem Family.base_large (hs : Family f ∅ V) (p : Pivot f ∅)
    (ord : V ≤ vanishing ι F (n+1)) (dim : n+3 ≤ finrank F V)
    (many : 3 < finrank F V) : 2^(n+2) < weight f := by
  by_contra! size
  have r := hs.rank p
  have le : 1 ≤ n := by
    by_contra! no
    rw [show n = 0 by omega] at size
    omega
  obtain ⟨i,lt⟩ := separates (S := univ.filter fun x => f x ≠ 0)
    (show 1 < weight f by omega)
  have both (b : Bool) : face (cut F i b f) ∅ ∅ = 0 := by
    obtain ⟨u,mem,hit⟩ := hs.carries.half_word ord size dim many lt b
    obtain ⟨g,d,rfl⟩ := hs u mem
    exact full_half d.linear (ord mem) (by omega) hit
  apply p.detects
  have e : f = cut F i false f + cut F i (!false) f := by
    rw [← complement]
    abel
  rw [e]
  simpa only [face,Pi.add_apply,sum_add_distrib] using
    (show face (cut F i false f) ∅ ∅ + face (cut F i (!false) f) ∅ ∅ = 0 by rw [both,both,zero_add])

end Filtration

end Mettapedia.Combinatorics.WitnessRigidity
