import Mettapedia.Combinatorics.WitnessRigidity.RankMerge
import Mettapedia.Combinatorics.WitnessRigidity.OptimalParameters

/-!
# A sharp dimension bound approaching twice the minimum

The dimension counts the additional coordinates for affine recovery.
For rank r at least two the support has relative weight at least
2 − 2^(1−r). A common additional order doubles the required excess.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Filtration

open Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x : Finset ι} {i : ι} {b : Bool} {m r : ℕ}
  {U V : Submodule F (Finset ι → F)} {S : Finset (Finset ι)}
variable {n j a : ℕ}

theorem Family.uniform (hs : Family f Y V) (p : Pivot f Y)
    (ord : V ≤ vanishing ι F (Y.card+j-1)) :
    Pays (finrank F V) j Y.card (weight f) := by
  induction Y using Finset.induction_on generalizing V f j with
  | empty => exact hs.base p (by simpa using ord)
  | @insert i Y hi ih =>
    by_cases sm : finrank F V ≤ 3
    · exact hs.first_three p ord sm
    rw [card_insert_of_notMem hi,show Y.card+1+j-1 = Y.card+j by omega] at ord
    have low (b) : V.map (cut F i b) ≤ vanishing ι F (Y.card+j-1) := by
      rintro _ ⟨u,hu,rfl⟩
      exact Filtration.order (m := Y.card+j) (ord hu) i b
    have carry (b) :
        V ⊓ LinearMap.ker (cut F i b) ≤ level (V.map (cut F i (!b))) (Y.card+j) := by
      simpa only [Bool.not_not] using retained le_rfl ord i (!b)
    have main (b : Bool) :=
      ih (hs.branch hi b) (branch_pivot p hi b) (j := j) (low b)
    have other (b : Bool) : Pays (loss V i b) (j+1) Y.card (weight (cut F i (!b) f)) := by
      have c := carry b
      have a : Family (cut F i (!b) f) Y (V ⊓ LinearMap.ker (cut F i b)) :=
        fun u hu => hs.branch hi (!b) u (c hu).1
      refine ih a (branch_pivot p hi _) ?_
      rw [show Y.card+(j+1)-1 = Y.card+j by omega]
      exact c.trans inf_le_right
    obtain ⟨b,le⟩ : ∃ b : Bool, finrank F (V.map (cut F i b)) ≤ finrank F (V.map (cut F i (!b))) :=
      (le_total _ _ : finrank F (V.map (cut F i false)) ≤ finrank F (V.map (cut F i true)) ∨
        _).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    have w := other (!b)
    rw [Bool.not_not] at w
    rw [card_insert_of_notMem hi,← split i b f]
    refine price_join (by omega) le (count ..) (count ..) (main b) (main (!b)) (other b) w ?_
    intro d a z
    exact (hs.branch hi (!b)).little (branch_pivot p hi _) (low _) d (carry b) a z

/-- Under 2M, every factor of two lost in the deficit below 2M
permits at most one more independent affine parameter. -/
theorem rank_weight (p : Pivot f Y) :
    let r := finrank F (residualSpace f Y)
    2^r * (2 * 2^Y.card) ≤ 2^r * weight f + 2 * 2^Y.card := by
  let r := finrank F (residualSpace f Y)
  by_cases sm : r ≤ 1
  · have := p.minimum
    change 2^r * _ ≤ 2^r * _ + _
    interval_cases r <;> omega
  have h := full f Y
  have v := (pays_scaled (j := 0) (r := r) (by omega)).mp (h.uniform p (h.order p))
  simp only [pow_zero,one_mul] at v
  change 2^r * _ ≤ 2^r * _ + _
  linarith

end Filtration

end Mettapedia.Combinatorics.WitnessRigidity
