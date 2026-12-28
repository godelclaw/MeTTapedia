import MettapediaFourColor.StraightPoleCentreRows

/-!
# An obstruction needs fractional covering weight greater than two
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

namespace Centre
include geo in
theorem need_more (h : Guards R) (noTurn : ¬SoleTurn G)
    (many : 9 ≤ (LargeFaces G).card) : ¬ Fractional G := by
  rintro ⟨n,k,pos,cap,s,good,all⟩
  choose r rep using fun i => label_row (good i)
  let hits (i : Fin k) (x : W) := meets G (s i) (r i) x
  have same (i j : Fin k) (a : W) (hi : r i = some a) (hj : r j = some a) (x : W) :
      hits i x → hits j x := by simp [hits,hi,hj,meets]
  have supply (x : W) (m : x ∈ LargeFaces G) :
      n ≤ (Finset.univ.filter fun i => hits i x).card := by
    refine (all x m).trans (Finset.card_le_card ?_)
    intro i mi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,expand_row (rep i) (Finset.mem_filter.mp mi).2⟩
  obtain ⟨T,full,few⟩ := trim n r (LargeFaces G) hits same supply
  have count : T.card ≤ 2 * n := (Finset.card_le_univ T).trans (by simpa using cap)
  obtain ⟨i,hi,a,atCentre⟩ := has_centre s r T pos count many rep full
  have lo := Finset.sum_le_sum (s := Finset.univ)
    fun x _ => signed_column s r T x full (few x)
  rw [← Finset.mul_sum,Finset.sum_comm] at lo
  have hiSum := Finset.sum_le_sum (s := T)
    fun j _ => debit_bound geo h noTurn (rep j)
  rw [Finset.sum_const,nsmul_eq_mul] at hiSum
  have budget : 600 ≤ ∑ x, worth G x := by
    rw [worth_total]
    have := weighted_ceiling geo h
    omega
  have eq : ∑ x, worth G x = 600 := by
    by_contra ne
    have := mul_lt_mul_of_pos_left (show 600 < ∑ x, worth G x by omega)
      (show (0 : ℤ) < n by omega)
    have := lo.trans hiSum
    omega
  have strict : (∑ j ∈ T, ∑ x, debit G (s j) (r j) x) < ∑ _j ∈ T, (300 : ℤ) := by
    refine Finset.sum_lt_sum (fun j _ => debit_bound geo h noTurn (rep j)) ⟨i,hi,?_⟩
    rw [atCentre]
    change (∑ x, account G a x) < 300
    have := outside_cost geo h noTurn a
    omega
  rw [Finset.sum_const,nsmul_eq_mul] at strict
  rw [eq] at lo
  omega

theorem TwoRegions.fractional (h : TwoRegions G) : Fractional G := by
  rcases h with ⟨s,t,all,ls,rt⟩
  let f (i : Fin 2) := if i = 0 then s else t
  refine ⟨1,2,by decide,by decide,f,fun i => ?_,fun x m => ?_⟩
  · unfold f
    split <;> assumption
  apply Finset.card_pos.mpr
  rcases all x m with first|second
  · exact ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [f] using first⟩⟩
  exact ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [f] using second⟩⟩

end Centre

end
end FourColor.Augment.Local.Straight.Surround
