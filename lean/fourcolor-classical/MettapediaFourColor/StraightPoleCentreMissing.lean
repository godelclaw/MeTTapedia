import MettapediaFourColor.StraightPoleCentreAccount

/-!
# No two centres see all large vertices of an obstruction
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
variable (h : Guards R) (noTurn : ¬SoleTurn G)
include geo h noTurn

theorem outside_five (a : W) : 5 ≤ (remote G a).card := by
  let extra (x : W) := if x ∈ remote G a then bill G x else 0
  have cmp (x : W) (_ : x ∈ Finset.univ) : worth G x ≤ account G a x + extra x := by
    have pos : 0 ≤ extra x := by
      unfold extra
      split
      · exact nonneg_bill _
      exact le_rfl
    by_cases hit : a = x ∨ G.Adj a x
    · exact (covered hit).trans (le_add_of_nonneg_right pos)
    have not_equal : a ≠ x := fun e => hit (.inl e)
    have pay := off_account (G := G) not_equal
    by_cases high : 7 ≤ G.degree x
    · have m : x ∈ remote G a := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,high⟩,not_equal.symm,fun e => hit (.inr e)⟩
      rw [show extra x = bill G x by simp [extra,m]]
      exact (worth_le x).trans (le_add_of_nonneg_left pay)
    rw [worth,ite_eq_right high]
    exact add_nonneg pay pos
  have total := Finset.sum_le_sum cmp
  rw [Finset.sum_add_distrib] at total
  have cap := Finset.sum_le_sum (s := remote G a) fun x _ => any_price geo h noTurn x
  have eq : ∑ x, extra x = ∑ x ∈ remote G a, bill G x := by
    unfold extra
    rw [← Finset.sum_filter]
    simp
  rw [Finset.sum_const,nsmul_eq_mul] at cap
  have := outside_cost geo h noTurn a
  omega

theorem two_miss (a b : W)
    (all : ∀ x ∈ LargeFaces G, (a = x ∨ G.Adj a x) ∨ (b = x ∨ G.Adj b x)) : False := by
  by_cases eq : a = b
  · subst b
    obtain ⟨x,m⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 5)
      (outside_five geo h noTurn a))
    obtain ⟨big,miss,out⟩ := Finset.mem_filter.mp m
    exact (or_self_iff.mp (all x big)).elim miss.symm out
  have cmp (x : W) (_ : x ∈ Finset.univ) :
      worth G x ≤ account G a x + account G b x := by
    by_cases ax : a = x
    · exact (covered (.inl ax)).trans
        (le_add_of_nonneg_right (off_account (fun e : b = x => eq (ax.trans e.symm))))
    by_cases bx : b = x
    · exact (covered (.inl bx)).trans
        (le_add_of_nonneg_left (off_account ax))
    by_cases high : 7 ≤ G.degree x
    · rcases all x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,high⟩) with ha|hb
      · exact (covered ha).trans (le_add_of_nonneg_right (off_account bx))
      exact (covered hb).trans (le_add_of_nonneg_left (off_account ax))
    rw [worth,ite_eq_right high]
    exact add_nonneg (off_account ax) (off_account bx)
  have total := Finset.sum_le_sum cmp
  rw [Finset.sum_add_distrib] at total
  exact (outside_cost geo h noTurn a).not_ge
    (total.trans (add_le_add le_rfl (account_limit geo h noTurn b).1))


end Centre

end
end FourColor.Augment.Local.Straight.Surround
