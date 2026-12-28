import MettapediaFourColor.StraightBranchSource

/-!
# Ten units per pentagon, with an injective assignment for the shortfall
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge.Branch
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

open Port.Height.Flood

omit [Fintype W] in
theorem elsewhere (clean : RegularAtFives G) (off : G.degree h ≠ 7) : weight G h = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  have none : post G p h = 0 := by
    unfold post
    split
    · rename_i e
      apply Nat.eq_zero_of_le_zero
      apply Finset.sup_le
      intro i hi
      obtain ⟨x, y, _, hx, _, _, _, rfl⟩ := (Finset.mem_filter.mp hi).2
      dsimp only [id]
      unfold gift
      split
      · rename_i a
        exact (off ((clean _ a.1 h hx.symm).resolve_left e.2)).elim
      exact le_rfl
    rfl
  have no : post G h p = 0 := by simp [post, off]
  simp [net, none, bill, off, no]

theorem balance (clean : RegularAtFives G) :
    ((∑ p ∈ Fives G, paid G p : ℕ) : ℤ) = ∑ h ∈ LargeFaces G, weight G h := by
  have f : ∑ p ∈ Fives G, paid G p = ∑ p, paid G p := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro p _ off
    have d : G.degree p ≠ 5 := by simpa [Fives] using off
    simp [paid, bill, d]
  have g : ∑ h ∈ LargeFaces G, weight G h = ∑ h, weight G h := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro h _ off
    have d : G.degree h < 7 := by simpa [LargeFaces] using off
    exact elsewhere clean (by omega)
  have cancel := Hinge.flip G (fun p h => (post G p h : ℤ))
  rw [f, g]
  unfold paid weight net
  push_cast
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Hinge.flip G (fun p h => (bill G p h : ℤ))]
  omega

variable (ok : Clear R) (only : RegularAtFives G)
include geo ok only

theorem sources : 10 * (Fives G).card ≤ (∑ p ∈ Fives G, paid G p) + (owing G).card * 2 := by
  have a := Finset.sum_le_sum (s := Fives G) fun p hp =>
    due geo ok.still.guards (Finset.mem_filter.mp hp).2
      (only p (Finset.mem_filter.mp hp).2)
  have eq : (Fives G).filter (· ∈ owing G) = owing G := by
    ext p
    exact Finset.mem_filter.trans ⟨And.right, fun t =>
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp t).1).1, t⟩⟩
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, eq, Finset.sum_const,
    Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_comm _ 10] at a
  exact a

theorem targets :
    (∑ h ∈ LargeFaces G, weight G h) + (reserved G).card * (2 : ℤ) ≤
      (LargeFaces G).card * (10 : ℤ) := by
  have t (h) (_ : h ∈ LargeFaces G) : weight G h + (if h ∈ reserved G then 2 else 0) ≤ 10 := by
    split
    · rename_i s
      obtain ⟨_, z, hz⟩ := Finset.mem_filter.mp s
      have := site_light geo ok hz
      omega
    rw [add_zero]
    by_cases dh : G.degree h = 7
    · exact seven_weight geo ok dh
    rw [elsewhere only dh]
    decide
  have b := Finset.sum_le_sum t
  have eq : (LargeFaces G).filter (· ∈ reserved G) = reserved G := by
    ext h
    exact Finset.mem_filter.trans ⟨And.right, fun t => ⟨(Finset.mem_filter.mp t).1, t⟩⟩
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, eq, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at b
  exact b

/-- All sizes, including arbitrarily many branching triangles. -/
theorem impossible : False := by
  have dirs : (Directions G).card = ∑ h ∈ LargeFaces G, G.degree h := by
    rw [Directions, Finset.card_sigma]
    exact Finset.sum_congr rfl fun h _ => card_neighborFinset_eq_degree G h
  have bal := ok.still.guards.balance
  rw [dirs] at bal
  have bound : 7 * (LargeFaces G).card ≤ ∑ h ∈ LargeFaces G, G.degree h := by
    have t := Finset.sum_le_sum (s := LargeFaces G) fun h e =>
      (show 7 ≤ G.degree h from (Finset.mem_filter.mp e).2)
    rwa [Finset.sum_const, smul_eq_mul, mul_comm] at t
  have up := targets geo ok only
  rw [← balance only] at up
  have low := sources geo ok only
  have conn := reserve_bound geo ok (fun p dp _ => only p dp)
  omega

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
