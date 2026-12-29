import MettapediaFourColor.StraightBranchMixSource

/-!
# Cancel all transfers at pentagons and across high edges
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

namespace Mix
open Port.Height.Flood

def loss (G : SimpleGraph W) [G.LocallyFinite] := ∑ p ∈ Fives G, tax G p

include geo
theorem cap (guard : Guards R) : loss G ≤ 6 * (marks G).card := by
  calc
    _ ≤ ∑ p ∈ Fives G, if Mark G p then 6 else 0 := by
      apply Finset.sum_le_sum
      intro p hp
      have u := (mixed geo guard (Finset.mem_filter.mp hp).2).1
      by_cases ct : Tall G p ∧ Seven G p ∧ Triangle G p
      · have hit : Mark G p := ⟨ct.1,ct.2.1,Or.inl ct.2.2⟩
        simp [tax, ct, hit]
      rw [tax, ite_eq_right ct]
      split
      · omega
      rename_i off
      by_contra! h
      by_cases tall : Tall G p
      · by_cases s : Seven G p
        · exact off ⟨tall,s,.inr h⟩
        exact h.ne' (no_dues (.inr s))
      exact h.ne' (no_dues (.inl tall))
    _ = _ := by rw [← Finset.sum_filter, marks, Finset.sum_const, smul_eq_mul, mul_comm]

theorem sources (ok : Clear R) (blocked : ¬ SmallMove geo) :
    10 * (Fives G).card + (∑ p ∈ Fives G, dues G p) ≤
      (∑ p ∈ Fives G, sent G p) + loss G + (secured G).card * 2 := by
  have all := Finset.sum_le_sum (s := Fives G) fun p hp =>
    deliver geo ok blocked (p := p) (Finset.mem_filter.mp hp).2
  have eq : (Fives G).filter (· ∈ secured G) = secured G := by
    ext p
    exact Finset.mem_filter.trans ⟨And.right, fun t =>
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp t).1).1).1, t⟩⟩
  simp only [Finset.sum_add_distrib] at all
  rw [← Finset.sum_filter, eq, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul, mul_comm _ 10, Finset.sum_comm (f := Border.transfer G)] at all
  exact Nat.le_of_add_le_add_right all

omit geo in
theorem balanced :
    ((∑ p ∈ Fives G, sent G p : ℕ) : ℤ) =
    ∑ h, ∑ p ∈ G.neighborFinset h, cost R h p := by
  have f : (∑ p ∈ Fives G, sent G p) = ∑ p, sent G p := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro p _ off
    have d : G.degree p ≠ 5 := by simpa [Fives] using off
    simp [sent, fee, bill, Relief.invoiceAt, d]
  rw [f]
  unfold sent cost
  push_cast
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Hinge.flip G (fun p h => (fee G p h : ℤ)), Hinge.flip G (fun p h => (post G p h : ℤ)),
    Hinge.flip G (fun p h => (pass R p h : ℤ))]
  omega

omit geo in
theorem withdraw :
    ((∑ p ∈ Fives G, sent G p : ℕ) : ℤ) =
    (∑ h, load R h) + ((∑ h, ∑ g ∈ G.neighborFinset h, crossing R h g : ℕ) : ℤ) := by
  rw [balanced (R := R)]
  have first (h p) : crossing R h p = (if 8 ≤ G.degree p then post G h p else 0) +
      (if G.degree h = 7 then pass R p h else 0) := by
    by_cases dh : G.degree h = 7
    · by_cases dp : 8 ≤ G.degree p
      · simp [crossing, dh, dp]
      have off : ¬ Relief.Passage R p h := by intro b; have := b.1; omega
      simp [crossing, dh, dp, pass, off]
    simp [crossing, dh, post]
  simp only [load, first, Nat.cast_sum, Nat.cast_add, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [Hinge.flip G (fun a b => ((if 8 ≤ G.degree b then post G a b else 0 : ℕ) : ℤ))]
  omega

theorem lower (ok : Clear R) (blocked : ¬ SmallMove geo) :
    10 * ((Fives G).card : ℤ) ≤
      (∑ h, load R h) + (loss G : ℤ) + (reserved G).card * 2 := by
  have a := sources geo ok blocked
  have b := withdraw (R := R)
  have c := crossing_le geo
  have d := secured_bound geo ok
  omega

end Mix

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
