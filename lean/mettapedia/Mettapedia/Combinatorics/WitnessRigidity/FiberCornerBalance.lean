import Mettapedia.Combinatorics.WitnessRigidity.FiberCornerRepair

/-!
# Adding and cancelling three true observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberCorner
open Finset CrossRead SkipLaw SkipTrace PercentRead FiberMonitor FiberReserve
open scoped Classical

noncomputable section


variable {I B V : Type} [Fintype I] [AddCancelCommMonoid V]
variable {v : I → V} {s : V} {x y z p q : Bits I} {S T U : Finset I} {i j : I}
variable {d : B → Block I} {a c : B} {G : I → I → Prop}

/-- The two pairs have the same unordered multiset of replies. -/
def BalancedAt (x p q y : Bits I) (i : I) :=
  (p i = x i ∧ q i = y i) ∨ (q i = x i ∧ p i = y i)

theorem remote (hx : cell v s x) (hp : cell v s p) (h : Agrees x p S) :
    tally v Sᶜ p = tally v Sᶜ x := by
  apply add_right_cancel (b := tally v S x)
  rw [← tally_total,← tally_congr v h,← tally_total]
  exact Eq.trans hp (Eq.symm hx)

theorem balance (hx : cell v s x) (hp : cell v s p) (hq : cell v s q)
    (h₁ : Agrees x p S) (h₂ : Agrees x q S)
    (hh : ∀ i ∉ S, ¬ FreeAt v S i → BalancedAt x p q y i) :
    ∃ z, cell v s z ∧ ∀ i ∉ S, z i = y i := by
  apply repair hx
  apply (same_add (tally v Sᶜ x)).mp
  have heq : tally v Sᶜ x + tally v Sᶜ x = tally v Sᶜ p + tally v Sᶜ q := by
    rw [remote hx hp h₁,remote hx hq h₂]
  rw [heq]
  unfold tally
  rw [← sum_add_distrib,← sum_add_distrib]
  refine Same.sum fun i hi => ?_
  by_cases he : FreeAt v S i
  · exact (he.change _ _).add (he.change _ _)
  rcases hh i (mem_compl.mp hi) he with h|h
  · rw [h.1,h.2]
  rw [h.1,h.2,add_comm]

end

end Mettapedia.Combinatorics.WitnessRigidity.FiberCorner
