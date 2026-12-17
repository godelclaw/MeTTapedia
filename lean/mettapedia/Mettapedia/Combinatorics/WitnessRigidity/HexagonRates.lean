import Mettapedia.Combinatorics.WitnessRigidity.HexagonShared
import Mettapedia.Combinatorics.WitnessRigidity.HexagonGap

/-!
# Rates and hypotheses for partial systems with a shared correction
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Hexagon

open Lift

open Routing
variable {G B D L H : Type*} [Fintype G] [Fintype B] [Fintype H] [Fintype D] [Fintype L]

theorem disk_size : Fintype.card Disk = 5 := by decide

theorem stored : finrank F (Store G B D L H) =
    5 * Fintype.card H + Fintype.card (Aux G B D L) + 2 := by
  simp only [Store,Choice,Pack,Vec,finrank_prod,finrank_self,finrank_pi_fintype,
    sum_const,card_univ,smul_eq_mul,disk_size]
  ring

structure Partial {I Z Y : Type*} [Fintype I] [DecidableEq I] [AddCommGroup Z] [Module F Z]
    [AddCommGroup Y] (q : Point I Z → Y) (n : ℕ) : Prop where
  quad : Quadratic q
  all_inputs : ∀ x y z, q (x,y,z) = 0 → Valid x y
  covers : ∀ x y, Valid x y → Routing.weight y ≤ n → ∃ z, q (x,y,z) = 0
  zero : ∀ x, q (x,0,0) = 0
  repair : ∃ u E, E ≠ 0 ∧ Shared q u E
  misses : ¬ Exact q

variable [DecidableEq G] [DecidableEq B] [DecidableEq D] [DecidableEq H]

theorem partial_of_routes (e : G × B ≃ Option H × Cell)
    {f : G → D → L} {n : ℕ} (a : Routes f n)
    (enough : 0 < Fintype.card (H × Cell))
    (small : 2 * Fintype.card (Aux G B D L) ≤ Fintype.card (H × Cell)) :
    Partial (combined e f) n := by
  exact ⟨combined_quad e f,all_sound e f,sparse_complete e f a,baseline e f,
    ⟨writer e,primary G B D L (correction (Option H)),fun h => one_ne_zero (congrArg (fun z => z.2.1.1) h),shared e f⟩,
    gap e f enough small⟩

end Hexagon
end Mettapedia.Combinatorics.WitnessRigidity
