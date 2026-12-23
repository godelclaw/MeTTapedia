import Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepairCommon

/-!
# Filling an arbitrary common remainder
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}
open JointTest LayerTransport DiagonalRepair ObservationLaw
variable {B : ℕ} {u v w : DiagonalRepair.State n}
variable {m : ℕ} {f g : World n → ℕ} {p q : World n → ℝ}


theorem ordered_cost (hu : u ≤ w) (hv : w ≤ v) (m : ℕ) :
    cost m u v = cost m u w + cost m w v := by
  rw [cost,cost,cost,← mul_add,movement,movement,movement,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro z _
  have hl := hu.1 z
  have hr := hu.2 z
  have he := hv.1 z
  have hh := hv.2 z
  simp only [abs_of_nonpos (sub_nonpos.mpr hl),abs_of_nonpos (sub_nonpos.mpr hr),
    abs_of_nonpos (sub_nonpos.mpr he),abs_of_nonpos (sub_nonpos.mpr hh),
    abs_of_nonpos (sub_nonpos.mpr (hl.trans he)),abs_of_nonpos (sub_nonpos.mpr (hr.trans hh))]
  ring

theorem fill (hk : 0 < k) (hu : Legal k r u) (hv : Feasible k v)
    (hx : Encodes (entries n*k) u x) (hy : Encodes (entries n*k) v x)
    (hle : u ≤ v) (hb : 2 ≤ B) : Reach k r B u v := by
  obtain ⟨d,hd⟩ := exists_nat_gt (cost (entries n*k) u v)
  induction d generalizing u with
  | zero =>
    have hh : 0 ≤ cost (entries n*k) u v := by
      exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun _ _ =>
        add_nonneg (abs_nonneg _) (abs_nonneg _)))
    simp at hd
    exact (hd.not_ge hh).elim
  | succ d ih =>
    by_cases he : u = v
    · subst v; exact stay hu _
    obtain ⟨w,hw,ha,hl,hr,hc⟩ := common_add hk hu hv hx hy hle he hb
    rw [ordered_cost hl hr,hc,Nat.cast_succ] at hd
    exact (Relation.TransGen.single hw).trans (ih hw.2.1 ha hr (by linarith))

end Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
