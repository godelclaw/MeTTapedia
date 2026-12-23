import Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepairUniversal

/-!
# Paths of retained lists and their signed observations
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}
open JointTest LayerTransport DiagonalRepair ObservationLaw
variable {B : ℕ} {u v w : DiagonalRepair.State n}


def Legal (k r : ℕ) (u : DiagonalRepair.State n) :=
  Feasible k u ∧ loss (entries n*k) u ≤ r

def Edit (k r B : ℕ) (u v : DiagonalRepair.State n) :=
  Legal k r u ∧ Legal k r v ∧ cost (entries n*k) u v ≤ B

abbrev Reach (k r B : ℕ) {n : ℕ} := Relation.TransGen (Edit (n := n) k r B)

def Recovery (n k r B : ℕ) := ∀ u v : DiagonalRepair.State n, Legal k r u → Legal k r v →
    Reach k r B u v

theorem Edit.reverse (h : Edit k r B u v) : Edit k r B v u := by
  refine ⟨h.2.1,h.1,?_⟩
  have he : cost (entries n*k) v u = cost (entries n*k) u v := by
    unfold cost movement
    congr 1
    exact sum_congr rfl fun z _ => by rw [abs_sub_comm (v.1 z),abs_sub_comm (v.2 z)]
  exact he.trans_le h.2.2

theorem backwards (h : Reach k r B u v) : Reach k r B v u := by
  induction h with
  | single h => exact .single h.reverse
  | tail _ h ih => exact (Relation.TransGen.single h.reverse).trans ih

theorem stay (h : Legal k r u) (B : ℕ) : Reach k r B u u :=
  .single ⟨h,h,by simp [cost,movement]⟩

theorem observe (h : Reach k r B u v) (hb : B < 12) :
    Path n r (extract (entries n*k) u) (extract (entries n*k) v) := by
  have hs {u v : DiagonalRepair.State n} (h : Edit k r B u v) :
      Step n r (extract (entries n*k) u) (extract (entries n*k) v) := by
    obtain ⟨⟨hu,hl⟩,⟨hv,hr⟩,he⟩ := h
    rw [hu.readout.price] at hl
    rw [hv.readout.price] at hr
    exact ⟨Nat.cast_le.mp hl,Nat.cast_le.mp hr,
      near_of_budget hu.readout hv.readout (he.trans_lt (by exact_mod_cast hb))⟩
  induction h with
  | single h => exact .single (hs h)
  | tail _ h ih => exact ih.tail (hs h)

theorem legal (hk : 0 < k) (hx : Allowed n k r x) : Legal k r (realize n k x) :=
  ⟨hx.1.valid hk,by rw [(reads n hk x).price]; exact Nat.cast_le.mpr hx.2⟩

end Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
