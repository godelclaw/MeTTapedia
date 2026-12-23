import Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepairLists

/-!
# Every box step lifts to at most six edits and every short raw step descends
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}
open JointTest LayerTransport DiagonalRepair ObservationLaw
variable {B : ℕ} {u v w : DiagonalRepair.State n}


theorem inexpensive (h : Near n x y) : distance₁ n x y ≤ 1 := by
  obtain ⟨i,hi,he,ha⟩ := h
  let l : Level n := ⟨i,Nat.lt_succ_of_le hi⟩
  rw [distance₁,sum_eq_single_of_mem l (mem_univ _)]
  · exact he
  intro j _ hj
  rw [ha j.val (Nat.le_of_lt_succ j.isLt) (fun h => hj (Fin.ext h))]
  simp

theorem perform (hk : 0 < k) (hb : 6 ≤ B) (h : Link n k r x y) :
    Reach k r B (realize n k x) (realize n k y) := by
  have he {x y : Clock} (h : Edge n k r x y) :
      Edit k r B (realize n k x) (realize n k y) := by
    refine ⟨legal hk h.1,legal hk h.2.1,?_⟩
    rw [isometry n hk]
    have hu := inexpensive h.2.2
    exact_mod_cast (show 6 * distance₁ n x y ≤ B by omega)
  induction h with
  | single h => exact .single (he h)
  | tail _ h ih => exact ih.tail (he h)

theorem project_path (hk : 0 < k) (hb : B < 12)
    (hx : Allowed n k r x) (hy : Allowed n k r y)
    (h : Reach k r B (realize n k x) (realize n k y)) : Path n r x y := by
  have ha (x) (hx : Allowed n k r x) :
      Path n r x (extract (entries n*k) (realize n k x)) :=
    same (fun i hi => (readable (reads n hk x) i hi).symm) hx.2
  exact ((ha _ hx).trans (observe h hb)).trans (rev (ha _ hy))

theorem necessary (hn : 2 ≤ n) (hk : 0 < k) (hb : B < 12)
    (hu : Recovery n k r B) : allowance n ≤ r := by
  apply (universal_iff hn hk).mp
  intro x y hx hy
  have hh := project k (project_path hk hb hx hy (hu _ _ (legal hk hx) (legal hk hy)))
  have he := adjust_tail hy
  exact ((Relation.TransGen.single (adjust_tail hx)).trans hh).tail
    ⟨he.2.1,he.1,he.2.2.symm⟩

end Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
