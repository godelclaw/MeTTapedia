import Mettapedia.Combinatorics.WitnessRigidity.ServiceCycle
import Mettapedia.Combinatorics.WitnessRigidity.SpliceEnvelope

/-!
# Exact product service at local capacities against arbitrary joint masks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ServiceChoice
open Finset Service SpliceMasks Isolation
open scoped Classical BigOperators

noncomputable section


def localService (c : Fin 3 → Bool) (x : Word) :=
  min (load (fun _ => c) x) 999

def majorant (c : Fin 3 → Bool) (x : Word) :=
  load (fun _ => c) x - lower (fun _ => c) x

theorem W_sum (c : Bool) : ∑ z, W c z = 27 := by
  cases c <;> norm_num [Fin.sum_univ_three,W_zero,W_one,W_two]

theorem W_pos (c : Bool) (x : Symbol) : 0 < W c x := by
  rw [size_kind]
  have hp : ∀ i, 0 < size i := by decide
  exact_mod_cast hp (kind c x)

theorem load_total {M : Rule 3} (h : Separated M) : ∑ z, load M z = 19683 := by
  have he := h.resolves.common (w := fun _ => W) (t := fun _ => 27) (fun _ => W_sum)
  rw [Fin.prod_univ_three] at he
  unfold load
  convert he.trans (show (27 : ℚ)*27*27 = 19683 by norm_num) using 2
  all_goals first | rfl | (congr 1; exact Subsingleton.elim _ _)

theorem majorant_mass {M : Rule 3} (h : Separated M) :
    ∑ z, majorant (M z) z = 16335 := by
  change (∑ z, (load M z - lower M z)) = _
  rw [sum_sub_distrib,load_total h,lower_mass h.resolves]
  norm_num

theorem majorant_signal : NoSignal majorant := by
  apply Invariant.noSignal
  intro M N hm hn
  have he := (majorant_mass hm).trans (majorant_mass hn).symm
  simp only [contract,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  convert he using 2
  all_goals first | rfl | (congr 1; exact Subsingleton.elim _ _)

theorem local_nonneg (c : Fin 3 → Bool) (x : Word) : 0 ≤ localService c x :=
  le_min (prod_nonneg fun _ _ => (W_pos _ _).le) (by norm_num)

theorem local_bound (c : Fin 3 → Bool) (x : Word) :
    localService c x ≤ majorant c x := by
  have h := lower_valid (fun _ => c) x
  unfold localService majorant
  rcases le_total (load (fun _ => c) x) 999 with e|e
  · rw [min_eq_left e]
    rw [max_eq_right (sub_nonpos.mpr e)] at h
    linarith
  rw [min_eq_right e]
  rw [max_eq_left (sub_nonneg.mpr e)] at h
  linarith

theorem local_sharp : ∑ x, localService (cyclic x) x = 16335 := by
  change (∑ z, min (load cyclic z) 999) = _
  rw [cyclic_histogram (fun x => min x 999)]
  norm_num

theorem joint_optimum (J : Type*) [Fintype J] :
    Separated (parallel J cyclic) ∧
    (∑ y, tensor J localService (parallel J cyclic y) y = 16335 ^ Fintype.card J) ∧
    ∀ N : (J × Fin 3 → Symbol) → J × Fin 3 → Bool, Separated N →
      ∑ y, tensor J localService (N y) y ≤ 16335 ^ Fintype.card J := by
  have he := power_optimum local_nonneg local_bound majorant_signal cyclic_separated (r := 16335)
  have h := he (by
    convert local_sharp using 2
    all_goals first | rfl | (congr 1; exact Subsingleton.elim _ _)) (by
    convert majorant_mass cyclic_separated using 2
    all_goals first | rfl | (congr 1; exact Subsingleton.elim _ _)) J
  refine ⟨h.1,?_,fun N hn => ?_⟩
  · convert h.2.1 using 2
    all_goals first | rfl | (congr 1; exact Subsingleton.elim _ _)
  convert h.2.2 N hn using 2
  all_goals first | rfl | (congr 1; exact Subsingleton.elim _ _)

end

end Mettapedia.Combinatorics.WitnessRigidity.ServiceChoice
