import Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepairExtend

/-!
# Repairing a negative bottom coefficient by additions only
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}
open JointTest LayerTransport DiagonalRepair ObservationLaw
variable {B : ℕ} {u v w : DiagonalRepair.State n}
variable {m : ℕ} {f g : World n → ℕ} {p q : World n → ℝ}


def base (a : Bool) (z : World n) := if z.1 = 0 ∧ z.2.1 = a then (1:ℕ) else 0

def up (k : ℕ) (u : DiagonalRepair.State n) :=
  insert (entries n*k) u (base false) (base true)

theorem base_limit (a : Bool) (z : World n) : base a z ≤ 1 := by unfold base; split <;> omega

theorem base_count (n : ℕ) : ∑ z : World n, (base false z + base true z) = 6 := by
  rw [Fintype.sum_prod_type,sum_eq_single 0]
  · simp [base,Fintype.sum_prod_type]
  · intro l _ hl
    simp [base,hl]
  simp

theorem positive_above (hu : Feasible k u) (hx : Encodes (entries n*k) u x)
    (hi : 0 < i) (hl : i ≤ n) : 0 ≤ x i := by
  let l : Level n := ⟨i,Nat.lt_succ_of_le hl⟩
  have hh : l ≠ 0 := fun h => (show i ≠ 0 from hi.ne') (congrArg Fin.val h)
  have he := (hu.right (l,false,0)).2
  rw [top_source _ _ hh] at he
  have hh' : 0 ≤ change u.1 u.2 l false 0 :=
    sub_nonneg.mpr (he.trans (hu.left _).1)
  have ht := mul_nonneg (Nat.cast_nonneg (entries n*k) (α := ℝ)) hh'
  rw [hx] at ht
  change (0:ℝ) ≤ x i at ht
  exact_mod_cast ht

theorem up_reads (hk : 0 < k) (hx : Encodes (entries n*k) u x) :
    Encodes (entries n*k) (up k u) (adjust x 0 1) := by
  intro l a t
  rw [up,signed_insert (size n hk),hx]
  by_cases hl : l = 0
  · subst l
    cases a <;> simp [base,adjust]
    ring
  have he : l.val ≠ 0 := fun hh => hl (Fin.ext hh)
  simp [adjust,base,hl,he]

theorem up_bill (hn : 0 < n) (hx : x 0 < 0) (hh : 0 ≤ x 1) :
    bill n (adjust x 0 1) ≤ bill n x := by
  have ht := tail (show 1 ≤ n from hn) (x := x) (y := adjust x 0 1)
    (fun j hj _ => by simp [adjust,show j ≠ 0 by omega])
  have he : bill 1 (adjust x 0 1) ≤ bill 1 x := by
    rw [bill_next,bill_next 0 x,bill_zero,bill_zero]
    simp [adjust]
    omega
  omega

end Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
