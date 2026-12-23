import Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepairExtend

/-!
# An equal signed profile permits single paired additions
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}
open JointTest LayerTransport DiagonalRepair ObservationLaw
variable {B : ℕ} {u v w : DiagonalRepair.State n}
variable {m : ℕ} {f g : World n → ℕ} {p q : World n → ℝ}


def pulse (w : World n) := fun z : World n => if z = w then (1:ℕ) else 0

theorem pulse_size (w : World n) : ∑ z, (pulse w z + pulse w z) = 2 := by
  simp [pulse,sum_add_distrib]

theorem common_add (hk : 0 < k) (hu : Legal k r u) (hv : Feasible k v)
    (hx : Encodes (entries n*k) u x) (hy : Encodes (entries n*k) v x)
    (hle : u ≤ v) (hne : u ≠ v) (hb : 2 ≤ B) :
    ∃ w, Edit k r B u w ∧ Encodes (entries n*k) w x ∧ u ≤ w ∧ w ≤ v ∧
      cost (entries n*k) u w = 2 := by
  have he (z : World n) : u.1 z - u.2 z = v.1 z - v.2 z :=
    mul_left_cancel₀ (size n hk).ne'
      ((hx z.1 z.2.1 z.2.2).trans (hy z.1 z.2.1 z.2.2).symm)
  obtain ⟨z,hz⟩ : ∃ z, u.1 z < v.1 z := by
    by_contra! h
    apply hne
    refine Prod.ext (le_antisymm hle.1 h) (funext fun z => ?_)
    linarith [he z,h z,hle.1 z]
  have hr : u.2 z < v.2 z := by linarith [he z]
  have hn (a) : pulse z a ≤ 1 := by unfold pulse; split <;> omega
  have ha (a) (h : pulse z a = 1) : a = z := by simpa [pulse] using h
  let w := insert (entries n*k) u (pulse z) (pulse z)
  have hl : w ≤ v := by
    exact ⟨can_add (size n hk) hu.1.fst hv.fst hle.1 hn (fun a h => (ha a h).symm ▸ hz),
      can_add (size n hk) hu.1.snd hv.snd hle.2 hn (fun a h => (ha a h).symm ▸ hr)⟩
  have hw : Encodes (entries n*k) w x := by
    intro l b t
    unfold w
    rw [signed_insert (size n hk),sub_self,add_zero,hx]
  have hg : bill n x ≤ r := by
    have hh := hu.2
    rw [hx.price] at hh
    exact Nat.cast_le.mp hh
  refine ⟨w,insert_step hk hu hv hl hw hg ((pulse_size _).trans_le hb),hw,?_,hl,?_⟩
  · exact ⟨fun _ => le_add_of_nonneg_right (by positivity),
      fun _ => le_add_of_nonneg_right (by positivity)⟩
  unfold w
  rw [inserted_cost (size n hk),pulse_size]
  norm_num

end Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
