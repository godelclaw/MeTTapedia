import Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepairNegative
import Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepairFill

/-!
# The connectivity threshold applies to every retained list, including noncanonical states
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}
open JointTest LayerTransport DiagonalRepair ObservationLaw
variable {B : ℕ} {u v w : DiagonalRepair.State n}
variable {m : ℕ} {f g : World n → ℕ} {p q : World n → ℝ}


theorem prepare (hn : 0 < n) (hk : 0 < k) (hb : 6 ≤ B)
    (hu : Legal k r u) (hx : Encodes (entries n*k) u x) :
    ∃ y, Allowed n k r y ∧ Reach k r B u (realize n k y) := by
  obtain ⟨d,hd⟩ : ∃ d : ℕ, -(d:ℤ) ≤ x 0 := ⟨(x 0).natAbs,by omega⟩
  induction d generalizing u x with
  | zero =>
    have he (i) (hi : i ≤ n) : x i = clip x i := by
      by_cases hh : i = 0
      · subst i
        rw [clip,max_eq_right (by omega)]
      rw [clip,max_eq_right (positive_above hu.1 hx (by omega) hi)]
    have hi : Inside n k x := by
      intro i hil
      rw [he i hil]
      exact inside hu.1 hx i hil
    have hh := hu.2
    rw [hx.price] at hh
    have hv := dominates hk hu.1 hx
    rw [← realizes he] at hv
    exact ⟨x,⟨hi,Nat.cast_le.mp hh⟩,fill hk hu (hi.valid hk) hx (reads n hk x) hv (by omega)⟩
  | succ d ih =>
    by_cases h : x 0 < 0
    · have ha := ascend hn hk hb hu hx h
      obtain ⟨y,hy,hr⟩ := ih ha.2.1 (up_reads hk hx) (by simp [adjust]; omega)
      exact ⟨y,hy,(Relation.TransGen.single ha).trans hr⟩
    exact ih hu hx (by omega)

theorem sufficient (hn : 2 ≤ n) (hk : 0 < k) (hb : 6 ≤ B) (hr : allowance n ≤ r) :
    Recovery n k r B := by
  intro u v hu hv
  obtain ⟨x,hx,he⟩ := prepare (by omega) hk hb hu hu.1.readout
  obtain ⟨y,hy,hf⟩ := prepare (by omega) hk hb hv hv.1.readout
  exact (he.trans (perform hk hb (box hn hr hx hy))).trans (backwards hf)

theorem recovery_iff (hn : 2 ≤ n) (hk : 0 < k) (hb : 6 ≤ B) (hu : B < 12) :
    Recovery n k r B ↔ allowance n ≤ r :=
  ⟨necessary hn hk hu,sufficient hn hk hb⟩

end Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
