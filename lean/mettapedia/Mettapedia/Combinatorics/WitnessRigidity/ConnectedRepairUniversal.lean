import Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepairPattern

/-!
# The exact threshold for connectivity of the entire integer box
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}
variable {s t : Finset ℕ}


def Universal (n k r : ℕ) :=
  ∀ x y, Allowed n k r x → Allowed n k r y → Link n k r x y

theorem included (h : Link n k r x y) : Path n r x y := by
  induction h with
  | single h => exact one h.1.2 h.2.1.2 h.2.2
  | tail _ h ih => exact ih.trans (one h.1.2 h.2.1.2 h.2.2)

theorem extreme (hn : 2 ≤ n) (h : Path n r 0 finish) : radius n+1 ≤ r := by
  by_contra! hh
  have he := raise h (show r ≤ radius n by omega)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hl (x : Clock) (hp : Path (n+1+1) (radius (n+1+1)) 0 x) : Below (n+1) x := by
    have hs : Below (n+1) 0 := Or.inl (positive (by omega))
    induction hp with
    | single h => exact hs.next h.2.2 h.1 h.2.1
    | tail _ h ih => exact ih.next h.2.2 h.1 h.2.1
  have hu : target (n+1+1) < finish (n+1+1) := (target_bound _).2
  rcases hl _ he with h|h
  · exact hu.not_ge h.le
  exact hu.ne h.1.symm

theorem top (n r : ℕ) (hk : 0 < k) : Allowed n k r finish := by
  refine ⟨?_,(clean _).2.trans_le (Nat.zero_le _)⟩
  intro i _
  have hh : 0 ≤ finish i := by unfold finish; positivity
  have hu := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ k by omega) hh
  exact ⟨hh,by simpa [full] using hu⟩

theorem bottom (n k r : ℕ) : Allowed n k r 0 :=
  ⟨fun i _ => ⟨le_rfl,show (0:ℤ) ≤ full k i by unfold full finish; positivity⟩,
    (clean _).1.trans_le (Nat.zero_le _)⟩

theorem universal_iff (hn : 2 ≤ n) (hk : 0 < k) :
    Universal n k r ↔ allowance n ≤ r := by
  refine ⟨?_,fun h _ _ => box hn h⟩
  intro h
  have ht := top n r hk
  have hb := extreme hn (included (h _ _ (bottom ..) ht))
  refine max_le hb ?_
  by_contra! hh
  have hc : (choices n r).Nonempty := by
    rw [← card_pos,count]
    exact Nat.choose_pos (by omega)
  obtain ⟨s,hs⟩ := hc
  have hp := pinned hn hs
  have ha := included (h _ _ ⟨capacity s hk,hp.1⟩ ht)
  have he := hp.fixed ha 0 (Nat.zero_le _)
  simp [pattern,finish] at he

end Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
