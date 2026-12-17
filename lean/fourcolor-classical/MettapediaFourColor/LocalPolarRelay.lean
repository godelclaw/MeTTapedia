import MettapediaFourColor.LocalPolarForce

/-! # All three channels are forced, from either end -/
namespace FourColor.Augment.Local.Polar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {n : ℕ}

variable [DecidableRel (graph n).Adj] {M : SimpleGraph (V n)} {p : V n → F2}

abbrev Row (M : SimpleGraph (V n)) (p : V n → F2) (b : Bool) (i : ℕ) :=
  ∀ t, Held M (pin n i b t) 0 ∧ Held M (pin n i (!b) t) 0 ∧
    p (pin n i b t) ≠ p (pole n b)

theorem north (g : Geometry (graph n)) (s : State (graph n) M p) (h : Fixed M false)
    (k : rank M ≤ 2) {i : ℕ} (a : i ≤ n) : Row M p false i := by
  simp only [Row,Bool.not_false]
  induction i with
  | zero =>
    intro t
    have m : Held M (pin n 0 false t) 0 := (h.2 t).symm
    refine ⟨m,force_pair g s h k rfl rfl ?_ m ?_ ?_⟩
    · simp [pin,pole]
    · have u := away s (h.2 (t+1)) (show (2 : T) ≠ 1 by decide)
      change ¬M.Adj (pin n 0 true t) (arm n false (t+1))
      change ¬M.Adj (arm n false (t+1)) (pin n 0 true (t+1-1)) at u
      rwa [adj_comm,add_sub_cancel_right] at u
    · exact apart s (h.2 (t+1)) (i := 0) (by decide)
  | succ i ih =>
    have w : i < n := by omega
    specialize ih w.le
    intro t
    have m : Held M (pin n (i+1) false t) 0 := by
      have u := (ih t).2.1
      unfold Held at u ⊢
      rw [rport w.le] at u
      rw [lport a,adj_comm]
      simpa only [right,left,ite_eq_right w.ne,ite_true,Nat.succ_ne_zero,ite_false,
        Nat.add_sub_cancel] using u
    have l : port (pin n (i+1) true t) 2 = pin n i false (t+1) := by
      rw [rport a]; simp [left]
    refine ⟨m,force_pair g s h k (by rw [lport a]; rfl) (by rw [rport a]; rfl)
      (by simp [pin,pole]) m ?_ (l.symm ▸ (ih (t+1)).2.2)⟩
    have u := away s (ih (t+1)).1 (show (2 : T) ≠ 0 by decide)
    unfold Held at u ⊢
    rw [l,adj_comm]
    rw [lport w.le] at u
    simpa [right,w.ne] using u

theorem south (g : Geometry (graph n)) (s : State (graph n) M p) (h : Fixed M true)
    (k : rank M ≤ 2) {i : ℕ} (a : i ≤ n) : Row M p true i := by
  simp only [Row,Bool.not_true]
  induction a using Nat.decreasingInduction with
  | self =>
    intro t
    have m : Held M (pin n n true t) 0 := by
      unfold Held
      rw [rport le_rfl]
      simpa [right] using! (h.2 t).symm
    have l : port (pin n n false t) 2 = arm n true (t-1) := by
      rw [lport le_rfl]; simp [right]
    refine ⟨m,force_pair g s h k (by rw [rport le_rfl]; rfl) (by rw [lport le_rfl]; rfl)
      (by simp [pin,pole]) m ?_ ?_⟩
    · have u := away s (h.2 (t-1)) (show (2 : T) ≠ 1 by decide)
      unfold Held
      rw [l,adj_comm]
      change ¬M.Adj (arm n true (t-1)) (pin n n false (t-1+1)) at u
      rwa [sub_add_cancel] at u
    · rw [l]
      exact apart s (h.2 (t-1)) (i := 0) (by decide)
  | of_succ i a ih =>
    have w : i < n := by omega
    intro t
    have m : Held M (pin n i true t) 0 := by
      have u := (ih t).2.1
      unfold Held at u ⊢
      rw [lport w] at u
      rw [rport w.le,adj_comm]
      simpa [right,left,w.ne] using u
    have l : port (pin n i false t) 2 = pin n (i+1) true (t-1) := by
      rw [lport w.le]; simp [right,w.ne]
    refine ⟨m,force_pair g s h k (by rw [rport w.le]; rfl) (by rw [lport w.le]; rfl)
      (by simp [pin,pole]) m ?_ (l.symm ▸ (ih (t-1)).2.2)⟩
    have u := away s (ih (t-1)).1 (show (2 : T) ≠ 0 by decide)
    unfold Held at u ⊢
    rw [l,adj_comm]
    rw [rport w] at u
    simpa [left] using u

end
end FourColor.Augment.Local.Polar
