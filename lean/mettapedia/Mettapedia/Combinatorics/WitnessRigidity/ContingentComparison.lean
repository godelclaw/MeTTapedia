import Mettapedia.Combinatorics.WitnessRigidity.ContingentSensor

/-!
# Comparing repeated observations by small common reports

The time horizon limits the order of distinctions that can affect
contingent construction. A further report may be taken on every step,
on the input determined by the current hidden state.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Finset
variable {X A O W C D I : Type*} {n b : ℕ}

theorem cap_step {q : ℕ} (pos : 0 < q) (b n : ℕ) : cap q b n ≤ cap q b (n+1) := by
  rw [cap]
  exact le_trans (Nat.le_mul_of_pos_left _ pos)
    ((Nat.le_add_left _ _).trans (le_max_right _ _))

namespace System
variable [Fintype A] [Nonempty W] {M : System X A O W} {J : Set X → Prop}
  (k : X → I) {r : I → C → Prop} {s : I → D → Prop}

theorem TerminalBound.initial (T : M.TerminalBound J b)
    (down : ∀ p q, J p → q ⊆ p → J q)
    (small : Refines r s (cap (Fintype.card A) b n))
    (plain : ∀ p, J p → (M.addSensor k s).wins p n → (M.addSensor k r).wins p n)
    {p : Set X} (hp : J p) (h : M.observed k s p n) : M.observed k r p n := by
  classical
  intro c
  have inv := down p (cell k r p c) hp (fun _ hx => hx.1)
  apply (local_iff (T.sensor k r down) inv n).mpr
  intro u sub bound
  by_cases ne : u.Nonempty
  · have together' : together r (u.image k) := by
      refine ⟨c,?_⟩
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact (sub hx).2
    obtain ⟨d,hd⟩ := small _ (ne.image k) (card_image_le.trans bound) together'
    refine plain ↑u (down _ _ inv sub) ((M.addSensor k s).wins_down ?_ (h d))
    exact fun _ hx => ⟨(sub hx).1,hd _ (mem_image_of_mem k hx)⟩
  · rw [not_nonempty_iff_eq_empty.mp ne]
    exact ⟨.finish (Classical.arbitrary W),by simp [solves]⟩

variable [Nonempty A]

/-- At each move a smaller support suffices. No global translation of
individual reports is needed. The transferred policy may change. -/
theorem TerminalBound.compare (T : M.TerminalBound J b)
    (down : ∀ p q, J p → q ⊆ p → J q)
    (tr : ∀ i, ∃ c, r i c) (ts : ∀ i, ∃ d, s i d)
    (small : Refines r s (cap (Fintype.card A) b n))
    {p : Set X} (hp : J p) (h : M.observed k s p n) : M.observed k r p n := by
  induction n generalizing p with
  | zero =>
    exact T.initial k down small
      (fun p _ win => (M.sensor_zero ..).mpr ((M.sensor_zero ..).mp win)) hp h
  | succ n ih =>
    refine T.initial k down small ?_ hp h
    intro q hq win
    rw [M.sensor_succ k s ts] at win
    rw [M.sensor_succ k r tr]
    rcases win with done | ⟨a,ok,next⟩
    · exact .inl done
    exact .inr ⟨a,ok,fun o => ih (small.lower (cap_step Fintype.card_pos _ _))
      (T.closed _ hq _ _) (next o)⟩

theorem Visible.compare {o : X → O} (v : M.Visible o)
    (tr : ∀ i, ∃ c, r i c) (ts : ∀ i, ∃ d, s i d)
    (small : Refines r s (Fintype.card A ^ n))
    {p : Set X} (hp : uniform o p) (h : M.observed k s p n) : M.observed k r p n := by
  rw [← cap_visible Fintype.card_pos] at small
  exact v.terminal.compare k (fun _ _ hp sub _ hx _ hy => hp _ (sub hx) _ (sub hy))
    tr ts small hp h

theorem arbitrary_compare [Fintype W]
    (tr : ∀ i, ∃ c, r i c) (ts : ∀ i, ∃ d, s i d)
    (small : Refines r s (cap (Fintype.card A) (Fintype.card W) n))
    {p : Set X} (h : M.observed k s p n) : M.observed k r p n :=
  M.arbitrary.compare k (by simp) tr ts small trivial h

end System
end Mettapedia.Combinatorics.WitnessRigidity.Contingent
