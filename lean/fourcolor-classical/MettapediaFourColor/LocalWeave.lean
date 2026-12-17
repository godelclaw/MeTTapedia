import MettapediaFourColor.LocalEcho

/-!
# A quadratic bound for staggered collars

First clear dye 2. Simulate m layers clearing dye 1, each by
an odd number of physical layers. The two sides of the collar can
thus reach the same constant word. No preparatory agreement between
the two caps is required.
-/
namespace FourColor.Augment.Local.Rails
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I : Type} {P Q : Equiv.Perm I} {w u v : Word I} {n m : ℕ}

theorem Binary.next_zero (b : Binary w) (P : Equiv.Perm I) :
    Binary (next P w (fun _ => 0)) := by
  rintro ⟨x,i⟩
  cases x <;> simp only [next] <;> split <;> first | exact b _ | decide


structure Crosses (P Q : Equiv.Perm I) (m : ℕ) : Prop where
  forward : Round P Q m
  backward : Round Q P m

theorem Crosses.rev (c : Crosses P Q m) : Crosses Q P m := ⟨c.backward,c.forward⟩

variable [Fintype I]

theorem Crosses.clear_one (c : Crosses P Q m) (b : Balanced w) (s : Binary w) (n : ℕ) :
    ∃ u, Weave P Q ((2*m+3)*n) w u ∧ Binary u ∧ Trace 1 P Q n w u := by
  induction n generalizing P Q w with
  | zero =>
    rw [Nat.mul_zero]
    exact ⟨w,.nil ..,s,Trace.nil 1 P Q w⟩
  | succ n ih =>
    have h := virtual c.backward b s
    obtain ⟨u,t,r,e⟩ := ih c.rev (h.balanced b) (s.next_zero P)
    rw [Nat.mul_succ,Nat.add_comm]
    exact ⟨_,h.follow (fun _ => by omega) (fun _ => t),r,
      e.cons (next_wash _ _ _ (by decide +kernel))⟩

theorem Crosses.constant (c : Crosses P Q m) (b : Balanced w) (s : Binary w) :
    Weave P Q ((2*m+3)*m) w (fun _ => 0) := by
  obtain ⟨u,t,r,e⟩ := c.clear_one b s m
  have z := e.gone c.forward (t.balanced b)
  have f : u = (fun _ => 0) := funext fun i =>
    (by decide +kernel : ∀ a : Dye, a ≠ 2 → a ≠ 1 → a = 0) _ (r i) (z i)
  rwa [← f]

def span (m : ℕ) := 2 * (m * (m + 2))

theorem Crosses.forward_zero (c : Crosses P Q m) (b : Balanced w) :
    Weave P Q (span m) w (fun _ => 0) := by
  obtain ⟨u,a,s⟩ := binary_of_round c.forward b
  rw [show span m = m+(2*m+3)*m by unfold span; ring]
  exact a.follow (fun _ => c.constant (a.balanced b) s)
    (fun _ => c.rev.constant (a.balanced b) s)

theorem Crosses.zero (c : Crosses P Q m) (b : Balanced w) :
    Weave P Q (span m) (fun _ => 0) w :=
  (c.rev.forward_zero b).backwards.1 (by unfold span; omega)

/-- Extra layers may be arbitrary. Pass through them before the
two trips to the constant word. -/
theorem Crosses.mix (c : Crosses P Q m) (b : Balanced w) (e : Balanced u)
    (h : 4 * (m * (m + 2)) ≤ n) : Weave P Q n w u := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have both {A B : Equiv.Perm I} {v : Word I} (r : Crosses A B m) (t : Balanced v) :
      Weave A B (4 * (m * (m + 2))) v u := by
    rw [show 4*(m*(m + 2)) = span m + span m by unfold span; omega]
    exact (r.forward_zero t).follow (fun _ => r.zero e) (fun _ => r.rev.zero e)
  obtain ⟨v,a,_⟩ := clear k P Q w
  rw [Nat.add_comm]
  exact a.follow (fun _ => both c (a.balanced b)) (fun _ => both c.rev (a.balanced b))

end
end FourColor.Augment.Local.Rails
