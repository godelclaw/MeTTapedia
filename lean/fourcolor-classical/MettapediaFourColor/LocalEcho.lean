import MettapediaFourColor.LocalLoom

/-!
# Clearing a dye and retracing the path

A binary word can wait one layer, with the two surviving dyes
exchanged. This makes a return trip possible even on a staggered
schedule. The same trip serves all pairs at the entrance.
-/
namespace FourColor.Augment.Local.Rails
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I : Type} {P Q : Equiv.Perm I} {w u v : Word I} {n m : ℕ}

theorem Weave.follow (a : Weave P Q n w u)
    (b : n % 2 = 0 → Weave P Q m u v) (c : n % 2 = 1 → Weave Q P m u v) :
    Weave P Q (n+m) w v := by
  induction a with
  | nil => simpa using b rfl
  | @cons P Q n w x u h _ ih =>
    rw [show n+1+m = n+m+1 by omega]
    exact .cons h (ih (fun _ => c (by omega)) (fun _ => b (by omega)))

theorem Weave.snoc (a : Weave P Q n w u) (b : n % 2 = 0 → Layer P u v)
    (c : n % 2 = 1 → Layer Q u v) : Weave P Q (n+1) w v :=
  a.follow (fun e => .cons (b e) (.nil ..)) (fun e => .cons (c e) (.nil ..))

theorem Weave.backwards (a : Weave P Q n w u) :
    (n % 2 = 0 → Weave Q P n u w) ∧ (n % 2 = 1 → Weave P Q n u w) := by
  induction a with
  | nil => exact ⟨fun _ => .nil ..,by simp⟩
  | @cons P Q n w x u h _ ih =>
    constructor
    · intro e
      exact (ih.2 (by omega)).snoc (fun _ => by omega) (fun _ => h.rev)
    intro e
    exact (ih.1 (by omega)).snoc (fun _ => h.rev) (fun _ => by omega)

theorem Weave.echo (a : Weave P Q n w u) (b : Binary u) :
    Weave P Q (2*n+1) w (flip w) := by
  induction a with
  | nil => exact .cons (b.wait _) (.nil ..)
  | @cons P Q n w x u h _ ih =>
    rw [show 2*(n+1)+1 = (2*n+1+1)+1 by omega]
    exact .cons h ((ih b).snoc (fun _ => by omega) (fun _ => h.rev.flipBoth))

/-- The selected common output at an equal pair may depend on the pair. -/
def next (P : Equiv.Perm I) (w : Word I) (f : Dye → Dye) : Word I
  | (true,i) => if w (true,i) = w (false,P i) then f (w (true,i)) else w (false,P i)
  | (false,j) => if w (true,P.symm j) = w (false,j) then f (w (true,P.symm j))
      else w (true,P.symm j)

def put (f : Dye → Dye) (a b : Dye) := if a = b then f a else b

@[simp] theorem next_l (P : Equiv.Perm I) (w : Word I) (f : Dye → Dye) (i : I) :
    next P w f (true,i) = put f (w (true,i)) (w (false,P i)) := rfl

@[simp] theorem next_r (P : Equiv.Perm I) (w : Word I) (f : Dye → Dye) (i : I) :
    next P w f (false,P i) = put f (w (false,P i)) (w (true,i)) := by
  simp only [next,Equiv.symm_apply_apply,put]
  split <;> simp_all [eq_comm]

theorem next_wash (P : Equiv.Perm I) (w : Word I) (f : Dye → Dye)
    {d : Dye} (h : ∀ a, f a ≠ d) (i : I) : Wash d P w (next P w f) i := by
  simp only [Wash,next_l,next_r,put]
  by_cases e : w (true,i) = w (false,P i)
  · simp [e,h]
  simp only [ite_eq_right e,ite_eq_right (Ne.symm e)]
  exact ⟨fun t => ⟨t, fun k => e (k.trans t.symm)⟩,fun t => ⟨t,fun k => e (t.trans k.symm)⟩⟩

def dark (a : Dye) : Dye := if a = 0 then 1 else 0

theorem clear (n : ℕ) (P Q : Equiv.Perm I) (w : Word I) :
    ∃ u, Weave P Q n w u ∧ Trace 2 P Q n w u := by
  induction n generalizing P Q w with
  | zero => exact ⟨_,.nil ..,Trace.nil 2 P Q w⟩
  | succ n ih =>
    obtain ⟨v,a,b⟩ := ih Q P (next P w dark)
    refine ⟨v,.cons ?_ a,b.cons (next_wash _ _ _ (by unfold dark; decide +kernel))⟩
    intro i
    rw [next_l,next_r]
    exact (by unfold dark valid put; decide +kernel :
      ∀ a b, valid a b (put dark b a) (put dark a b)) _ _

variable [Fintype I]

theorem binary_of_round (a : Round P Q m) (b : Balanced w) :
    ∃ u, Weave P Q m w u ∧ Binary u := by
  obtain ⟨u,h,t⟩ := clear m P Q w
  exact ⟨_,h,t.gone a (h.balanced b)⟩

/-- At every equal pair, route both inputs to dye 2. At the end of the
return trip choose 0 for each of those pairs. -/
theorem virtual (a : Round Q P m) (b : Balanced w) (s : Binary w) :
    Weave P Q (2*m+3) w (next P w (fun _ => 0)) := by
  have h : Layer P w (next P w (fun _ => 2)) := by
    intro i
    rw [next_l,next_r]
    exact (by unfold valid put; decide +kernel : ∀ a b, a ≠ 2 → b ≠ 2 →
      valid a b (put (fun _ => 2) b a) (put (fun _ => 2) a b)) _ _ (s _) (s _)
  obtain ⟨u,r,t⟩ := binary_of_round a (h.balanced b)
  refine .cons h ((r.echo t).snoc (fun _ => by omega) (fun _ => ?_))
  intro i
  simp only [flip,next_l,next_r]
  exact (by unfold swapDye valid put; decide +kernel : ∀ a b, a ≠ 2 → b ≠ 2 →
    valid (swapDye (put (fun _ => 2) a b)) (swapDye (put (fun _ => 2) b a))
      (put (fun _ => 0) b a) (put (fun _ => 0) a b)) _ _ (s _) (s _)

end
end FourColor.Augment.Local.Rails
