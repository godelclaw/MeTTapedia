import Mettapedia.Combinatorics.WitnessRigidity.PolicyResidual

/-!
# The cost information sufficient for every downward terminal test

A view can carry both an outcome and an ordered resource. A threshold
test either accepts everything or rejects the principal upper set of
one view. These tests are complete for transferring plans with arbitrary
downward terminal tests. No finiteness or maximum is assumed.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Policy

universe u v w z

structure Monitor (X : Type u) (A : Type v) (O : Type w) (V : Type z) where
  view : X → V
  step : X → A → O → X → Prop

namespace Monitor

variable {X Y A O W : Type*} {V : Type z} {n : ℕ}

def game (M : Monitor X A O V) (test : W → V → Prop) : System X A O W where
  accept x w := test w (M.view x)
  step := M.step

variable [Preorder V]

def downward (test : W → V → Prop) :=
  ∀ w v u, v ≤ u → test w u → test w v

def avoid : Option V → V → Prop
  | none, _ => True
  | some v, u => ¬ v ≤ u

theorem downward_avoid : downward (avoid (V := V)) := by
  rintro (_|l) v u le ok
  · trivial
  exact fun h => ok (h.trans le)

abbrev audit (M : Monitor X A O V) := M.game avoid

def bounds (M : Monitor X A O V) (s : Set X) (N : Monitor Y A O V) (t : Set Y) (n : ℕ) :=
  ∀ h : List (A × O), h.length ≤ n → M.audit.legal s h →
    (∀ y ∈ N.audit.after t h, ∃ x ∈ M.audit.after s h, N.view y ≤ M.view x) ∧
    (h.length < n → ∀ a, M.audit.ready (M.audit.after s h) a →
      N.audit.ready (N.audit.after t h) a)

variable {M : Monitor X A O V} {s : Set X} {N : Monitor Y A O V} {t : Set Y}

theorem audit_bounds (tr : transfer M.audit s N.audit t n) : bounds M s N t n := by
  have sim := (refines_iff (w := none) (M := M.audit) (fun _ => trivial)).mp tr
  intro h len ok
  obtain ⟨pass,ready⟩ := sim h len ok
  refine ⟨fun y hy => ?_,ready⟩
  by_contra! no
  have fail := pass (some (N.view y)) no y hy
  exact fail le_rfl

theorem game_after (test : W → V → Prop) (h : List (A × O)) :
    (M.game test).after s h = M.audit.after s h := by
  induction h generalizing s with
  | nil => rfl
  | cons p h ih => rw [System.after,System.after,ih]; rfl

theorem game_legal (test : W → V → Prop) (h : List (A × O)) :
    (M.game test).legal s h ↔ M.audit.legal s h := by
  induction h generalizing s with
  | nil => rfl
  | cons p h ih => rw [System.legal,System.legal,ih]; rfl

theorem bounds_transfer (sim : bounds M s N t n) {test : W → V → Prop}
    (mono : downward test) : transfer (M.game test) s (N.game test) t n := by
  apply of_refines
  intro h len ok
  obtain ⟨cover,ready⟩ := sim h len ((game_legal ..).mp ok)
  rw [game_after (M := M) test h,game_after (M := N) test h]
  refine ⟨fun a yes y hy => ?_,ready⟩
  obtain ⟨x,hx,le⟩ := cover y hy
  exact mono a _ _ le (yes x hx)

theorem audit_iff : transfer M.audit s N.audit t n ↔ bounds M s N t n :=
  ⟨audit_bounds,fun h => bounds_transfer h downward_avoid⟩

theorem universal :
    bounds M s N t n ↔ ∀ (W : Type z) (test : W → V → Prop), downward test →
      transfer (M.game test) s (N.game test) t n :=
  ⟨fun sim _ _ h => bounds_transfer sim h,fun all => audit_bounds (all _ _ downward_avoid)⟩

theorem probes_iff :
    bounds M s N t n ↔
      ∀ h e, M.audit.solves s (probe none n h e) → N.audit.solves t (probe none n h e) :=
  audit_iff.symm.trans (probes_complete (fun _ => trivial) (fun _ => trivial))

end Monitor
end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Policy
