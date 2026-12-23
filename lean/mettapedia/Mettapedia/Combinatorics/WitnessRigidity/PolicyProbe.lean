import Mettapedia.Combinatorics.WitnessRigidity.PolicyHistory

/-!
# Single-branch tests

A neutral answer is a public way to end successfully at any time.
In its presence every separating history becomes an actual separating
plan. Only one response to each action can continue the test.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Policy

variable {X Y A O W : Type*} {n : ℕ}
    {M : System X A O W} {N : System Y A O W} {s : Set X} {t : Set Y}
    {h : List (A × O)} {e : W ⊕ A} {w : W}

def charge : W ⊕ A → ℕ
  | .inl _ => 0
  | .inr _ => 1

theorem fits (ok : M.allows s n h e) : h.length + charge e ≤ n := by
  induction h generalizing s n with
  | nil =>
    cases e with
    | inl => simp [charge]
    | inr =>
      cases n with
      | zero => simp [System.allows] at ok
      | succ => simp [charge]
  | cons p h ih =>
    cases n with
    | zero => simp [System.allows] at ok
    | succ n =>
      rw [System.allows] at ok
      have := ih ok.2
      simp only [List.length_cons]
      omega

theorem neutral (yes : ∀ x, M.accept x w) (a : A) :
    M.usable s (n+1) a ↔ ∀ x ∈ s, M.enabled x a := by
  rw [M.usable_succ]
  exact ⟨And.left,fun live => ⟨live,fun _ => ⟨.finish w,fun x _ => yes x⟩⟩⟩

open scoped Classical in
noncomputable def probe (w : W) : (n : ℕ) → List (A × O) → W ⊕ A → Plan A O W n
  | _, [], .inl v => .finish v
  | 0, _, _ => .finish w
  | _+1, [], .inr a => .move a (fun _ => .finish w)
  | k+1, (a,o)::tail, e => .move a (fun r =>
      if r = o then probe w k tail e else .finish w)

theorem probe_iff (yes : ∀ x, M.accept x w) (le : h.length + charge e ≤ n) :
    M.solves s (probe w n h e) ↔ M.allows s n h e := by
  classical
  induction h generalizing s n with
  | nil =>
    cases e with
    | inl v => simp [probe,System.solves,System.safe,System.allows]
    | inr a =>
      cases n with
      | zero => simp [charge] at le
      | succ =>
        rw [probe,System.allows,neutral yes,M.solves_move]
        exact ⟨And.left,fun ok => ⟨ok,fun _ x _ => yes x⟩⟩
  | cons p h ih =>
    obtain ⟨a,o⟩ := p
    cases n with
    | zero => simp at le
    | succ n =>
      simp only [List.length_cons] at le
      rw [probe,System.allows,neutral yes,M.solves_move]
      apply and_congr_right
      intro _
      rw [← ih (s := M.post s a o) (by omega)]
      constructor
      · intro all
        simpa using all o
      intro ok r
      by_cases eq : r = o
      · subst r
        simpa
      simpa only [ite_eq_right eq] using
        (show M.solves (M.post s a r) (Plan.finish (n := n) w) from fun x _ => yes x)

theorem probes_complete (left : ∀ x, M.accept x w) (right : ∀ y, N.accept y w) :
    transfer M s N t n ↔
      ∀ h e, M.solves s (probe w n h e) → N.solves t (probe w n h e) := by
  refine ⟨fun tr _ _ => tr _,fun all => transfer_iff.mpr ?_⟩
  intro h e ok
  have le := fits ok
  exact (probe_iff right le).mp (all h e ((probe_iff left le).mpr ok))

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Policy
