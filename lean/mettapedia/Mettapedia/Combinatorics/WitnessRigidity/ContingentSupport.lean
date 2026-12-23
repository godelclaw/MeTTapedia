import Mettapedia.Combinatorics.WitnessRigidity.ContingentDual

/-!
# Small supports for a fixed refutation

A certificate can be retained after deleting almost all hidden worlds.
The bound counts actions, not the alphabet of possible reports. A local
Helly bound for terminal failures propagates through arbitrary hidden
nondeterminism. Its zero case covers an observer that sees whether
each immediate answer is acceptable.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Finset
variable {X A O W : Type*} {n h : ℕ}

def cap (q h : ℕ) : ℕ → ℕ
  | 0 => max 1 h
  | n+1 => max 1 (h + q * cap q h n)

theorem one_le_cap (q h n : ℕ) : 1 ≤ cap q h n := by
  cases n <;> rw [cap] <;> exact le_max_left _ _

theorem cap_visible {q : ℕ} (hq : 0 < q) (n : ℕ) : cap q 0 n = q ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cap,ih,zero_add,← pow_succ',max_eq_right (Nat.one_le_pow _ _ hq)]

namespace System

variable (M : System X A O W)

/-- The invariant J holds on admissible populations. The terminal witness
set may be empty when rejection is inherited by every nonempty subset. -/
structure TerminalBound (J : Set X → Prop) (h : ℕ) : Prop where
  closed : ∀ s, J s → ∀ a o, J (M.post s a o)
  keep : ∀ s, J s → M.rejects s → ∃ t : Finset X, ↑t ⊆ s ∧ t.card ≤ h ∧
    ∀ u : Set X, ↑t ⊆ u → u ⊆ s → u.Nonempty → M.rejects u

def branch (n : ℕ) (s : Set X) (a : A) : Option (O × Counter A O n) → Prop
  | none => ∃ x ∈ s, ¬ M.enabled x a
  | some (o,d) => M.valid n (M.post s a o) d

theorem valid_succ (s : Set X) (c : Counter A O (n+1)) :
    M.valid (n+1) s c ↔ M.rejects s ∧ ∀ a,
      M.branch n s a ((show A → Option (O × Counter A O n) from c) a) := by
  rw [valid]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro a
  split <;> rename_i eq <;> rw [eq] <;> rfl

theorem branch_up {s t : Set X} {a : A} {r : Option (O × Counter A O n)}
    (sub : s ⊆ t) (b : M.branch n s a r) : M.branch n t a r := by
  rcases r with _ | ⟨o,d⟩
  · obtain ⟨x,hx,no⟩ := b
    exact ⟨x,sub hx,no⟩
  · exact M.valid_up (c := d) (M.post_mono sub a o) b

/-- Each demanded successor needs at most one predecessor. -/
theorem pull {s : Set X} {a : A} {o : O} {u : Finset X}
    (hu : ↑u ⊆ M.post s a o) :
    ∃ t : Finset X, ↑t ⊆ s ∧ t.card ≤ u.card ∧ ↑u ⊆ M.post ↑t a o := by
  classical
  choose f hf using fun y : ↥u => hu y.property
  refine ⟨univ.image f,?_,card_image_le.trans (by simp),?_⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact (hf y).1
  · intro y hy
    exact ⟨f ⟨y,hy⟩,mem_image_of_mem _ (mem_univ _),(hf ⟨y,hy⟩).2⟩

private theorem pad {s : Set X} {t : Finset X} {k : ℕ} (ne : s.Nonempty)
    (sub : ↑t ⊆ s) (b : t.card ≤ k) :
    ∃ u : Finset X, ↑u ⊆ s ∧ u.card ≤ max 1 k ∧ ↑t ⊆ (↑u : Set X) ∧ (↑u : Set X).Nonempty := by
  by_cases ht : t.Nonempty
  · exact ⟨t,sub,b.trans (le_max_right _ _),Set.Subset.rfl,ht.to_set⟩
  obtain ⟨x,hx⟩ := ne
  rw [not_nonempty_iff_eq_empty.mp ht]
  exact ⟨{x},by simpa using hx,by simp,by simp,by simp⟩

variable {M} {J : Set X → Prop} [Nonempty W]

theorem valid_nonempty {s : Set X} {c : Counter A O n} (hc : M.valid n s c) :
    s.Nonempty := by
  have fail : M.rejects s := (M.rejects_iff _).mpr
    (fun h => M.sound _ c hc (M.extend _ (Nat.zero_le _) h))
  obtain ⟨x,hx,_⟩ := fail (Classical.arbitrary W)
  exact ⟨x,hx⟩

/-- A fixed counterstrategy needs only finitely many original states, even
with infinitely many reports or infinitely many successors per step. -/
theorem support [Fintype A] (T : M.TerminalBound J h) {s : Set X} (hs : J s)
    {c : Counter A O n} (hc : M.valid n s c) :
    ∃ t : Finset X, ↑t ⊆ s ∧ t.card ≤ cap (Fintype.card A) h n ∧ M.valid n ↑t c := by
  classical
  induction n generalizing s with
  | zero =>
    have ne := valid_nonempty hc
    rw [valid] at hc
    obtain ⟨t,sub,b,ok⟩ := T.keep s hs hc
    obtain ⟨u,su,bu,tu,hu⟩ := pad ne sub b
    exact ⟨u,su,bu,ok _ tu su hu⟩
  | succ n ih =>
    have ne := valid_nonempty hc
    let r : A → Option (O × Counter A O n) := c
    obtain ⟨no,ha⟩ := (M.valid_succ s c).mp hc
    obtain ⟨t,sub,b,ok⟩ := T.keep s hs no
    have parts : ∀ a, ∃ u : Finset X, ↑u ⊆ s ∧ u.card ≤ cap (Fintype.card A) h n ∧
        M.branch n ↑u a (r a) := by
      intro a
      have hr : M.branch n s a (r a) := ha a
      cases e : r a with
      | none =>
        rw [e,branch] at hr
        obtain ⟨x,hx,off⟩ := hr
        exact ⟨{x},by simpa using hx,by rw [card_singleton]; exact one_le_cap ..,
          x,mem_singleton_self _,off⟩
      | some z =>
        obtain ⟨o,d⟩ := z
        rw [e,branch] at hr
        obtain ⟨v,sv,bv,hv⟩ := ih (T.closed s hs a o) hr
        obtain ⟨u,su,bu,sub⟩ := M.pull sv
        exact ⟨u,su,bu.trans bv,M.valid_up sub hv⟩
    choose f hf using parts
    let u := t ∪ univ.biUnion f
    have su : ↑u ⊆ s := by
      intro x hx
      rcases mem_union.mp hx with ht | hmem
      · exact sub ht
      obtain ⟨a,_,he⟩ := mem_biUnion.mp hmem
      exact (hf a).1 he
    have bu : u.card ≤ h + Fintype.card A * cap (Fintype.card A) h n :=
      (card_union_le _ _).trans (Nat.add_le_add b
        (card_biUnion_le_card_mul univ f _ (fun a _ => (hf a).2.1)))
    obtain ⟨v,sv,bv,uv,hv⟩ := pad ne su bu
    refine ⟨v,sv,bv,(M.valid_succ _ c).mpr ⟨ok _ ?_ sv hv,fun a => ?_⟩⟩
    · exact fun _ hx => uv (mem_union_left _ hx)
    · apply M.branch_up _ (hf a).2.2
      exact fun _ hx => uv (mem_union_right _ (mem_biUnion.mpr ⟨a,mem_univ _,hx⟩))

theorem local_iff [Fintype A] (T : M.TerminalBound J h) {s : Set X} (hs : J s) (n : ℕ) :
    M.wins s n ↔ ∀ t : Finset X, ↑t ⊆ s → t.card ≤ cap (Fintype.card A) h n → M.wins ↑t n := by
  refine ⟨fun win _ sub _ => M.wins_down sub win,fun small => ?_⟩
  by_contra no
  obtain ⟨c,hc⟩ := (M.dual s n).mp no
  obtain ⟨t,sub,b,ht⟩ := support T hs hc
  exact M.sound _ c ht (small t sub b)

end System
end Mettapedia.Combinatorics.WitnessRigidity.Contingent
