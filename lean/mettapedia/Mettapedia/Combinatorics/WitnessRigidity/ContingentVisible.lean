import Mettapedia.Combinatorics.WitnessRigidity.ContingentSupport

/-!
# Visible verification removes the terminal factor

If the observer can check an answer at the current state and every
transition reports the next observation, a nonempty population of
indistinguishable states rejects all immediate answers as soon as one
of its states does. In fact it suffices to report whether *some* fixed
answer is available uniformly, in the precise sense of TerminalBound 0.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Finset
variable {X A O W : Type*} {n : ℕ}

namespace System

variable (M : System X A O W)

/-- Even a completely unobserved verifier costs at most one counterexample
per possible immediate answer. -/
theorem arbitrary [Fintype W] : M.TerminalBound (fun _ => True) (Fintype.card W) where
  closed := by simp
  keep s _ no := by
    classical
    choose f hf using no
    refine ⟨univ.image f,?_,card_image_le.trans (card_univ.le),?_⟩
    · intro x hx
      obtain ⟨w,_,rfl⟩ := mem_image.mp hx
      exact (hf w).1
    · exact fun _ sub _ _ w => ⟨f w,sub (mem_image_of_mem f (mem_univ w)),(hf w).2⟩

theorem finite_test [Fintype A] [Fintype W] [Nonempty W] (s : Set X) (n : ℕ) :
    M.wins s n ↔ ∀ t : Finset X, ↑t ⊆ s →
      t.card ≤ cap (Fintype.card A) (Fintype.card W) n → M.wins ↑t n :=
  local_iff M.arbitrary trivial n

/-- Acceptance of every proposed answer factors through the report.
No condition is imposed on the availability or effects of an action. -/
structure Visible (o : X → O) : Prop where
  reports : ∀ ⦃x a b y⦄, M.step x a b y → o y = b
  checks : ∀ ⦃x y⦄, o x = o y → ∀ w, M.accept x w ↔ M.accept y w

def uniform (o : X → O) (s : Set X) := ∀ x ∈ s, ∀ y ∈ s, o x = o y

variable {M} {o : X → O}

theorem Visible.terminal (v : M.Visible o) : M.TerminalBound (uniform o) 0 where
  closed s _ a b := by
    rintro x ⟨_,_,hx⟩ y ⟨_,_,hy⟩
    exact (v.reports hx).trans (v.reports hy).symm
  keep s h no := by
    refine ⟨∅,by simp,by simp,?_⟩
    rintro u _ sub ⟨y,hy⟩ w
    obtain ⟨x,hx,bad⟩ := no w
    exact ⟨y,hy,fun ok => bad ((v.checks (h _ hx _ (sub hy)) w).mpr ok)⟩

/-- Exact visibility, arbitrary partial moves, and an arbitrary observation
alphabet. A local test charges only the action alphabet and the horizon. -/
theorem Visible.test [Fintype A] [Nonempty A] [Nonempty W] (v : M.Visible o)
    {s : Set X} (hs : uniform o s) (n : ℕ) :
    M.wins s n ↔ ∀ t : Finset X, ↑t ⊆ s →
      t.card ≤ Fintype.card A ^ n → M.wins ↑t n := by
  rw [local_iff v.terminal hs,cap_visible Fintype.card_pos]

/-- A common auxiliary label is enough precisely when every small
monochromatic group admits a plan. -/
theorem Visible.labels [Fintype A] [Nonempty A] [Nonempty W] (v : M.Visible o)
    {s : Set X} (hs : uniform o s) (n r : ℕ) :
    M.uses s n r ↔ ∃ e : X → Fin r, ∀ i, ∀ t : Finset X, ↑t ⊆ s →
      (∀ x ∈ t, e x = i) → t.card ≤ Fintype.card A ^ n → M.wins ↑t n := by
  rw [uses_iff]
  apply exists_congr
  intro e
  apply forall_congr'
  intro i
  have h : uniform o {x ∈ s | e x = i} := fun x hx y hy => hs x hx.1 y hy.1
  rw [v.test h]
  constructor
  · exact fun ok t sub same => ok t (fun x hx => ⟨sub hx,same x hx⟩)
  · exact fun ok t sub => ok t (fun _ hx => (sub hx).1) (fun _ hx => (sub hx).2)

end System
end Mettapedia.Combinatorics.WitnessRigidity.Contingent
