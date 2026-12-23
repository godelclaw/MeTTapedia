import Mettapedia.Combinatorics.WitnessRigidity.ContingentVisible

/-!
# A finite bound on the cost of winning

Every intermediate positive deadline occurs on a possible branch of
an optimal strategy. Thus any finite catalogue of the unfinished
populations bounds all finite winning times. Only this catalogue has
to be finite.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.System
open Finset
variable {X A O W I : Type*} {M : System X A O W} {s : Set X} {n : ℕ}

def first (M : System X A O W) (s : Set X) (n : ℕ) :=
  M.wins s (n+1) ∧ ¬ M.wins s n

theorem first.blocks (h : M.first s n) : ¬ M.wins s 0 :=
  fun ok => h.2 (M.extend _ (Nat.zero_le _) ok)

theorem first.unique {k : ℕ} (h : M.first s n) (g : M.first s k) : n = k := by
  rcases lt_trichotomy n k with a | a | a
  · exact (g.2 (M.extend _ a h.1)).elim
  · exact a
  · exact (h.2 (M.extend _ a g.1)).elim

theorem first.child (h : M.first s (n+1)) :
    ∃ a o, (∀ x ∈ s, M.enabled x a) ∧ M.first (M.post s a o) n := by
  obtain ⟨a,ok,next⟩ := ((M.succ ..).mp h.1).resolve_left h.blocks
  have bad : ¬ ∀ o, M.wins (M.post s a o) n :=
    fun all => h.2 ((M.succ ..).mpr (.inr ⟨a,ok,all⟩))
  obtain ⟨o,no⟩ := not_forall.mp bad
  exact ⟨a,o,ok,next o,no⟩

variable {J : Set X → Prop}

theorem first.levels
    (closed : ∀ t, J t → ∀ a o, J (M.post t a o))
    (hs : J s) (h : M.first s n) : ∀ i ≤ n, ∃ t, J t ∧ M.first t i := by
  induction n generalizing s with
  | zero =>
    intro i le
    exact ⟨s,hs,Nat.eq_zero_of_le_zero le ▸ h⟩
  | succ n ih =>
    intro i le
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact ⟨s,hs,h⟩
    obtain ⟨a,o,_,g⟩ := h.child
    exact ih (closed _ hs a o) g i (Nat.le_of_lt_succ lt)

/-- The catalogue may represent populations indirectly or even identify
populations with the same timing. The hypothesis only charges unfinished
populations that can win within a finite deadline. -/
theorem first.bound (closed : ∀ t, J t → ∀ a o, J (M.post t a o))
    (F : Finset I) (view : I → Set X)
    (cover : ∀ t, J t → ∀ k, M.first t k → ∃ i ∈ F, M.first (view i) k)
    (hs : J s) (h : M.first s n) : n+1 ≤ F.card := by
  classical
  have all : ∀ j : Fin (n+1), ∃ i ∈ F, M.first (view i) j.val := by
    intro j
    obtain ⟨t,ht,g⟩ := first.levels closed hs h _ (Nat.le_of_lt_succ j.isLt)
    exact cover _ ht _ g
  choose f hf using all
  have inj : Function.Injective f := by
    intro j k e
    have same := (hf j).2
    rw [e] at same
    exact Fin.ext (same.unique (hf k).2)
  simpa using card_le_card_of_injOn (s := (univ : Finset (Fin (n+1)))) (t := F)
    f (fun j _ => (hf j).1) inj.injOn

theorem cutoff (closed : ∀ t, J t → ∀ a o, J (M.post t a o))
    (F : Finset I) (view : I → Set X)
    (cover : ∀ t, J t → ¬ M.wins t 0 → ∃ i ∈ F, t = view i)
    (hs : J s) (h : M.wins s n) : M.wins s F.card := by
  classical
  induction n with
  | zero => exact M.extend _ (Nat.zero_le _) h
  | succ n ih =>
    by_cases earlier : M.wins s n
    · exact ih earlier
    have fresh : M.first s n := ⟨h,earlier⟩
    refine M.extend _ (first.bound closed F view ?_ hs fresh) h
    intro t ht k g
    obtain ⟨i,hi,rfl⟩ := cover _ ht g.blocks
    exact ⟨i,hi,g⟩

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.System
