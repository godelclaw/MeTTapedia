import Mettapedia.Combinatorics.WitnessRigidity.ControllerPrefix

/-!
# Two populations reading the same word

Suppose one population becomes empty for the first time at the end of
the word. Every surviving bit of a second population is at least as
large as every letter of that word. To see this, fix a cut and consider
the last action above it. Afterwards the first population still has a
high bit, or it covers all the low bits of the second population. That
alternative persists under each lower action.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
open Finset Controller Controller.Clock Function

variable {I M : Type*} [LinearOrder I] [Fintype I] {s t : Finset I} {i a : I}

def covers (i : I) (s t : Finset I) : Prop :=
  (∃ j ∈ t, i < j) ∨ ∀ j ≤ i, j ∈ s → j ∈ t

theorem covers_high (ne : t.Nonempty) (lt : i < a) :
    covers i (advance univ s a) (advance univ t a) := by
  obtain ⟨x,hx⟩ := ne
  rcases lt_trichotomy x a with h|rfl|h
  · exact .inl ⟨a,mem_advance.mpr ⟨mem_univ _,x,hx,.inr (.inl ⟨h,rfl⟩)⟩,lt⟩
  · exact .inr fun j hj _ => mem_advance.mpr
      ⟨mem_univ _,_,hx,.inr (.inr ⟨rfl,hj.trans_lt lt⟩)⟩
  exact .inl ⟨x,mem_advance.mpr ⟨mem_univ _,x,hx,.inl ⟨h.ne',rfl⟩⟩,lt.trans h⟩

theorem covers_low (le : a ≤ i) (h : covers i s t) :
    covers i (advance univ s a) (advance univ t a) := by
  rcases h with ⟨x,hx,lt⟩ | incl
  · exact .inl ⟨x,mem_advance.mpr ⟨mem_univ _,x,hx,.inl ⟨(le.trans_lt lt).ne',rfl⟩⟩,lt⟩
  right
  intro j hj mem
  obtain ⟨_,x,hx,step⟩ := mem_advance.mp mem
  have xi : x ≤ i := by
    rcases step with ⟨_,rfl⟩ | ⟨lt,_⟩ | ⟨rfl,_⟩
    · exact hj
    · exact lt.le.trans le
    exact le
  exact mem_advance.mpr ⟨mem_univ _,x,incl x xi hx,step⟩

variable {f : M → M} {act : M → I} {x y : M} {k : ℕ}

theorem shared_cover
    (same : ∀ j < k, act (f^[j] x) = act (f^[j] y))
    (live : ∀ j < k, (run f act univ t y j).Nonempty)
    (above : ∃ j < k, i < act (f^[j] x)) :
    covers i (run f act univ s x k) (run f act univ t y k) := by
  induction k with
  | zero => simp at above
  | succ k ih =>
    rw [run_last,run_last,same k (by omega)]
    rcases lt_or_ge i (act (f^[k] y)) with high|low
    · exact covers_high (live k (by omega)) high
    apply covers_low low
    refine ih (fun j lt => same j (by omega)) (fun j lt => live j (by omega)) ?_
    obtain ⟨j,lt,hj⟩ := above
    refine ⟨j,lt_of_le_of_ne (by omega) ?_,hj⟩
    rintro rfl
    exact low.not_gt (same j (by omega) ▸ hj)

theorem shared_survivor
    (same : ∀ j < k, act (f^[j] x) = act (f^[j] y))
    (live : ∀ j < k, (run f act univ t y j).Nonempty)
    (done : run f act univ t y k = ∅)
    (survives : i ∈ run f act univ s x k) :
    ∀ j < k, act (f^[j] x) ≤ i := by
  intro j hj
  by_contra! high
  have h := shared_cover (s := s) same live ⟨j,hj,high⟩
  rw [done] at h
  rcases h with ⟨l,hl,_⟩ | incl
  · exact notMem_empty l hl
  exact notMem_empty i (incl i le_rfl survives)

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
