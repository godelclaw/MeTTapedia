import Mettapedia.Combinatorics.WitnessRigidity.ControllerOverlap

/-!
# The cost of reusing a segment

The first occurrence leaves a nonempty population of value Q.
If the second occurrence first clears its population at the end,
the first occurrence can have spent strictly less than low(Q) in
net progress. This bounds the useful part of a return period.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
open Finset Controller Controller.Clock Function

variable {m k P p r n : ℕ} {M : Type*} {f : M → M} {act : M → Fin m}
    {x y : M} {s t : Finset (Fin m)}

theorem shared_drop
    (same : ∀ j < k, act (f^[j] x) = act (f^[j] y))
    (live : ∀ j < k, (run f act univ t y j).Nonempty)
    (done : run f act univ t y k = ∅)
    (ne : (run f act univ s x k).Nonempty) :
    let Q := value (run f act univ s x k)
    value s < Q + low Q := by
  let u := run f act univ s x k
  let a := u.min' ne
  let l := univ.filter (fun i : Fin m => i.val < a.val)
  have bound := shared_survivor same live done (u.min'_mem ne)
  have sub : s ⊆ u ∪ l := by
    intro i hi
    rcases lt_trichotomy i a with h|rfl|h
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact mem_union_left _ (u.min'_mem ne)
    exact mem_union_left _ (stays f act (mem_univ _) hi fun j lt =>
      (lt_of_le_of_lt (bound j lt) h).ne)
  have dis : Disjoint u l :=
    disjoint_left.mpr fun i hi lo => (u.min'_le i hi).not_gt (mem_filter.mp lo).2
  have add : value (u ∪ l) = value u + value l := sum_union dis
  have val : value l + 1 = low (value u) := by
    unfold low
    rw [value_order ne]
    exact value_below a.isLt.le
  change value s < value u + low (value u)
  exact (value_mono sub).trans_lt (by rw [add,← val]; omega)

theorem progress_bound (n : ℕ) :
    value s ≤ value (run f act univ s x n) + n := by
  induction n generalizing s x with
  | zero => simp [run]
  | succ n ih =>
    rw [run]
    have h := ih (s := advance univ s (act x)) (x := f x)
    by_cases ne : s.Nonempty
    · by_cases eq : act x = s.min' ne
      · rw [eq] at h ⊢
        have := value_drop ne
        omega
      have := value_mono (wrong_action ne eq)
      omega
    simp [not_nonempty_iff_eq_empty.mp ne,value]

theorem cut (K : Clock p r (Fin m))
    (enough : p*r < n) (pos : 0 < P) (fits : P ≤ p*r)
    (repeatAt : ∀ i ≥ p*r, K.emit i = K.emit (i-P))
    (live : ∀ i < n, (run K.next K.out univ s K.start i).Nonempty)
    (done : run K.next K.out univ s K.start n = ∅) :
    ∃ Q : ℕ, 0 < Q ∧ Q ≤ P ∧ value s + (P-Q) ≤ n ∧
      value s + (P-Q) < p*r + low Q := by
  let L := p*r
  let state (j : ℕ) := run K.next K.out univ s K.start j
  let Q := value (state (n-P))
  have ne : (state (n-P)).Nonempty := live _ (by omega)
  have profit : Q ≤ P := by
    have e : n = n-P+P := by omega
    rw [e,run_add] at done
    exact steps_needed _ _ done
  have before : value s ≤ Q + (n-P) := progress_bound _
  have paid : value s ≤ value (state (L-P)) + (L-P) := progress_bound _
  refine ⟨Q,value_pos ne,profit,by omega,?_⟩
  have first : state (n-P) = run K.next K.out univ (state (L-P))
      (K.next^[L-P] K.start) (n-L) := by
    unfold state
    rw [← run_add,show L-P+(n-L) = n-P by omega]
  have next : state n = run K.next K.out univ (state L)
      (K.next^[L] K.start) (n-L) := by
    unfold state
    rw [← run_add,show L+(n-L) = n by omega]
  have drop : value (state (L-P)) < Q + low Q := by
    unfold Q
    rw [first] at ne ⊢
    change state n = ∅ at done
    rw [next] at done
    apply shared_drop _ _ done ne
    · intro j lt
      rw [← iterate_add_apply,← iterate_add_apply,show j+(L-P) = j+L-P by omega]
      exact (repeatAt _ (by omega)).symm
    intro j lt
    unfold state
    rw [← run_add]
    exact live _ (by omega)
  omega

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
