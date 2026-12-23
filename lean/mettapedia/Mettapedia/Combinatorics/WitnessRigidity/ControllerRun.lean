import Mettapedia.Combinatorics.WitnessRigidity.Controller
import Mettapedia.Combinatorics.WitnessRigidity.ControllerOrbit

/-!
# Restrict a run to one persistent report

The population may be further restricted to a subcell on every step.
An action outside that subcell is then a stutter. Count only the visits
to states whose action belongs to the subcell.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
open _root_.Colex Finset Controller Function
variable {M I C : Type*} [LinearOrder I]
  {s t u v : Finset I} {m : M} {n : ℕ} (f : M → M) (act : M → I)

noncomputable def run (u s : Finset I) (x : M) : ℕ → Finset I
  | 0 => s
  | n+1 => run u (advance u s (act x)) (f x) n

theorem run_add (u s : Finset I) (m : M) (n k : ℕ) :
    run f act u s m (n+k) = run f act u (run f act u s m n) (f^[n] m) k := by
  induction n generalizing m s with
  | zero => simp [run]
  | succ n ih => rw [Nat.succ_add,run,run,iterate_succ_apply,ih]

theorem run_last (u s : Finset I) (m : M) (n : ℕ) :
    run f act u s m (n+1) = advance u (run f act u s m n) (act (f^[n] m)) := by
  rw [run_add,run,run]

theorem run_subset (sub : s ⊆ u) (m : M) (n : ℕ) : run f act u s m n ⊆ u := by
  cases n with
  | zero => exact sub
  | succ n => rw [run_last]; exact advance_subset ..

theorem run_mono (uv : u ⊆ v) (st : s ⊆ t) (m : M) (n : ℕ) :
    run f act u s m n ⊆ run f act v t m n := by
  induction n generalizing s t m with
  | zero => exact st
  | succ n ih =>
    rw [run,run]
    apply ih
    intro i hi
    obtain ⟨iu,x,hx,h⟩ := mem_advance.mp hi
    exact mem_advance.mpr ⟨uv iu,x,st hx,h⟩

theorem run_restrict (uv : u ⊆ v) (st : s ⊆ t)
    (win : run f act v t m n = ∅) : run f act u s m n = ∅ :=
  subset_empty.mp (win ▸ run_mono f act uv st m n)

theorem stays {i : I} (iu : i ∈ u) (mem : i ∈ s)
    (avoids : ∀ j < n, act (f^[j] m) ≠ i) : i ∈ run f act u s m n := by
  induction n with
  | zero => exact mem
  | succ n ih =>
    rw [run_last]
    exact mem_advance.mpr ⟨iu,i,ih (fun j lt => avoids j (by omega)),
      .inl ⟨Ne.symm (avoids n (by omega)),rfl⟩⟩

theorem hit {i : I} (iu : i ∈ u) (mem : i ∈ s) (win : run f act u s m n = ∅) :
    ∃ j < n, act (f^[j] m) = i := by
  by_contra! no
  have present := stays f act iu mem no
  rw [win] at present
  exact notMem_empty _ present

variable [Fintype I]

def within (u : Finset I) (i : I) (_ : Unit) := i ∈ u

theorem within_faces (u : Finset I) : faces (within u) = u.powerset.erase ∅ := by
  ext s
  simp [together,within,Finset.subset_iff,Finset.nonempty_iff_ne_empty]

theorem run_rank (sub : s ⊆ u) (win : run f act u s m n = ∅) :
    rank (faces (within u)) toColex s ≤ visits f (fun m => act m ∈ u) m n := by
  induction n generalizing s m with
  | zero =>
    change s = ∅ at win
    subst s
    have low : levels (faces (within u)) toColex ∅ = ∅ := by
      apply eq_empty_of_forall_notMem
      intro b hb
      let : DecidableEq (Colex (Finset I)) := LinearOrder.toDecidableEq
      obtain ⟨t,ht,rfl⟩ := mem_image.mp (mem_filter.mp hb).1
      have le : toColex t ≤ toColex (∅ : Finset I) := (mem_filter.mp hb).2
      have e : t = ∅ := toColex.injective (le_antisymm le
        (Finset.Colex.toColex_le_toColex_of_subset (empty_subset _)))
      exact (mem_faces.mp ht).1.ne_empty e
    simp [rank,low]
  | succ n ih =>
    rw [run] at win
    rw [visits_cons]
    have prev := ih (advance_subset ..) win
    by_cases inside : act m ∈ u
    · simp only [inside,↓reduceIte]
      by_cases ne : s.Nonempty
      · have hs : s ∈ faces (within u) := mem_faces.mpr ⟨ne,(),fun _ hi => sub hi⟩
        apply rank_succ hs
        intro t ht lt
        obtain ⟨w,_,le,_,h⟩ := delay hs ht lt (act m)
        have incl : w ⊆ advance u s (act m) := by
          intro y hy
          obtain ⟨reach,yu⟩ := reply.mp (h (present.mpr hy))
          exact mem_advance.mpr ⟨yu,reach⟩
        exact (rank_mono _ (le.trans (Finset.Colex.toColex_le_toColex_of_subset incl))).trans prev
      rw [not_nonempty_iff_eq_empty.mp ne] at prev ⊢
      rw [advance_empty] at prev
      exact prev.trans (Nat.le_succ _)
    · rw [outside sub inside] at prev
      exact prev.trans (Nat.le_add_right ..)

theorem full_cost (win : run f act u u m n = ∅) :
    2 ^ u.card - 1 ≤ visits f (fun m => act m ∈ u) m n := by
  have last : ∀ t ∈ faces (within u), toColex t ≤ toColex u := by
    intro t ht
    rw [within_faces] at ht
    exact Finset.Colex.toColex_le_toColex_of_subset (mem_powerset.mp (mem_erase.mp ht).2)
  have pay := run_rank f act Subset.rfl win
  rwa [rank_top toColex.injective last,within_faces,card_erase_of_mem (by simp),card_powerset] at pay

theorem clears_run [DecidableEq C] {g : I → C} {K : Controller M I C}
    (c : C) (ok : clears g K s m n) :
    run (fun y => K.next y c) K.act (fibre g c) s m n = ∅ := by
  induction n generalizing s m with
  | zero => exact clears_zero.mp ok
  | succ n ih => exact ih (clears_succ.mp ok c)

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
