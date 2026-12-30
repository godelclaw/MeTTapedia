import Mettapedia.Combinatorics.WitnessRigidity.PersistentProbeUpgrade

/-!
# A fixed observation for one persistent error
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
open Finset
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {H G W : Finset (Finset I)} {C : Finset I → Finset I} {D N : ℕ}

variable {F : QueryTree I Bool Bool d}


theorem Adaptive.small_nonempty (h : Adaptive H t D F) : (small H t D).Nonempty := by
  obtain ⟨Z,hz,_⟩ := h.avoids (A := ∅) (by simp)
  exact ⟨Z,hz⟩

theorem Adaptive.lower (h : Adaptive H t D F) (hn : H.Nonempty) : 2*t+1 ≤ D := by
  obtain ⟨E,he⟩ := hn
  obtain ⟨Z,hz⟩ := h.small_nonempty
  have := (mem_small.mp hz).2.1
  have := ((mem_small.mp hz).2.2 _ he).trans (card_le_card inter_subset_right)
  omega

theorem Adaptive.no_common (h : Adaptive H t D F) (ht : 0 < t) (S : Finset I) :
    common S (small H t D) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨Z,hz,hd⟩ := h.avoids (A := {i}) (by simpa)
  exact disjoint_left.mp hd (mem_singleton_self i) ((mem_common.mp hi).2 Z hz)

theorem Adaptive.fixed_one (h : Adaptive H 1 D F) :
    ∃ R, Separates H 1 R ∧ R.card ≤ D^2/4 + 1 := by
  rcases H.eq_empty_or_nonempty with he|hn
  · exact ⟨∅,fixed_iff.mpr (fun _ hx => (by simp [he] at hx)),by simp⟩
  have hl := h.lower hn
  have hc := h.no_common (by decide) (vertices H)
  have hv := upgrade (a := 1) (D := D-2) h.small_nonempty (S := vertices H)
    (by simp [hc]) (fun _ hz => (mem_small.mp hz).1) (fun _ hz => (mem_small.mp hz).2.2)
    (fun _ hz => (mem_small.mp hz).2.1.trans (by omega))
  rw [Nat.sub_add_cancel (by omega : 2 ≤ D)] at hv
  obtain ⟨R,hr,hd⟩ := hv
  exact ⟨R,fixed_iff.mpr hr,hd⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
