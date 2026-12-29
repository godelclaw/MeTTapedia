import Mettapedia.Combinatorics.WitnessRigidity.ReplicationGrowth

/-!
# The private set of a window fits inside the new addresses
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Replication
open Finset CrossRead CrossMass SkipTrace SkipProgram
open scoped Classical

noncomputable section

variable {I Q : Type*} {M : Machine I Q} {x y : Bits I} {s q : Q}
variable {t u v k b i j : ℕ}

variable [Fintype I] {g : ℕ → ℕ} {a : Fin b} {p : I}

theorem First.probed_before (ht : First M x t) (hg : Cuts g b t)
    (hj : j ≤ b) (hp : p ∈ SkipProgram.read M x M.start (g j)) :
    ∃ c : Fin b, c.val < j ∧ p ∈ (pieces M x b g c).reads x := by
  induction j with
  | zero => simp [hg.zero,SkipProgram.read] at hp
  | succ j ih =>
    rw [ht.prefix hg ⟨j,hj⟩] at hp
    rcases mem_union.mp hp with he|he
    · obtain ⟨c,hc,hp⟩ := ih (by omega) he
      exact ⟨c,Nat.lt_succ_of_lt hc,hp⟩
    · exact ⟨⟨j,hj⟩,Nat.lt_succ_self j,he⟩

theorem First.private_new (ht : First M x t) (hg : Cuts g b t)
    (hp : Private (pieces M x b g) a x p) :
    p ∈ SkipProgram.read M x M.start (g (a.val+1)) \
      SkipProgram.read M x M.start (g a.val) := by
  rw [ht.prefix hg a]
  refine mem_sdiff.mpr ⟨mem_union_right _ hp.1,?_⟩
  intro hi
  obtain ⟨c,hc,he⟩ := ht.probed_before hg a.isLt.le hi
  exact (ne_of_lt hc) (congrArg Fin.val (hp.2 c he))

theorem First.private_cap (ht : First M x t) (hg : Cuts g b t)
    (ha : count M x (g (a.val+1)) ≤ count M x (g a.val) + k)
    (S : Finset I) (hs : ∀ p ∈ S, Private (pieces M x b g) a x p) :
    S.card ≤ k := by
  apply le_trans (card_le_card fun p hp => ht.private_new hg (hs p hp))
  rw [card_sdiff_of_subset (read_mono M x M.start (hg.mono (Nat.le_succ a.val)))]
  exact Nat.sub_le_iff_le_add.mpr (ha.trans_eq (Nat.add_comm _ _))

theorem First.small (ht : First M x t) (hb : Fintype.card I < b*k)
    (a : Fin b) (S : Finset I) (hs : ∀ p ∈ S, Private (pieces M x b (clock M x t k)) a x p) :
    S.card ≤ k :=
  ht.private_cap (clock_cuts M x t hb) (clock_step M x t k a.val) S hs

end

end Mettapedia.Combinatorics.WitnessRigidity.Replication
