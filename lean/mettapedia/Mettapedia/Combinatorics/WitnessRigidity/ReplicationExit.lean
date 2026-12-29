import Mettapedia.Combinatorics.WitnessRigidity.SkipProgramControl

/-!
# Stable observations between two states without recording a duration
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Replication
open Finset CrossRead CrossMass SkipTrace SkipProgram SkipLaw
open scoped Classical

noncomputable section

variable {I Q : Type*} {M : Machine I Q} {x y : Bits I} {s q : Q}
variable {t u v k b i j : ℕ}

def Hits (M : Machine I Q) (x : Bits I) (s q : Q) := ∃ t, run M x s t = q

theorem read_mono (M : Machine I Q) (x : Bits I) (s : Q) (h : u ≤ t) :
    SkipProgram.read M x s u ⊆ SkipProgram.read M x s t := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [split_read]
  exact subset_union_left

variable [Fintype I]

/-- At unreachable endpoints the entire input may be used for a failed check. -/
def untilState (M : Machine I Q) (s q : Q) (x : Bits I) :=
  if h : Hits M x s q then SkipProgram.read M x s (Nat.find h) else univ

theorem until_eq (ht : run M x s t = q) (hl : ∀ u < t, run M x s u ≠ q) :
    untilState M s q x = SkipProgram.read M x s t := by
  have hh : Hits M x s q := ⟨t,ht⟩
  have he : Nat.find hh = t := le_antisymm (Nat.find_min' hh ht)
    (le_of_not_gt fun hu => hl _ hu (Nat.find_spec hh))
  simp only [untilState,dite_eq_left hh,he]

theorem until_fixed (h : Agrees x y (untilState M s q x)) (hx : Hits M x s q) :
    untilState M s q y = untilState M s q x ∧ Hits M y s q := by
  let t := Nat.find hx
  have ht : run M x s t = q := Nat.find_spec hx
  have hl (u) (hu : u < t) : run M x s u ≠ q := Nat.find_min hx hu
  rw [until_eq ht hl] at h ⊢
  obtain ⟨hr,he⟩ := trace_eq h
  have hm (u) (hu : u < t) : run M y s u ≠ q := by
    have hh := trace_eq (s := s) (M := M)
      (show Agrees x y (SkipProgram.read M x s u) from
        fun i hi => h i (read_mono M x s hu.le hi))
    exact hh.2.symm ▸ hl u hu
  exact ⟨(until_eq (he.trans ht) hm).trans hr,⟨t,he.trans ht⟩⟩

theorem stable_until (M : Machine I Q) (s q : Q) : Stable (untilState M s q) := by
  intro x y h
  by_cases hx : Hits M x s q
  · exact (until_fixed h hx).1
  simp only [untilState,dite_eq_right hx] at h
  have he : y = x := funext fun i => h i (mem_univ _)
  rw [he]

def window (M : Machine I Q) (σ : Fin (b+1) → Q) (a : Fin b) : Block I where
  reads := untilState M (σ a.castSucc) (σ a.succ)
  accepts x := σ 0 = M.start ∧ accept M (σ (Fin.last b)) ∧ Hits M x (σ a.castSucc) (σ a.succ)
  fixed := stable_until _ _ _
  pass _ _ h hp := ⟨hp.1,hp.2.1,(until_fixed h hp.2.2).2⟩

theorem reaches {σ : Fin (b+1) → Q} (h : Pass (window M σ) x) (hb : 0 < b)
    (j : Fin (b+1)) : Hits M x M.start (σ j) := by
  induction j using Fin.induction with
  | zero => exact ⟨0,(h ⟨0,hb⟩).1.symm⟩
  | succ a ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := (h a).2.2
    exact ⟨u+v,by rw [split_run,hu,hv]⟩

theorem correct {G : I → I → Prop} (hg : SoundRun G M) (hb : 0 < b)
    (σ : Fin (b+1) → Q) : Correct G (window M σ) := by
  intro x h
  obtain ⟨t,ht⟩ := reaches h hb (Fin.last b)
  exact hg x t (ht.symm ▸ (h ⟨0,hb⟩).2.1)

end

end Mettapedia.Combinatorics.WitnessRigidity.Replication
