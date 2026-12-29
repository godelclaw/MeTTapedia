import MettapediaFourColor.LocalPortTrailPair

/-!
# The boundary changes of a whole-component switch come in complete pairs
-/
namespace FourColor.Augment.Local.Port.Vertex.Trail
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {k : ℕ} [NeZero k] {z : Fin k → W}

variable {i j l r : Fin k} {b : W → F2} {m : Fin k → F2}

def jumps (m : Fin k → F2) := Finset.univ.filter fun i => m i ≠ m (i+1)

theorem jump_iff : i ∈ jumps m ↔ m i ≠ m (i+1) := by simp [jumps]

def Closed (H : SimpleGraph W) (z : Fin k → W) (b : W → F2) (m : Fin k → F2) :=
  ∀ i, i ∈ jumps m → ∃ j, j ∈ jumps m ∧ Sides H z b i j

theorem closed (disk : PlanarCuts H z) {v : W → F2} (flat : Barrier.respects H b v)
    (read : ∀ i, v (z i) = m i) : Closed H z b m := by
  intro i hit
  have move := jump_iff.mp hit
  have d : b (z i) ≠ b (z (i+1)) := by
    intro eq
    exact move ((read i).symm.trans ((flat (disk.rim i) eq).trans (read _)))
  obtain ⟨j,s⟩ := has_partner disk d
  refine ⟨j,jump_iff.mpr ?_,s⟩
  rw [← read,← read,← (s.turn flat).1,← (s.turn flat).2,read,read]
  exact move.symm

def remove (z : Fin k → W) (m : Fin k → F2) (t : W → F2) :=
  fun i => m i + t (z i)

theorem remove_iff {t : W → F2} (n : l ≠ r) (s : l ∈ jumps m) (u : r ∈ jumps m)
    (tag : ∀ a, t (z a) ≠ 0 ↔ between l r a) (a : Fin k) :
    a ∈ jumps (remove z m t) ↔ a ∈ jumps m ∧ a ≠ l ∧ a ≠ r := by
  have flips := shore_jumps (t := t ∘ z) n tag a
  change t (z a) ≠ t (z (a+1)) ↔ _ at flips
  rw [jump_iff,jump_iff]
  unfold remove
  by_cases h : a = l ∨ a = r
  · have d : m a ≠ m (a+1) := jump_iff.mp (by rcases h with rfl|rfl <;> assumption)
    have eq := (show ∀ x y v w : F2, x ≠ y → v ≠ w → x+v = y+w by decide +kernel)
      _ _ _ _ d (flips.mpr h)
    grind
  have same := Classical.byContradiction (p := t (z a) = t (z (a+1))) fun k => h (flips.mp k)
  rw [same]
  simp only [ne_eq,add_left_inj]
  tauto

theorem erase_pair (disk : Divides H z) (cl : Closed H z b m)
    (s : l ∈ jumps m) (u : r ∈ jumps m) (paths : Sides H z b l r) :
    ∃ t, Barrier.respects H b t ∧ Closed H z b (remove z m t) ∧
      (jumps (remove z m t)).card < (jumps m).card := by
  obtain ⟨t,flat,tag⟩ := paths.divide disk paths.apart
  have e := remove_iff paths.apart s u tag
  refine ⟨t,flat,?_,Finset.card_lt_card ⟨fun i a => ((e i).mp a).1,?_⟩⟩
  · intro i h
    obtain ⟨hit,n,d⟩ := (e i).mp h
    obtain ⟨j,k,link⟩ := cl i hit
    refine ⟨j,(e j).mpr ⟨k,?_,?_⟩,link⟩
    · rintro rfl
      exact d (link.symm.unique disk paths)
    rintro rfl
    exact n (link.symm.unique disk paths.symm)
  intro sub
  exact ((e l).mp (sub s)).2.1 rfl

theorem restore (disk : Divides H z) (cl : Closed H z b m) :
    ∃ t, Barrier.respects H b t ∧ ∀ i, t (z i) = m i := by
  induction count : (jumps m).card using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    by_cases h : (jumps m).Nonempty
    · obtain ⟨l,s⟩ := h
      obtain ⟨r,u,paths⟩ := cl _ s
      obtain ⟨t,flat,smaller,lt⟩ := erase_pair disk cl s u paths
      obtain ⟨v,f,read⟩ := ih _ (lt.trans_eq count) smaller rfl
      refine ⟨fun x => v x+t x,fun _ _ g eq => congrArg₂ (· + ·) (f g eq) (flat g eq),?_⟩
      intro i
      change v (z i) + t (z i) = m i
      rw [read,remove]
      exact (show ∀ x y : F2, x+y+y = x by decide +kernel) _ _
    have same : ∀ i, m i = m (i+1) :=
      fun i => Classical.byContradiction fun e => h ⟨i,jump_iff.mpr e⟩
    exact ⟨fun _ => m 0,fun _ _ _ _ => rfl,around rfl fun i e => e.trans (same i)⟩

end
end FourColor.Augment.Local.Port.Vertex.Trail
