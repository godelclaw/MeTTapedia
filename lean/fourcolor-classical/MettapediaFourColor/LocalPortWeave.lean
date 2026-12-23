import MettapediaFourColor.LocalPortReflect

/-!
# The boundary matching is determined by the exterior

A turn has exactly one return. Its two components occur in reverse
order there. Two distinct pairs cannot interlace because each side
of one cut is constant on both components of the other pair.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {a : Ink}
  {k : ℕ} [NeZero k] {z : Fin k → W} {i j l r : Fin k}

namespace PlanarCuts

def Pair (H : SimpleGraph W) (p : W → Ink) (a : Ink) (z : Fin k → W) (i j : Fin k) :=
  i ≠ j ∧ Separates H p a z i j

omit [NeZero k] in
theorem Pair.symm (e : Pair H p a z i j) : Pair H p a z j i := by
  obtain ⟨ne,t,s,r⟩ := e
  exact ⟨ne.symm,t,s,fun x => (r x).trans or_comm⟩

variable (disk : PlanarCuts H z)
include disk

theorem turns (e : Pair H p a z i j) : Turn (p ∘ z) a i := by
  obtain ⟨ne,t,s,r⟩ := e
  have n := (shore_jumps ne (t := t ∘ z) r i).mpr (.inl rfl)
  exact fun eq => n (s (disk.rim i) eq)

theorem direction (e : Pair H p a z i j) : bit a (p (z i)) ≠ bit a (p (z j)) :=
  fun eq => disk.turns e (eq.trans (disk.facing e.1 e.2).2.symm)

theorem unique (e : Pair H p a z i j) (h : Pair H p a z i l) : j = l := by
  obtain ⟨ne,t,s,r⟩ := h
  have jumps := shore_jumps ne (t := t ∘ z) r
  have diff : t (z i) ≠ t (z (i+1)) := (jumps i).mpr (.inl rfl)
  obtain ⟨u,v⟩ := disk.reflect e.1 e.2 t s
  rw [u,v] at diff
  exact ((jumps j).mp diff.symm).resolve_left e.1.symm

theorem paired (turn : Turn (p ∘ z) a i) : ∃! j, Pair H p a z i j := by
  obtain ⟨j,ne,_,s⟩ := disk.divides p a i turn
  have e : Pair H p a z i j := ⟨ne.symm,s⟩
  exact ⟨j,e,fun _ h => disk.unique h e⟩

theorem noncrossing (e : Pair H p a z i j) (h : Pair H p a z l r)
    (diff : i ≠ l) (other : j ≠ l) : between i j l ↔ between i j r := by
  obtain ⟨ne,t,s,b⟩ := e
  have same := (disk.reflect h.1 h.2 t s).2
  have plain := not_not.mp (mt (shore_jumps ne (t := t ∘ z) b l).mp
    (not_or.mpr ⟨diff.symm,other.symm⟩))
  change t (z l) = t (z (l+1)) at plain
  rw [← b,← b,plain,same]

theorem matching :
    ∃ m : Fin k → Fin k, Function.Involutive m ∧
      (∀ i, m i ≠ i ↔ Turn (p ∘ z) a i) ∧
      ∀ i j, Pair H p a z i j ↔ m i = j ∧ i ≠ j := by
  classical
  have ex (i) : ∃ j, Pair H p a z i j ∨ (i = j ∧ ¬Turn (p ∘ z) a i) := by
    by_cases t : Turn (p ∘ z) a i
    · obtain ⟨j,u,_⟩ := disk.paired t
      exact ⟨j,.inl u⟩
    exact ⟨i,.inr ⟨rfl,t⟩⟩
  choose m hm using ex
  have read (i j) : Pair H p a z i j ↔ m i = j ∧ i ≠ j := by
    rcases hm i with h|⟨eq,n⟩
    · exact ⟨fun e => ⟨disk.unique h e,e.1⟩,fun e => e.1 ▸ h⟩
    exact iff_of_false (fun p => n (disk.turns p)) (fun e => e.2 (eq.trans e.1))
  refine ⟨m,fun i => ?_,fun i => ?_,read⟩
  · rcases hm i with h|⟨eq,_⟩
    · exact ((read _ _).mp h.symm).1
    rw [← eq,← eq]
  rcases hm i with h|⟨eq,n⟩
  · exact iff_of_true h.1.symm (disk.turns h)
  exact iff_of_false (fun f => f eq.symm) n

end PlanarCuts

end
end FourColor.Augment.Local.Port.Dual
