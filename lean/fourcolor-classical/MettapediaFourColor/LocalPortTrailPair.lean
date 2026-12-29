import MettapediaFourColor.LocalPortTrailPaths

/-!
# The colour paths determine a unique noncrossing partner for each change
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

variable {i j l r : Fin k} {b : W → F2}

theorem Sides.apart (t : Sides H z b l r) : l ≠ r := by
  rintro rfl
  exact t.1 (Chamber.Layer.mono t.2.1)

theorem Sides.symm (t : Sides H z b l r) : Sides H z b r l := by
  refine ⟨?_,t.2.2.symm,t.2.1.symm⟩
  rw [← Chamber.Layer.mono t.2.2,← Chamber.Layer.mono t.2.1]
  exact t.1.symm

theorem has_partner (disk : PlanarCuts H z) (d : b (z l) ≠ b (z (l + 1))) :
    ∃ r, Sides H z b l r := by
  let f (x) : Ink := (b x,0)
  have read (x) : bit (ink 1) (f x) = b x :=
    (show ∀ x : F2, bit (ink 1) (x,0) = x by decide +kernel) _
  have t : Turn (f ∘ z) (ink 1) l := by
    simp only [Turn,Function.comp_apply,read]
    exact d
  obtain ⟨r,n,_,a,v,w⟩ := disk.divides _ _ _ t
  exact ⟨r,sides_of_shore disk n.symm d ⟨a,fun _ _ g eq => v g (by rwa [read,read]),w⟩⟩

/-- Every component marker has the same two values, in reverse order,
at the two changes. -/
theorem Sides.turn {u : W → F2} (s : Sides H z b l r) (flat : Barrier.respects H b u) :
    u (z l) = u (z (r+1)) ∧ u (z (l+1)) = u (z r) :=
  ⟨along_bit s.2.1 flat,along_bit s.2.2 flat⟩

theorem Sides.unique (disk : Divides H z) (s : Sides H z b l r) (t : Sides H z b l j) :
    r = j := by
  obtain ⟨u,flat,tag⟩ := t.divide disk t.apart
  obtain ⟨a,c⟩ := s.turn flat
  have flips := shore_jumps (t := u ∘ z) t.apart tag
  have d : u (z r) ≠ u (z (r+1)) := by
    rw [← c,← a]
    exact ((flips l).mpr (.inl rfl)).symm
  exact ((flips r).mp d).resolve_left s.apart.symm

theorem Sides.noncrossing (disk : Divides H z) (s : Sides H z b l r)
    (t : Sides H z b i j) (ne : i ≠ l) (d : i ≠ r) :
    between l r i ↔ between l r j := by
  obtain ⟨u,flat,tag⟩ := s.divide disk s.apart
  have flips := shore_jumps (t := u ∘ z) s.apart tag
  have eq : u (z i) = u (z (i+1)) :=
    Classical.byContradiction fun n => ((flips i).mp n).elim ne d
  rw [← tag,← tag,eq,(t.turn flat).2]

end
end FourColor.Augment.Local.Port.Vertex.Trail
