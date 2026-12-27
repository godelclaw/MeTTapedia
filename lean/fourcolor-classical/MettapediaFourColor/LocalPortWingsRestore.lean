import MettapediaFourColor.LocalPortWingsPaint

/-!
# Extend on the original vertex set without changing any exterior colour
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
namespace Wings
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}

variable [Finite W] {z : Label → W} (geo : WheelGeometricDomain.Data R)
    (h : Chart R z) (inj : Function.Injective z)
include geo h inj

theorem Chart.restore {q : W → Ink} (ok : Vertex.Proper (chartGraph G z) q)
    (ready : Ready (q ∘ z ∘ rim)) :
    ∃ f : W → Ink, Vertex.Proper G f ∧ ∀ v, ¬support z v → f v = q v := by
  classical
  obtain ⟨m,matchR,proper⟩ := paint ready
  let f := fun v => if t : support z v then m (base t.choose) else q v
  have keep (v) (o : ¬support z v) : f v = q v := dif_neg o
  have read (i : Label) : f (z i) = m i := by
    have split : ∀ i : Label, (∃ c, i = base c) ∨ ∃ j, i = rim j := by decide +kernel
    rcases split i with ⟨c,rfl⟩|⟨j,rfl⟩
    · have t : support z (z (base c)) := ⟨c,rfl⟩
      exact (dif_pos t).trans (congrArg m (inj t.choose_spec))
    exact (keep _ (outside inj j)).trans (matchR j).symm
  have edge {v u : W} (s : support z v) (e : G.Adj v u) : f v ≠ f u := by
    obtain ⟨c,rfl⟩ := s
    obtain ⟨i,rfl⟩ := h.cover geo e
    rw [read,read]
    exact proper c i
  refine ⟨f,?_,keep⟩
  intro v u e
  by_cases a : support z v
  · exact edge a e
  by_cases b : support z u
  · exact (edge b e.symm).symm
  rw [keep _ a,keep _ b]
  exact ok ⟨a,b,e⟩

end Wings
end
end FourColor.Augment.Local.Port.Wheel.Parallel
