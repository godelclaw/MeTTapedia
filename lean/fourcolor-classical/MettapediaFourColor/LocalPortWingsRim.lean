import MettapediaFourColor.LocalPortWingsLabels

/-!
# Read the ten exterior sites in the order of the cut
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

def support (z : Label → W) (u : W) := ∃ c : Cell, z (base c) = u

def chartGraph (G : SimpleGraph W) (z : Label → W) : SimpleGraph W where
  Adj v w := ¬support z v ∧ ¬support z w ∧ G.Adj v w
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

theorem order : ∀ j : Site, ∃ c, Step c (rim (j+1)) (rim j) := by decide +kernel

theorem list_all : ∀ c i,
    (∃ d, tip c i = base d) ∨ (∃ d, tip c (succ c i) = base d) ∨
    ∃ j, tip c (succ c i) = rim j ∧ tip c i = rim (j+1) := by decide +kernel

theorem rim_inj : Function.Injective rim := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

variable {z : Label → W}

theorem outside (inj : Function.Injective z) (j : Site) : ¬support z (z (rim j)) := by
  rintro ⟨c,e⟩
  exact (by decide +kernel : ∀ c j, base c ≠ rim j) c j (inj e)

theorem Chart.sides (geo : WheelGeometricDomain.Data R) (h : Chart R z)
    (inj : Function.Injective z) (j : Site) :
    (chartGraph G z).Adj (z (rim j)) (z (rim (j+1))) := by
  obtain ⟨c,t⟩ := order j
  exact ⟨outside inj _,outside inj _,(h.link geo t).symm⟩

theorem Chart.perimeter [Finite W] (geo : WheelGeometricDomain.Data R) (h : Chart R z)
    {v a b : W} (s : support z v) (t : Corner R v a b)
    (fa : ¬support z a) (fb : ¬support z b) :
    ∃ j, b = z (rim j) ∧ a = z (rim (j+1)) := by
  obtain ⟨c,rfl⟩ := s
  obtain ⟨i,rfl,rfl⟩ := h.read geo t
  rcases list_all c i with ⟨d,e⟩|⟨d,e⟩|⟨j,u,w⟩
  · exact (fa ⟨d,congrArg z e.symm⟩).elim
  · exact (fb ⟨d,congrArg z e.symm⟩).elim
  · exact ⟨j,congrArg z u,congrArg z w⟩

end Wings
end
end FourColor.Augment.Local.Port.Wheel.Parallel
