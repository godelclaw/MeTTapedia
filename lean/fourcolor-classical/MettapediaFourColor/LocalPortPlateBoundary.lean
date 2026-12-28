import MettapediaFourColor.LocalPortFloodDivide
import MettapediaFourColor.LocalPortPlatePassage

/-!
# Which labels of a patch have to be distinct
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
namespace Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
variable {P : Plate}

variable (P) in
structure Boundary : Prop where
  order : ∀ j, ∃ c, P.Step c (P.rim (j+1)) (P.rim j)
  complete : ∀ c i,
    (∃ d, P.tip c i = P.base d) ∨ (∃ d, P.tip c (P.succ c i) = P.base d) ∨
    ∃ j, P.tip c (P.succ c i) = P.rim j ∧ P.tip c i = P.rim (j+1)
  distinct : ∀ i j, i ≠ j → P.Short (P.base i) (P.base j)
  /-- A longer path is allowed if the putative identification would
  close an induced pentagon whose central spoke cannot fit. -/
  outer : ∀ c j, P.Short (P.base c) (P.rim j) ∨
    P.Passage (P.rim j) (P.base c) ∨ P.Passage (P.base c) (P.rim j)
  directed : ∀ i j, P.Short (P.rim j) (P.rim (i+1)) ∧ j ≠ i+1 ∨
    P.Short (P.rim (j+1)) (P.rim i) ∧ j+1 ≠ i ∨
    P.Passage (P.rim j) (P.rim (i+1)) ∨ P.Passage (P.rim (i+1)) (P.rim j) ∨
    P.Passage (P.rim (j+1)) (P.rim i) ∨ P.Passage (P.rim i) (P.rim (j+1))

instance (P : Plate) (c : P.Cell) (i j : P.Label) : Decidable (P.Bend c i j) := by
  unfold Bend
  infer_instance

instance (P : Plate) (i j : P.Label) : Decidable (P.Short i j) := by
  unfold Short
  infer_instance

instance (P : Plate) (i j : P.Label) : Decidable (P.Passage i j) := by
  unfold Passage StraightAt NextTo
  infer_instance

variable (P) in
def support (z : P.Label → W) (u : W) := ∃ c : P.Cell, z (P.base c) = u

variable (P) in
def chartGraph (G : SimpleGraph W) (z : P.Label → W) : SimpleGraph W where
  Adj v w := ¬P.support z v ∧ ¬P.support z w ∧ G.Adj v w
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

theorem rim_inj : Function.Injective P.rim := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

variable [Finite W] {z : P.Label → W} (geo : WheelGeometricDomain.Data R)
  (h : Chart P R z) (room : P.Boundary)
include geo h room

theorem Chart.centres : Function.Injective (z ∘ P.base) := by
  intro i j eq
  by_contra ne
  exact h.short geo (fun t => ne (Fin.ext (congrArg (fun x : P.Label => x.val) t)))
    (room.distinct i j ne) eq

theorem Chart.outside (j : P.Site) : ¬P.support z (z (P.rim j)) := by
  rintro ⟨c,e⟩
  have n : P.base c ≠ P.rim j := by
    intro t
    have := congrArg Fin.val t
    change c.val = P.n + j.val at this
    omega
  rcases room.outer c j with s|p|p
  · exact h.short geo n s e
  · exact h.passage geo p e.symm
  exact h.passage geo p e

theorem Chart.reverse (i j : P.Site) (a : z (P.rim j) = z (P.rim (i + 1))) :
    z (P.rim (j+1)) ≠ z (P.rim i) := by
  rcases room.directed i j with ⟨u,n⟩|⟨u,n⟩|p|p|p|p
  · exact (h.short geo (rim_inj.ne n) u a).elim
  · exact h.short geo (rim_inj.ne n) u
  · exact (h.passage geo p a).elim
  · exact (h.passage geo p a.symm).elim
  · exact h.passage geo p
  exact (h.passage geo p).symm

end Plate
end
end FourColor.Augment.Local.Port.Wheel.Parallel
