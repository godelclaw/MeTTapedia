import MettapediaFourColor.LocalPortPushRotate
import MettapediaFourColor.LocalPortTripleGain

/-!
# Directed propagation as a strict improvement on a cubic sphere

Take two complete integrated openings. The assignments on the two
sides of a successful splice are the original assignments. Nothing
is required of the distance between marks or the length of a path.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Push
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {H : SimpleGraph (Face D)} (a : ReadsGraph D H) (g : Geometry G)
  {s : V → F2} {U : Finset V} (state : Narrow G s U)
  {p q : Face D → Ink} {x y u v : Face D}

include sphere a g state

theorem gain (d : Defect H x y p) (e : H.Adj x y)
    (k : Defect H u v q) (f : H.Adj u v) (σ : Ink ≃ Ink)
    (miss : ¬ From H p (σ ∘ q) x u) : ∃ t, Better G s t := by
  obtain ⟨_,ok,_⟩ := (copy_iff d e (relabel k σ) f).mpr (fun h => miss h.1.1)
  exact gain_of_tait g state (a.colour sphere g ok)

theorem rotation_gain (d : Defect H x y p) (σ : Ink ≃ Ink)
    (miss : ¬ From H p (σ ∘ p) x y) : ∃ t, Better G s t :=
  gain_of_tait g state (a.colour sphere g (rotate d σ miss))

/-- If no strict improvement exists, then *every* integrated field at
either opening participates in the directed obstruction, at every
alignment of the names. The tag next to a vertex is its actual colour. -/
theorem obstruction (nogain : ¬ ∃ t, Better G s t)
    (d : Defect H x y p) (e : H.Adj x y)
    (k : Defect H u v q) (f : H.Adj u v) (σ : Ink ≃ Ink) :
    (From H p (σ ∘ q) x u ∧ From H p (σ ∘ q) x v) ∧
    (From H p (σ ∘ q) y u ∧ From H p (σ ∘ q) y v) := by
  apply rectangle d e k f _ σ
  rintro ⟨r,h⟩
  exact nogain (gain_of_tait g state (a.colour sphere g h))

theorem all_marks (singles : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (nogain : ¬ ∃ t, Better G s t) (b c : H.Dart) :
    (∃ p, Defect H b.fst b.snd p) ∧ (∃ q, Defect H c.fst c.snd q) ∧
    ∀ p q, Defect H b.fst b.snd p → Defect H c.fst c.snd q →
      ∀ σ : Ink ≃ Ink, From H p (σ ∘ q) b.fst c.fst :=
  ⟨Triple.entry_at sphere a g singles b,Triple.entry_at sphere a g singles c,
    fun _ _ d k σ => (obstruction sphere a g state nogain d b.adj k c.adj σ).1.1⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Push
