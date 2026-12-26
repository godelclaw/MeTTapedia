import MettapediaFourColor.LocalPortOverlapSites

/-!
# Consecutive neighbours of a pentagon

Read the two ends of the contact at a dart from the cyclic order.
Three consecutive pentagonal neighbours give the overlap repair.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.LowFaces
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Layer.Bend
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

abbrev dualGraph (D : Data G) := Outside D (fun _ => False)

def small (D : Data G) (x : Face D) : Prop :=
  ShortFaces.size D.toRotationSystem x = 5

def lows (D : Data G) : SimpleGraph (Face D) where
  Adj x y := (dualGraph D).Adj x y ∧ small D x ∧ small D y
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def Clear (D : Data G) : Prop :=
  ∀ m : G.Dart, small D (left D m) → small D (outer D m) →
    small D (outer D (advance D m)) → small D (outer D (advance D m.symm)) → False

include sphere g in
theorem ends_read :
    row b 0 = outer D (advance D (dart b.top.mi).symm) ∧
    row b 3 = outer D (advance D (dart b.top.mi)) := by
  rw [read_row]
  constructor
  · have eq := preceding sphere g (dart b.top.lm)
    rw [turn b.top.lm b.top.mi b.top.rm] at eq
    exact eq.symm
  rw [turn b.top.mi b.top.ij b.top.ri]
  exact corner sphere g b.bottom.lm b.top.ij b.bottom.rm b.top.ri

include sphere g in
theorem clear_of_failure (internal : CubicDualInternallySixConnected G)
    (size : 20 ≤ Fintype.card V) (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (no : ¬ TaitColorable G) : Clear D := by
  intro l one two next prev
  obtain ⟨v,x,y,b⟩ := Barrier.octagon g sphere l one two
  have eq : l = dart b.top.mi := SimpleGraph.Dart.ext _ _ (Prod.ext y.symm x.symm)
  obtain ⟨_,s⟩ := all _ _ b.top.mi
  apply no
  apply Layer.Overlap.both_ends sphere g b internal size s
  · rw [(ends_read sphere g b).1,← eq]
    exact le_of_eq prev
  rw [(ends_read sphere g b).2,← eq]
  exact le_of_eq next

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.LowFaces
