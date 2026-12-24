import MettapediaFourColor.LocalPortPushGain
import MettapediaFourColor.LocalSlotRotation

/-!
# Reading a directed repair on a cubic rotation

Use the labels of the actual face orbits. Once every dart has
different labels' colours on its two sides, taking their Klein
difference produces a nowhere-zero flow on the original graph.
-/
namespace FourColor.Augment.Local.Slots.Chart
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
open FourColor.Augment.Local.Port.Dual
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} (c : Chart G)
  {m : ℕ} (label : D V → Fin m)

theorem twice (d : D V) : c.flip (c.flip d) = d := by
  apply c.number.injective
  rw [← c.reversal,← c.reversal]
  rfl

def contacts (off : ∀ d, label d ≠ label (c.flip d)) : SimpleGraph (Fin m) where
  Adj i j := ∃ d : D V, label d = i ∧ label (c.flip d) = j
  symm := by
    constructor
    rintro i j ⟨d,rfl,rfl⟩
    exact ⟨c.flip d,rfl,by rw [c.twice]⟩
  loopless := by
    constructor
    rintro i ⟨d,rfl,h⟩
    exact off d h.symm

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (next : ∀ d, label (c.spin (c.flip d)) = label d)
  (off : ∀ d, label d ≠ label (c.flip d))
  (sphere : BridgelessSphericalCubicMapData c.data.toRotationSystem) (g : Geometry G)

include next sphere g in
theorem paint_faces {q : Fin m → Ink} (ok : Port.Vertex.Proper (c.contacts label off) q) :
    TaitColorable G := by
  let p : Face c.data → Ink := fun a => q (label (c.number.symm a.out))
  have read (d : D V) : p (left c.data (c.number d)) = q (label d) := by
    apply congrArg q
    apply c.coherent label next
    rw [Equiv.apply_symm_apply]
    exact Quotient.out_eq _
  apply (exists_taitEdgeColoring_iff_exists_nowhereZeroFlow_of_degree_eq_three
    (fun i => (degree_instance_independent i _ _).trans (g.cubic i))).mpr
  refine ⟨_,graph_boundary g (conservation c.data sphere g p),?_⟩
  rintro ⟨⟨i,j⟩,e⟩
  let u : G.Dart := ⟨(i,j),e⟩
  suffices p (left c.data u) ≠ p (left c.data u.symm) from
    fun eq => this ((ink_zero _ _).mp ((diff_at c.data p u).symm.trans eq))
  obtain ⟨d,h⟩ := c.number.surjective u
  rw [← h,c.reversal,read,read]
  exact ok ⟨d,rfl,rfl⟩

end
end FourColor.Augment.Local.Slots.Chart
