import MettapediaFourColor.LocalPortOverlapTrace

/-!
# When many partial colourings can reach exactly the same total colouring
-/
namespace FourColor.Augment.Local.Port.Dual.Overlap
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided GoertzelV24TwoDefectParity
open Height.Flood Moment.Chamber Moment.Chamber.Layer Moment.Chamber.Layer.Batch
open Moment.Chamber.SideBit.Junction
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} {sph : BridgelessSphericalCubicMapData D.toRotationSystem}
  (g : Geometry G) {H K : SimpleGraph (Face D)} {a b c : Face D → F2}

variable {I : Type*} [Nonempty I]
  {J : I → SimpleGraph (Face D)} {p : I → Face D → Ink} {d : I → Ink} {e : Ink}

def Gather (D : Data G) (J : I → SimpleGraph (Face D))
    (x : I → Face D → F2) := ⨅ i, available D (J i) (x i)

include g in
theorem terminal (fits : ∀ i, J i ≤ dual D sph) (x : I → Face D → F2) :
    (∃ c, (∀ i, Batch.Together (J i) (x i) c) ∧ Viable (dual D sph) c) ↔
      ∃ b, EvenParts (Gather D J x ⊓ available D (dual D sph) b) := by
  let f := fun i => Layer.graph (J i) (x i)
  have incl : (⨆ i, f i) ≤ dual D sph := iSup_le fun i _ _ h => fits i h.1
  have join (c) : (∀ i, Batch.Together (J i) (x i) c) ↔ Split (⨆ i, f i) c := by
    constructor
    · intro h l r adj
      obtain ⟨i,t⟩ := SimpleGraph.iSup_adj.mp adj
      exact h i t.1 t.2
    exact fun h i => split_graph.mp (fun _ _ t => h (SimpleGraph.iSup_adj.mpr ⟨i,t⟩))
  have ok (b) : EvenParts (Gather D J x ⊓ available D (dual D sph) b) ↔
      ∃ c, (∀ i, Batch.Together (J i) (x i) c) ∧ Batch.Together (dual D sph) b c := by
    have le : (⨆ i, f i) ⊔ Layer.graph (dual D sph) b ≤ dual D sph :=
      sup_le incl (fun _ _ t => t.1)
    change EvenParts ((⨅ i, free D (f i)) ⊓ free D (Layer.graph (dual D sph) b)) ↔ _
    rw [← union_free,← two_free,← split_iff g le]
    apply exists_congr
    intro c
    rw [join,← split_graph]
    exact ⟨fun h => ⟨fun _ _ u => h (.inl u),fun _ _ u => h (.inr u)⟩,
      fun h _ _ u => u.elim (fun v => h.1 v) (fun v => h.2 v)⟩
  constructor
  · rintro ⟨c,u,v⟩
    obtain ⟨b,t⟩ := viable_iff.mp v
    exact ⟨b,(ok b).mpr ⟨c,u,(split_graph.mp t).symm⟩⟩
  rintro ⟨b,h⟩
  obtain ⟨c,u,v⟩ := (ok b).mp h
  exact ⟨c,u,v.right⟩

include g in
/-- Each opening may choose its own first direction. The second direction
and the entire output field must agree across the family. -/
theorem shared (fits : ∀ i, J i ≤ dual D sph) (start : ∀ i, Vertex.Proper (J i) (p i))
    (nz : ∀ i, d i ≠ 0) (v : e ≠ 0) (ne : ∀ i, d i ≠ e) :
    (∃ q, Vertex.Proper (dual D sph) q ∧
      ∀ i, ∃ t, Round (J i) (p i) t (d i) ∧ Round (J i) t q e) ↔
    ∃ b, EvenParts (Gather D J (fun i => Batch.cut (d i) (p i)) ⊓
      available D (dual D sph) b) := by
  rw [← terminal g fits]
  constructor
  · rintro ⟨q,h,u⟩
    refine ⟨Batch.cut e q,fun i => ?_,cut_viable h v⟩
    obtain ⟨t,a,b⟩ := u i
    exact (Batch.transfer (start i) (nz i) v (ne i)).mpr ⟨t,a,funext b.fixed⟩
  rintro ⟨c,u,vi⟩
  obtain ⟨q,h,r⟩ := (lift_bit v).mp vi
  refine ⟨q,h,fun i => ?_⟩
  obtain ⟨t,a,s⟩ := (Batch.transfer (start i) (nz i) v (ne i)).mp (u i)
  exact ⟨t,a,(Batch.round_iff v).mpr ⟨a.last,fun _ _ l => h (fits i l),
    fun j => (congrFun s j).trans (r j).symm⟩⟩

end
end FourColor.Augment.Local.Port.Dual.Overlap
