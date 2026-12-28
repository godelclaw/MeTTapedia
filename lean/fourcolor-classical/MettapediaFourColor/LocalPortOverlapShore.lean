import MettapediaFourColor.LocalPortOverlapShared

/-!
# Every odd shore has an available exit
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

open Moment.Phase

variable {F L : SimpleGraph V} {x y : V}

def Sealed (F : SimpleGraph V) (S : Finset V) :=
  ∀ ⦃i j⦄, F.Adj i j → i ∈ S → j ∈ S

omit [Fintype V] [DecidableEq V] in
theorem Sealed.path {S : Finset V} (h : Sealed F S) (p : F.Reachable x y)
    (u : x ∈ S) : y ∈ S := by
  rw [reachable_iff_reflTransGen] at p
  induction p with
  | refl => exact u
  | tail _ e ih => exact h e ih

def part (F : SimpleGraph V) (x : V) := Finset.univ.filter (F.Reachable x)

theorem member : x ∈ part F y ↔ F.Reachable y x := by simp [part]

theorem sealed_part (F : SimpleGraph V) (x : V) : Sealed F (part F x) :=
  fun _ _ e h => member.mpr ((member.mp h).trans e.reachable)

theorem sealed_count {S : Finset V} (ok : EvenParts F) (h : Sealed F S) :
    Even S.card := by
  rw [Moment.Phase.Region.count_bit,← Finset.sum_const,
    ← Finset.sum_fiberwise S (Moment.Phase.base F) (fun _ => ((0,1) : Ink))]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hit : (S.filter fun j => Moment.Phase.base F j = i).Nonempty
  · obtain ⟨j,u⟩ := hit
    obtain ⟨hj,eq⟩ := Finset.mem_filter.mp u
    have same : (S.filter fun l => Moment.Phase.base F l = i) = part F j := by
      ext l
      rw [Finset.mem_filter,member]
      constructor
      · rintro ⟨_,e⟩
        exact (to_base F j).trans (by rw [eq,← e]; exact (to_base F l).symm)
      intro e
      exact ⟨h.path e hj,(same_base e).symm.trans eq⟩
    rw [same,Finset.sum_const]
    exact (Moment.Phase.Region.count_bit _).mp (ok j)
  rw [Finset.not_nonempty_iff_eq_empty.mp hit,Finset.sum_empty]

theorem shore : EvenParts F ↔ ∀ S, Sealed F S → Even S.card :=
  ⟨fun h _ s => sealed_count h s,fun h x => h _ (sealed_part F x)⟩

theorem enlarge (h : EvenParts F) (sub : F ≤ L) : EvenParts L :=
  shore.mpr fun _ s => sealed_count h (fun _ _ e => s (sub e))

end
end FourColor.Augment.Local.Port.Dual.Overlap
