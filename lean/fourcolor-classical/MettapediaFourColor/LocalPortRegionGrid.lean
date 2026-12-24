import MettapediaFourColor.LocalPortRegionReach

/-!
# Cancelling odd faces at the intersection of two regions

Give each odd face an address consisting of its old and new regions.
Two odd faces at the same address cancel even if their connecting paths
in the two regions have no common edges. The row sums locate the original
two defects. The column sums decide whether the exchange repairs them.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
variable {N : SimpleGraph V}

def address (D : Data K) (M N : SimpleGraph V) (u : Face D) :=
  (base (seams D M) u, base (seams D N) u)

def grid (D : Data K) (M N : SimpleGraph V) : Finset (Face D × Face D) :=
  Finset.univ.filter fun z =>
    Odd ((oddFaces D).filter (fun u => address D M N u = z)).card

theorem pack (q : Face D × Face D → Ink) :
    (∑ u ∈ oddFaces D, q (address D M N u)) = ∑ z ∈ grid D M N, q z := by
  rw [← Finset.sum_fiberwise (oddFaces D) (address D M N) (fun u => q (address D M N u)),
      grid,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  have const : (∑ u ∈ (oddFaces D).filter (fun u => address D M N u = z),
      q (address D M N u)) = ∑ _ ∈ (oddFaces D).filter
        (fun u => address D M N u = z), q z :=
    Finset.sum_congr rfl fun u h => congrArg q (Finset.mem_filter.mp h).2
  rw [const,Finset.sum_const]
  generalize ((oddFaces D).filter (fun u => address D M N u = z)).card = n
  rcases Nat.even_or_odd n with e|e
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr e)]
    obtain ⟨k,rfl⟩ := e
    simp
  rw [ite_eq_left e]
  obtain ⟨k,rfl⟩ := e
  simp [two_mul]

theorem columns (M : SimpleGraph V) (s : Flat D N p) :
    (∑ f ∈ oddFaces D, p f) = ∑ z ∈ grid D M N, p z.2 := by
  rw [← pack (D := D) (M := M) (N := N) (fun z => p z.2)]
  exact Finset.sum_congr rfl fun u _ => s.constant (to_base _ _)

include sphere g in
theorem rows (N : SimpleGraph V) (t : Partner K M H x y) (s : Flat D M p) :
    (∑ z ∈ grid D M N, p z.1) =
      p (corner D x y t.edge) + p (corner D y x t.edge.symm) := by
  rw [← poles sphere g t s, ← pack (D := D) (M := M) (N := N) (fun z => p z.1)]
  exact Finset.sum_congr rfl fun u _ => (s.constant (to_base _ _)).symm

include sphere g in
theorem parity (M : SimpleGraph V) (n : Local.Full K N) :
    Ready K N ↔ ∀ u, Even ((grid D M N).filter
      (fun z => (seams D N).Reachable u z.2)).card := by
  rw [← clean_iff sphere g n]
  unfold Clean
  apply forall_congr'
  intro u
  rw [tag_sum,columns M (tag_flat u)]
  rw [count_bit,← Finset.sum_const,Finset.sum_filter]
  rfl

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
