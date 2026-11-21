import MettapediaFourColor.GeometricMatchedWheel
import MettapediaFourColor.CoreWheelEntry

/-!
# Geometrically recognized matched-wheel clusters have no leaves

The hub meets the complete rim. Every petal meets the hub and its next
rim vertex. Every retained geometric hat meets both endpoints of its
rim edge. Thus the actual induced contracted cluster has no leaf. The
statement is independent of exterior colourings and quotient normalization.
-/
namespace FourColor.MatchedWheelClusterLeaves

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Fin.NatCast Fin.CommRing

noncomputable section

variable {V : Type} {G : SimpleGraph V} (P : MatchedWheelOccurrence.Data G)

theorem no_leaf (long : 3 ≤ P.n + 2)
    (hats : ∀ x ∈ P.hats, ∃ i j, i ≠ j ∧ G.Adj x (P.petal i) ∧
      G.Adj x (P.petal j)) :
    ∀ x ∈ P.cluster, ¬ ∃! y, y ∈ P.cluster ∧ G.Adj x y := by
  intro x member unique
  obtain ⟨y,_,only⟩ := unique
  have same (a b : V) (first : a ∈ P.cluster) (last : b ∈ P.cluster)
      (edgeA : G.Adj x a) (edgeB : G.Adj x b) : a = b :=
    (only a ⟨first,edgeA⟩).trans (only b ⟨last,edgeB⟩).symm
  rcases member with (rfl | ⟨i,rfl⟩) | hat
  · let a : Fin (P.n + 2) := ⟨0,by omega⟩
    let b : Fin (P.n + 2) := ⟨1,by omega⟩
    have equal := same (P.petal a) (P.petal b) (P.petal_mem_cluster a)
      (P.petal_mem_cluster b) ((P.hub_adj _).mpr ⟨a,rfl⟩)
      ((P.hub_adj _).mpr ⟨b,rfl⟩)
    have impossible := congrArg Fin.val (P.petal_injective equal)
    change 0 = 1 at impossible
    omega
  · let j : Fin (P.n + 2) := i + 1
    have next : (cycleGraph (P.n + 2)).Adj i j := by
      rw [cycleGraph_adj]
      right
      dsimp only [j]
      ring
    have equal := same P.hub (P.petal j) P.hub_mem_cluster (P.petal_mem_cluster j)
      ((P.hub_adj _).mpr ⟨i,rfl⟩).symm ((P.rim_adj i j).mpr next)
    exact P.hub_ne_petal j equal
  · obtain ⟨i,j,different,first,last⟩ := hats x hat
    have equal := same (P.petal i) (P.petal j) (P.petal_mem_cluster i)
      (P.petal_mem_cluster j) first last
    exact different (P.petal_injective equal)

variable [Finite V] [G.LocallyFinite]
  (rotation : Data G) (geometry : WheelGeometricDomain.Data rotation)
  {n : ℕ} (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (pairs : Finset (EvenWheelBoundaryReading.Index n))
  (profile : ∀ i : EvenWheelBoundaryReading.Index n,
    G.degree (GeometricWheelIndependentHats.petal rotation d i) =
      if i ∈ pairs ∨ i - 1 ∈ pairs then 5 else 6)
  (even : Even (n + 5)) (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs)

local notation "wheel" => GeometricMatchedWheel.occurrence rotation geometry d degree pairs
  profile even disjoint

include profile in
theorem geometric_hats : ∀ x ∈ (GeometricMatchedWheel.occurrence rotation geometry d degree
    pairs profile even disjoint).hats,
    ∃ i j, i ≠ j ∧ G.Adj x ((wheel).petal i) ∧ G.Adj x ((wheel).petal j) := by
  rintro x ⟨value,⟨outside,hat,same⟩,atX⟩
  obtain ⟨i,_,atHat⟩ := hat
  have actual :
      x = GeometricWheelIndependentHats.hat rotation geometry d degree pairs profile i := by
    rw [same] at atX
    change outside.val = x at atX
    exact atX.symm.trans atHat.symm
  have distinct : i ≠ i + 1 := by
    intro same
    have zero : (1 : EvenWheelBoundaryReading.Index n) = 0 := by
      apply add_left_cancel (a := i)
      simpa only [add_zero] using same.symm
    have value := congrArg Fin.val zero
    simp only [Fin.val_one,Fin.val_zero] at value
    omega
  refine ⟨i,(i + 1 : EvenWheelBoundaryReading.Index n),distinct,?_,?_⟩
  · rw [actual,GeometricMatchedWheel.occurrence_petal]
    exact ((GeometricWheelIndependentHats.petal_hat_iff rotation geometry d degree pairs profile
      i i).mpr (Or.inl rfl)).symm
  · rw [actual,GeometricMatchedWheel.occurrence_petal]
    exact ((GeometricWheelIndependentHats.petal_hat_iff rotation geometry d degree pairs profile
      (i + 1) i).mpr (Or.inr rfl)).symm

include profile in
theorem geometric : ∀ x ∈ (GeometricMatchedWheel.occurrence rotation geometry d degree pairs
    profile even disjoint).cluster, ¬ ∃! y, y ∈ (GeometricMatchedWheel.occurrence rotation geometry
      d degree pairs profile even disjoint).cluster ∧ G.Adj x y :=
  no_leaf wheel (by change 3 ≤ n + 5; omega)
    (geometric_hats rotation geometry d degree pairs profile even disjoint)

end
end FourColor.MatchedWheelClusterLeaves
