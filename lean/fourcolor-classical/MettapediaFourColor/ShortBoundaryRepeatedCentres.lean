import MettapediaFourColor.ShortBoundaryFractionalPieces

/-!
# Weighted neighbourhoods with no exceptional sets
-/
namespace FourColor.ShortBoundary
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Augment.Local.Port.Height.Flood Augment.Local.Straight.Surround
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
attribute [-instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
variable {V : Type} [Fintype V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)

include sphere in
theorem repeated_centres_colourable {n k : ℕ} (pos : 0 < n) (cost : k ≤ 2 * n)
    (a : Fin k → V)
    (all : ∀ x ∈ LargeFaces G,
      n ≤ (Finset.univ.filter fun i => a i = x ∨ G.Adj (a i) x).card) : G.Colorable 4 := by
  let s (i : Fin k) := (LargeFaces G).filter fun x => a i = x ∨ G.Adj (a i) x
  let : DecidableEq V := fun x y => Classical.propDecidable (x = y)
  apply fractional_colourable rotation sphere
  refine ⟨n,k,pos,cost,s,fun i => .inr ⟨a i,fun x m => (Finset.mem_filter.mp m).2⟩,?_⟩
  intro x m
  refine (all x m).trans (Finset.card_le_card ?_)
  intro i mi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨m,(Finset.mem_filter.mp mi).2⟩⟩

include sphere in
theorem double_cover_colourable (a : Fin 4 → V)
    (all : ∀ x ∈ LargeFaces G, ∃ i j, i ≠ j ∧
      (a i = x ∨ G.Adj (a i) x) ∧ (a j = x ∨ G.Adj (a j) x)) : G.Colorable 4 := by
  apply repeated_centres_colourable rotation sphere (n := 2) (by decide) (by decide) a
  intro x m
  obtain ⟨i,j,diff,l,r⟩ := all x m
  exact Finset.one_lt_card.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩,
    j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,r⟩,diff⟩

end
end FourColor.ShortBoundary
