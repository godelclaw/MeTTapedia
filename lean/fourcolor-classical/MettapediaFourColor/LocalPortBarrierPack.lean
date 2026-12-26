import MettapediaFourColor.LocalPortBarrierScore

/-!
# A large cut from a matching barrier

A barrier leaving k extra components has a budget of 3k + 2 exits
from the removed region. This leaves an excess of at most two over
three exits per component. Use k = 2 for perfect matchings and k = 3
for an odd region that can use one boundary edge.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {A B C S W : Finset V} {x y z : V} {w : Fin 6 ↪ V} (g : Geometry K)

include g in
theorem barrier_surplus {k : ℕ} (internal : CubicDualInternallySixConnected K)
    (large : 6 ≤ W.card) (width : cost K W ≤ 3 * k + 2)
    {I : Type} [Fintype I] {f : I → Finset V}
    (many : S.card + k ≤ Fintype.card I)
    (all : Finset.univ.biUnion f = (W ∪ S)ᶜ)
    (ne : ∀ i, (f i).Nonempty)
    (sep : ∀ i j, i ≠ j → Apart K (f i) (f j)) :
    ∃ B ⊆ Wᶜ, 3 * Fintype.card V + 9 * k ≤ 2 * cost K B + 3 * W.card + 2 * cost K W := by
  have cap : cost K (W ∪ S)ᶜ ≤ cost K W + 3 * S.card := by
    rw [flip]
    exact (add_le K W S).trans (Nat.add_le_add_left (upper g S) _)
  have small : cost K (Finset.univ.biUnion f) ≤ 3 * Fintype.card I + 2 := by
    rw [all]
    omega
  have out (i : I) : 6 ≤ ((f i)ᶜ).card := by
    have sub : f i ⊆ (W ∪ S)ᶜ := by
      rw [← all]
      exact fun _ h => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩
    have incl : W ⊆ (f i)ᶜ := by
      intro v h
      exact Finset.mem_compl.mpr (fun x =>
        Finset.mem_compl.mp (sub x) (Finset.mem_union_left _ h))
    have := Finset.card_le_card incl
    omega
  obtain ⟨B,h,score⟩ := pack g internal ne out sep small
  rw [all] at h score
  refine ⟨B,h.trans (compl_le_compl Finset.subset_union_left),?_⟩
  rw [Finset.card_compl] at score
  have := Finset.card_union_le W S
  omega

include g in
theorem barrier_bound (internal : CubicDualInternallySixConnected K)
    (large : 6 ≤ W.card) (width : cost K W ≤ 8)
    {I : Type} [Fintype I] {f : I → Finset V}
    (many : S.card + 2 ≤ Fintype.card I)
    (all : Finset.univ.biUnion f = (W ∪ S)ᶜ)
    (ne : ∀ i, (f i).Nonempty)
    (sep : ∀ i j, i ≠ j → Apart K (f i) (f j)) :
    ∃ B ⊆ Wᶜ, 3 * Fintype.card V + 18 ≤ 2 * cost K B + 3 * W.card + 2 * cost K W := by
  exact barrier_surplus (k := 2) g internal large width many all ne sep

include g in
theorem barrier_cut (internal : CubicDualInternallySixConnected K)
    (eight : W.card = 8) (width : cost K W ≤ 8)
    {I : Type} [Fintype I] {f : I → Finset V}
    (many : S.card + 2 ≤ Fintype.card I)
    (all : Finset.univ.biUnion f = (W ∪ S)ᶜ)
    (ne : ∀ i, (f i).Nonempty)
    (sep : ∀ i j, i ≠ j → Apart K (f i) (f j)) :
    ∃ B ⊆ Wᶜ, 3 * Fintype.card V ≤ 2 * cost K B + 22 := by
  obtain ⟨B,h,t⟩ := barrier_bound g internal (by omega : 6 ≤ W.card) width many all ne sep
  exact ⟨B,h,by omega⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
