import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.Hall.Finite

/-!
# Disjoint triangles and their outgoing edges

In a subcubic graph, two triangles through one vertex must share
an edge. When each edge belongs to at most one triangle, every
triangle has three distinct corners, each with at most one edge
leaving the triangle.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Corners
open SimpleGraph Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {U : Type} [Fintype U] [DecidableEq U] {H : SimpleGraph U}
  {x y z : U}

abbrev Tile (H : SimpleGraph U) := {s : Finset U // H.IsNClique 3 s}

structure Sparse (H : SimpleGraph U) : Prop where
  bound : ∀ i, (H.neighborFinset i).card ≤ 3
  sole : ∀ ⦃i j k l⦄, H.Adj i j → H.Adj i k → H.Adj j k → H.Adj i l → H.Adj j l → k = l

variable {s t : Tile H}

theorem corner (hx : x ∈ s.val) : (s.val.erase x).card = 2 ∧
    s.val.erase x ⊆ H.neighborFinset x := by
  refine ⟨by rw [card_erase_of_mem hx,s.property.card_eq],?_⟩
  intro i hi
  obtain ⟨ne,mem⟩ := mem_erase.mp hi
  exact (mem_neighborFinset _ _ _).mpr (s.property.isClique hx mem ne.symm)

omit [DecidableEq U] in
theorem along (sp : Sparse H) (hx : x ∈ s.val) (hy : y ∈ s.val) (ne : x ≠ y)
    (xz : H.Adj x z) (yz : H.Adj y z) : z ∈ s.val := by
  classical
  have one : ((s.val.erase x).erase y).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hy⟩),(corner hx).1]
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((s.val.erase x).erase y).card by omega)
  simp only [mem_erase] at hw
  obtain ⟨wy,wx,ws⟩ := hw
  exact (sp.sole (s.property.isClique hx hy ne)
    (s.property.isClique hx ws wx.symm) (s.property.isClique hy ws wy.symm) xz yz) ▸ ws

omit [DecidableEq U] in
theorem same_tile (sp : Sparse H) (hs : x ∈ s.val) (ht : x ∈ t.val) : s = t := by
  classical
  have small := card_le_card (union_subset (corner hs).2 (corner ht).2)
  have size := card_union_add_card_inter (s.val.erase x) (t.val.erase x)
  rw [(corner hs).1,(corner ht).1] at size
  have pos : 0 < (s.val.erase x ∩ t.val.erase x).card := by
    have := sp.bound x
    omega
  obtain ⟨y,hy⟩ := card_pos.mp pos
  simp only [mem_inter,mem_erase] at hy
  obtain ⟨⟨ne,ys⟩,_,yt⟩ := hy
  apply Subtype.ext
  apply eq_of_subset_of_card_le _ (s.property.card_eq.trans t.property.card_eq.symm).ge
  intro z hz
  by_cases a : x = z
  · exact a ▸ ht
  by_cases b : y = z
  · exact b ▸ yt
  exact along sp ht yt ne.symm (s.property.isClique hs hz a) (s.property.isClique ys hz b)

omit [DecidableEq U] in
theorem one_exit (sp : Sparse H) (hx : x ∈ s.val) (hy : y ∉ s.val) (hz : z ∉ s.val)
    (a : H.Adj x y) (b : H.Adj x z) : y = z := by
  classical
  by_contra ne
  have sub : insert z (insert y (s.val.erase x)) ⊆ H.neighborFinset x := by
    refine insert_subset ((mem_neighborFinset _ _ _).mpr b) ?_
    exact insert_subset ((mem_neighborFinset _ _ _).mpr a) (corner hx).2
  have bound := (card_le_card sub).trans (sp.bound x)
  rw [card_insert_of_notMem (by simp [hz,Ne.symm ne]),
      card_insert_of_notMem (by simp [hy]),(corner hx).1] at bound
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Corners
