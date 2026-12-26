import MettapediaFourColor.LocalPortBendPeripheral

/-!
# Four edges are already occupied at a boundary flank

The heptagon and its changing neighbour are both off the
boundary. A boundary vertex adjacent to both also sees its two
distinct boundary neighbours. If the exterior degree is at most
four, these are all its neighbours.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}
  {b c : W → F2} {i j : W}

variable {x y k w s t : W} {a : Bool} {d : W → F2} {r : Fin 3 → W}
variable {v : Fin 7 → W} {j' : Fin 3}

theorem four [Fintype W]
    (h : Swap H z a b c x y) (disk : Divides H z)
    (cycle : ∀ i, H.Adj (z i) (z (i + 1))) (near : k ∈ Set.range z)
    (xy : H.Adj x y) (kx : H.Adj k x) (ky : H.Adj k y) :
    4 ≤ H.degree k ∧ (H.degree k ≤ 4 → Spare H z x y k) := by
  classical
  obtain ⟨i,rfl⟩ := near
  let L : Finset W := {x,y,z (i-1),z (i+1)}
  have ex (j) : x ≠ z j := fun e => offX h ⟨_,e.symm⟩
  have ey (j) : y ≠ z j := fun e => offY h ⟨_,e.symm⟩
  have split : z (i-1) ≠ z (i+1) :=
    (boundary_inj h disk).ne ((show ∀ j : Fin 6, j-1 ≠ j+1 by decide) i)
  have size : L.card = 4 := by
    simp [L,Finset.card_insert_of_notMem,ex,ey,split,xy.ne]
  have sub : L ⊆ H.neighborFinset (z i) := by
    intro j mem
    rw [mem_neighborFinset]
    simp only [L,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact kx
    · exact ky
    · simpa only [sub_add_cancel] using (cycle (i-1)).symm
    exact cycle i
  constructor
  · rw [← card_neighborFinset_eq_degree,← size]
    exact Finset.card_le_card sub
  intro small j e jx jy
  rw [← card_neighborFinset_eq_degree,← size] at small
  have mem : j ∈ L := by
    rw [Finset.eq_of_subset_of_card_le sub small,mem_neighborFinset]
    exact e
  simp only [L,Finset.mem_insert,Finset.mem_singleton,jx,jy,false_or] at mem
  exact mem.elim (fun t => ⟨_,t.symm⟩) (fun t => ⟨_,t.symm⟩)


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
