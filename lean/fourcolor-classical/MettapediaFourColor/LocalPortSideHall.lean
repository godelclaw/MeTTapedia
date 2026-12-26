import MettapediaFourColor.LocalPortSideCount

/-!
# Supported choices compose

On these triangles pairwise support is sufficient. The proof
separates the forced slots and double counts the other corners.
It applies Hall's marriage theorem to make the decisions jointly.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Corners
open SimpleGraph Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {U : Type} [Fintype U] [DecidableEq U] {H : SimpleGraph U}
  {x y z : U}

variable {C : Tile H → Finset U}

theorem enough (sp : Sparse H) (fit : Fits C) (ok : Supported C) : Enough C := by
  intro r
  induction r using Finset.strongInductionOn with
  | _ r ih =>
    by_cases h : ∃ t ∈ r, (C t).card = 1
    · obtain ⟨t,ht,one⟩ := h
      have step := ih (r.erase t) (erase_ssubset ht)
      obtain ⟨x,hx⟩ := ok.1 t
      have mem : slot t x ∈ offers C t := mem_image_of_mem _ hx
      have fresh : slot t x ∉ (r.erase t).biUnion (offers C) := by
        intro bad
        obtain ⟨s,hs,inS⟩ := mem_biUnion.mp bad
        exact Finset.disjoint_left.mp (private_slot sp fit ok (mem_erase.mp hs).1 one) inS mem
      have sub : insert (slot t x) ((r.erase t).biUnion (offers C)) ⊆ r.biUnion (offers C) := by
        intro k hk
        rcases mem_insert.mp hk with rfl|a
        · exact mem_biUnion.mpr ⟨t,ht,mem⟩
        obtain ⟨s,hs,b⟩ := mem_biUnion.mp a
        exact mem_biUnion.mpr ⟨s,(mem_erase.mp hs).2,b⟩
      have count := card_le_card sub
      rw [card_insert_of_notMem fresh] at count
      rw [card_erase_of_mem ht] at step
      omega
    apply doubled sp fit
    intro s hs
    have pos := card_pos.mpr (ok.1 s)
    have ne : (C s).card ≠ 1 := fun e => h ⟨s,hs,e⟩
    omega

omit [DecidableEq U] in
theorem choose_joint (sp : Sparse H) (fit : Fits C) (ok : Supported C) :
    ∃ f, Choice C f := by
  classical
  exact (criterion sp fit).mp (enough sp fit ok)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Corners
