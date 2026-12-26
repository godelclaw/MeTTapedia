import MettapediaFourColor.LocalPortSideTiles

/-!
# One resource shared by the two ends of a link

A corner claims itself and its possible neighbour outside the
triangle. Two choices on distinct triangles demand the same
resource exactly when they touch.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Corners
open SimpleGraph Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {U : Type} [Fintype U] [DecidableEq U] {H : SimpleGraph U}
  {x y z : U}

variable {s t : Tile H}

def slot (s : Tile H) (x : U) : Finset U :=
  insert x (H.neighborFinset x \ s.val)

theorem at_slot : z ∈ slot s x ↔ z = x ∨ H.Adj x z ∧ z ∉ s.val := by
  simp only [slot,mem_insert,mem_sdiff,mem_neighborFinset]

theorem linked (sp : Sparse H) (hx : x ∈ s.val) (hy : y ∉ s.val) (a : H.Adj x y) :
    slot s x = {x,y} := by
  ext i
  rw [at_slot,mem_insert,mem_singleton]
  apply or_congr_right
  exact ⟨fun h => one_exit sp hx h.2 hy h.1 a,by rintro rfl; exact ⟨a,hy⟩⟩

theorem size_slot (sp : Sparse H) (hx : x ∈ s.val) : (slot s x).card ≤ 2 := by
  by_cases out : ∃ y, y ∉ s.val ∧ H.Adj x y
  · obtain ⟨y,hy,a⟩ := out
    rw [linked sp hx hy a,card_pair a.ne]
  have sub : slot s x ⊆ {x} := by
    intro i hi
    rcases at_slot.mp hi with rfl|a
    · simp
    exact (out ⟨i,a.2,a.1⟩).elim
  exact (card_le_card sub).trans (by simp)

theorem conflict (sp : Sparse H) (ne : s ≠ t) (hx : x ∈ s.val) (hy : y ∈ t.val) :
    slot s x = slot t y ↔ H.Adj x y := by
  have off : y ∉ s.val := fun h => ne (same_tile sp h hy)
  have miss : x ∉ t.val := fun h => ne (same_tile sp hx h)
  constructor
  · intro eq
    have mem : y ∈ slot s x := eq.symm ▸ (at_slot.mpr (.inl rfl) : y ∈ slot t y)
    exact ((at_slot.mp mem).resolve_left (fun e => off (e.symm ▸ hx))).1
  intro a
  rw [linked sp hx off a,linked sp hy miss a.symm,pair_comm]

def offers (C : Tile H → Finset U) (s : Tile H) := (C s).image (slot s)

def Fits (C : Tile H → Finset U) : Prop := ∀ s, C s ⊆ s.val

def Enough (C : Tile H → Finset U) : Prop :=
  ∀ r : Finset (Tile H), r.card ≤ (r.biUnion (offers C)).card

def Choice (C : Tile H → Finset U) (f : Tile H → U) : Prop :=
  (∀ s, f s ∈ C s) ∧ ∀ s t, s ≠ t → ¬H.Adj (f s) (f t)

theorem criterion (sp : Sparse H) {C : Tile H → Finset U} (fit : Fits C) :
    Enough C ↔ ∃ f, Choice C f := by
  rw [Enough,all_card_le_biUnion_card_iff_existsInjective']
  constructor
  · rintro ⟨g,inj,mem⟩
    choose f hf eq using fun i => mem_image.mp (mem i)
    refine ⟨f,hf,fun s t ne adj => ne (inj ?_)⟩
    rw [← eq,← eq]
    exact (conflict sp ne (fit _ (hf s)) (fit _ (hf t))).mpr adj
  rintro ⟨f,hf,ind⟩
  refine ⟨fun s => slot s (f s),?_,fun i => mem_image_of_mem _ (hf i)⟩
  intro s t eq
  by_contra ne
  exact ind s t ne ((conflict sp ne (fit s (hf s)) (fit t (hf t))).mp eq)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Corners
