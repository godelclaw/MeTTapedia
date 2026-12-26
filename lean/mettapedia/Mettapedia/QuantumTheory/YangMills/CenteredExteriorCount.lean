import Mettapedia.QuantumTheory.YangMills.CenteredExteriorHaar

/-!
# Cancellation of scaling powers on a punctured layer

Compare the numbers of free coordinates and kernel normalizations
with their counterparts on the full torus. Internal links are counted
with both incident vertices tested. Each site of the deleted cube
removes one internal gauge variable.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior.Cube

open CenteredConnectors CenteredWords CenteredTileBound
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)
open CellGauge (marked_at child child_inj point_step offset_at tip Fixed Edge)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k R : ℕ} {o : Box (dilate k n)}

private theorem to_cell (r : Box n → Rank) (x : Box n) {w : Site} (hw : w ∈ tile k)
    (hn : w ≠ 0) : ∃ l : Fixed k r, child k n l.val = point k n x w := by
  let S := univ.filter fun i => w i ≠ 0
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hmax⟩ := exists_max_image S (r x) hs
  have hne := (mem_filter.mp hj).2
  have hlast (i) (hi : r x j < r x i) : w i = 0 := by
    by_contra he
    exact hi.not_ge (hmax i (mem_filter.mpr ⟨mem_univ _,he⟩))
  by_cases ha : w j < 0
  · have hm := (marked_at r x hw j).mpr ⟨by omega,hlast⟩
    exact ⟨⟨_,hm⟩,by simp [child,CellGauge.outward,offset_at x hw,ha]⟩
  let v := w - basis j
  have he : v + basis j = w := sub_add_cancel _ _
  have hv (i) : w i = v i + if i = j then 1 else 0 := by
    conv => lhs; rw [← he]
    exact CellGauge.shift v j i
  have hh : v ∈ tile k := by
    refine mem_tile.mpr fun i => ?_
    have := mem_tile.mp hw i
    by_cases h : i = j
    · subst i
      have := hv j
      rw [ite_eq_left rfl] at this
      omega
    · have := hv i
      rw [ite_eq_right h] at this
      omega
  have hjv := hv j
  rw [ite_eq_left rfl] at hjv
  have hjw := mem_tile.mp hw j
  have hm := (marked_at r x hh j).mpr ⟨by omega,fun i hi => by
    have := hv i
    rw [hlast i hi,ite_eq_right (by rintro rfl; exact lt_irrefl _ hi)] at this
    omega⟩
  refine ⟨⟨_,hm⟩,?_⟩
  simp only [child,CellGauge.outward,offset_at x hh,ite_eq_left (by omega : 0 ≤ v j),
    tip,← point_step,he]

private theorem disjoint_anchor (r : Box n → Rank) (l : Fixed k r) (u : Box n) :
    child k n l.val ≠ anchor k n u := by
  intro h
  have hh := (CellGauge.index_iff (a := l)).mpr h
  rw [CellGauge.index_anchor] at hh
  contradiction

theorem full_sites (k : ℕ) (r : Box n → Rank) :
    Fintype.card (Fixed k r) + Fintype.card (Box n) = Fintype.card (Box (dilate k n)) := by
  let f : Fixed k r ⊕ Box n → Box (dilate k n) :=
    Sum.elim (fun l => child k n l.val) (anchor k n)
  have he : Function.Bijective f := by
    constructor
    · rintro (l|u) (l'|u') h
      · exact congrArg Sum.inl (child_inj (a := l) (b := l') h)
      · exact (disjoint_anchor r l u' h).elim
      · exact (disjoint_anchor r l' u h.symm).elim
      · exact congrArg Sum.inr (anchor_inj k n h)
    · intro y
      obtain ⟨⟨x,⟨w,hw⟩⟩,rfl⟩ := (point_bij (n := n) k).surjective y
      by_cases hw0 : w = 0
      · refine ⟨.inr x,?_⟩
        change anchor k n x = point k n x w
        simp [point,hw0,← Pi.zero_def]
      · obtain ⟨l,hl⟩ := to_cell r x hw hw0
        exact ⟨.inl l,hl⟩
  simpa only [Fintype.card_sum] using Fintype.card_congr (Equiv.ofBijective f he)

abbrev Survivors (R : ℕ) {n : Axis → ℕ} (u : Box n) := {x // x ∉ box R u}

def anchored (k R : ℕ) {n : Axis → ℕ} [∀ i, NeZero (n i)] (o : Box (dilate k n))
    (x : Survivors R (parent k n o)) : Survivors R o :=
  ⟨anchor k n x.val,fun h => x.property (by simpa only [parent_anchor] using parent_box o R h)⟩

theorem exterior_sites (k R : ℕ) (o : Box (dilate k n)) :
    Fintype.card (Mobile k R o) + Fintype.card (Survivors R (parent k n o)) =
      Fintype.card (Survivors R o) := by
  let f : Mobile k R o ⊕ Survivors R (parent k n o) → Survivors R o :=
    Sum.elim (fun x => ⟨x.val,x.property.1⟩) (anchored k R o)
  have he : Function.Bijective f := by
    constructor
    · rintro (x|u) (y|v) h
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : Survivors R o => z.val) h))
      · exact (x.property.2 ⟨v.val,v.property,congrArg Subtype.val h⟩).elim
      · exact (y.property.2 ⟨u.val,u.property,congrArg Subtype.val h.symm⟩).elim
      · exact congrArg Sum.inr (Subtype.ext (anchor_inj k n
          (congrArg (fun z : Survivors R o => z.val) h)))
    · intro x
      by_cases h : retained k R o x.val
      · obtain ⟨u,hu,he⟩ := h
        exact ⟨.inr ⟨u,hu⟩,Subtype.ext he.symm⟩
      · exact ⟨.inl ⟨x.val,x.property,h⟩,rfl⟩
  simpa only [Fintype.card_sum] using Fintype.card_congr (Equiv.ofBijective f he)

theorem site_split (R : ℕ) (x : Box n) :
    #(box R x) + Fintype.card (Survivors R x) = Fintype.card (Box n) := by
  have he := Fintype.card_congr (Equiv.sumCompl (fun y => y ∈ box R x))
  rw [Fintype.card_sum] at he
  rw [← Fintype.card_coe (box R x)]
  convert! he using 2

theorem link_split (R : ℕ) (x : Box n) :
    #(internal R x) + #(links R x) = Fintype.card (Edge n) := by
  exact card_compl_add_card (links R x)

theorem internal_ge (R : ℕ) (x : Box n) : #(box R x) ≤ #(internal R x) := by
  let f : Box n → Edge n := fun y => (y,0)
  rw [← card_image_of_injective (box R x) (show Function.Injective f from
    fun _ _ h => congrArg Prod.fst h)]
  refine card_le_card fun l hl => ?_
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hl
  exact mem_internal.mpr (Or.inl hy)

def internalFree (R : ℕ) {n : Axis → ℕ} [∀ i, NeZero (n i)] (x : Box n) :=
  #(internal R x) - #(box R x)

/-- Adding incoming internal free coordinates and the newly
integrated internal links to the exterior section gives the same
dimension as full integration followed by the terminal filling. -/
theorem Attachment.balance (A : Attachment k R o) (r : Box n → Rank) :
    Fintype.card (A.Free r) + internalFree R o + #(internal R (parent k n o)) =
      Fintype.card (CellGauge.Free k r) + internalFree R (parent k n o) := by
  have h₀ := Fintype.card_congr (CellGauge.forest k r).edge
  rw [Fintype.card_sum] at h₀
  have h₁ := full_sites k r
  have h₂ := exterior_sites k R o
  have h₃ := site_split R o
  have h₄ := site_split R (parent k n o)
  have h₅ := link_split R o
  have h₆ := A.count r
  have h₇ := internal_ge R o
  have h₈ := internal_ge R (parent k n o)
  unfold internalFree
  omega

/-- Free coordinates minus normalized output kernels, corrected by
the change of the internal dimension. The last two terms on the left
telescope along successive projections of the removed cube. -/
theorem Attachment.power (A : Attachment k R o) (r : Box n → Rank) :
    (Fintype.card (A.Free r) : ℤ) - #(links R (parent k n o)) +
      internalFree R o - internalFree R (parent k n o) =
      (Fintype.card (CellGauge.Free k r) : ℤ) - Fintype.card (Edge n) := by
  have := A.balance r
  have := link_split R (parent k n o)
  omega

theorem Size.attachment {D : ℕ} (h : Size k R D n) (o : Box (dilate k n)) :
    Nonempty (Attachment k R o) := by
  apply Cube.attachment
  intro i
  refine lt_of_le_of_lt ?_ (h.1 i)
  have he : liftSize k R ≤ wide k R D := by
    unfold wide liftSize PuncturedGauge.reach
    gcongr
    omega
  unfold PuncturedGauge.radius
  omega

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior.Cube
