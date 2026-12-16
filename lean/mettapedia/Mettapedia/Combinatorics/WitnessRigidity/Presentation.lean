import Mettapedia.Combinatorics.WitnessRigidity.Fibres
import Mettapedia.Combinatorics.WitnessRigidity.Layout

/-!
# A ternary presentation theorem

Orient all nonconstant residuals against a single chosen coordinate.
The two possible signs give the two output wires. Replacing a predictor
by its complement also complements the coordinate. The proof constructs
a presentation of the whole support, including its singleton fibres.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y y x z : Finset ι}
variable {f g h : Finset ι → F} {i j : ι}
variable {s : Finset ι → F} {C : Layout ι}

/-- A local coordinate check for a proposed layout. -/
structure Routes (f : Finset ι → F) (Y : Finset ι) (g s : Finset ι → F)
    (j : ι) (w : Wire ι) : Prop where
  direct : j ∈ Y → w = ⟨.inl (some j),false⟩
  inputs : ∀ k, w.src = .inl (some k) → k ∈ Y
  correct : ∀ y ⊆ Y, ∀ x ∈ cell f Y y,
    bit F j x = w.value y (s x) (-g y - s x)

theorem Routes.assemble (hg : LinearForm g)
    (hc : ∀ y ⊆ Y, (cell f Y y).image s = choices (g y))
    (hw : ∀ j, Routes f Y g s j (C j)) : Presents f Y C g := by
  refine ⟨⟨fun i => (hw i).direct, fun i => (hw i).inputs⟩,hg,?_⟩
  intro y hy
  have eq (x) (hx : x ∈ cell f Y y) : x = C.encode y (s x) (-g y - s x) := by
    have hr : s x ∈ choices (g y) := hc y hy ▸ mem_image_of_mem s hx
    obtain ⟨hu,hv⟩ := mem_choices.mp hr
    exact Layout.eq_encode hu hv (fun j => (hw j).correct _ hy _ hx)
  unfold Layout.fibre
  rw [← hc y hy,image_image]
  ext x
  rw [mem_image]
  constructor
  · intro hx; exact ⟨x,hx,(eq x hx).symm⟩
  · rintro ⟨z,hz,rfl⟩
    change C.encode y (s z) (-g y - s z) ∈ _
    rw [← eq z hz]
    exact hz

theorem Pivot.inactive_route (p : Pivot f Y) (hj : ¬ Varies f Y j)
    (g s : Finset ι → F) : ∃ w, Routes f Y g s j w ∧ ∃ r, w.src = .inl r := by
  by_cases hy : j ∈ Y
  · refine ⟨⟨.inl (some j),false⟩, ⟨fun _ => rfl,?_,?_⟩, some j, rfl⟩
    · intro k e; cases e; exact hy
    intro y _ x hx
    change bit F j x = bit F j y
    rw [← (mem_cell.mp hx).2]
    simp [bit,hy]
  obtain ⟨r,b,hr,hb⟩ := p.fixed_literal hj
  refine ⟨⟨.inl r,b⟩, ⟨fun h => (hy h).elim,?_,?_⟩, r, rfl⟩
  · exact fun k e => hr k (Sum.inl.inj e)
  intro y hy x hx
  change bit F j x = flip b (read r y)
  rw [← hb y hy x hx, flip_twice]

theorem Pivot.route (p : Pivot f Y) (t : Thin f Y) (hi : Varies f Y i) (j : ι) :
    ∃ w, Routes f Y (predict f Y i) (bit F i) j w := by
  by_cases hj : Varies f Y j
  · have hy := p.varies_outside hj
    have assign (b c : Bool)
        (eq : ∀ y ⊆ Y, ∀ x ∈ cell f Y y,
          bit F j x = flip b (if c then -predict f Y i y - bit F i x else bit F i x)) :
        ∃ w, Routes f Y (predict f Y i) (bit F i) j w := by
      refine ⟨⟨.inr c,b⟩,fun h => (hy h).elim,(fun k e => by cases e),?_⟩
      cases c <;> exact eq
    have rel := p.rank_one t (p.centered_bit j) (p.centered_bit i) hj hi
    have di (x y) (hx : x ∈ cell f Y y) (k) :
        deviation f Y k x = bit F k x - predict f Y k y := by
      unfold deviation
      rw [predict_eq (mem_cell.mp hx).2]
    have plus (a b c d : F) (e : a - b = c - d) : a = b + c - d := by
      rw [sub_eq_iff_eq_add.mp e]; ring
    have minus (a b c d : F) (e : a - b = -(c - d)) : a = b - c + d := by
      rw [sub_eq_iff_eq_add.mp e]; ring
    have thr (a : F) : a+a = -a := by revert a; decide
    rcases p.align t hj hi with he|he <;> rcases rel with h|h
    · apply assign false false
      intro y sy x hx
      specialize h x (mem_cell.mp hx).1
      rw [di x y hx, di x y hx, he y sy] at h
      exact sub_left_inj.mp h
    · apply assign false true
      intro y sy x hx
      specialize h x (mem_cell.mp hx).1
      rw [di x y hx, di x y hx, he y sy] at h
      change bit F j x = -predict f Y i y - bit F i x
      rw [minus _ _ _ _ h, ← thr (predict f Y i y)]
      ring
    · apply assign true true
      intro y sy x hx
      specialize h x (mem_cell.mp hx).1
      rw [di x y hx, di x y hx, he y sy] at h
      change bit F j x = 1 - (-predict f Y i y - bit F i x)
      rw [plus _ _ _ _ h]
      have key : ∀ a b : F, 1-a+b-a = 1 - (-a-b) := by decide
      exact key _ _
    · apply assign true false
      intro y sy x hx
      specialize h x (mem_cell.mp hx).1
      rw [di x y hx, di x y hx, he y sy] at h
      change bit F j x = 1 - bit F i x
      rw [minus _ _ _ _ h]
      ring
  · obtain ⟨w, hw,_⟩ := p.inactive_route hj (predict f Y i) (bit F i)
    exact ⟨w,hw⟩

theorem Pivot.choice_image (p : Pivot f Y) (t : Thin f Y) (hi : Varies f Y i)
    (hy : y ⊆ Y) : (cell f Y y).image (bit F i) = choices (predict f Y i y) := by
  apply eq_of_subset_of_card_le
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    by_cases h : predict f Y i y = 2
    · rw [h,choices_two,mem_insert,mem_singleton]
      exact bit_eq_zero_or_one F i x
    have hc := p.cell_formula t hi hy
    simp [miss,h] at hc
    rw [choices_bit h,mem_singleton]
    exact p.predict_single i hy hc hx
  · have inj : Set.InjOn (bit F i) ↑(cell f Y y) :=
      fun _ hx _ hz he => p.fibre_injective t hi hx hz he
    rw [card_image_of_injOn inj, choices_card, p.cell_formula t hi hy]

theorem Pivot.present_active (p : Pivot f Y) (t : Thin f Y) (hi : Varies f Y i) :
    ∃ C, Presents f Y C (predict f Y i) := by
  choose C hC using p.route t hi
  exact ⟨C,Routes.assemble (p.predict_linear i) (fun _ => p.choice_image t hi) hC⟩

/-- At minimum, the layout needs only literals. -/
theorem Pivot.present_min (p : Pivot f Y) (hm : weight f = 2^Y.card) :
    ∃ C, Presents f Y C (fun _ => 0) ∧ ∀ j, ∃ r, (C j).src = .inl r := by
  have hn (j) : ¬ Varies f Y j := by
    intro h
    have := p.residual_bound j
    have := varies_iff.mp h
    omega
  choose C hC using fun j => p.inactive_route (hn j) (fun _ => 0) (fun _ => 0)
  refine ⟨C, Routes.assemble (s := fun _ => 0) ?_ ?_ (fun j => (hC j).1), fun j => (hC j).2⟩
  · exact ⟨0,fun _ => 0,by simp⟩
  · intro y hy
    obtain ⟨x,hx⟩ := p.nonempty hy
    rw [choices_bit (by decide : (0 : F) ≠ 2)]
    ext a
    simp only [mem_image,mem_singleton]
    exact ⟨fun ⟨_,_,e⟩ => e.symm,fun e => ⟨x,hx,e.symm⟩⟩

/-- In a nonminimum thin table every varying coordinate serves as the
extra parameter. No Boolean-value assumption on the table is needed. -/
theorem Pivot.present_thin (p : Pivot f Y) (t : Thin f Y) (hm : 2^Y.card < weight f) :
    ∃ C g, Presents f Y C g ∧
      (∀ y ⊆ Y, (cell f Y y).card = 1 + miss (g y)) ∧ weight f = 2^Y.card + misses Y g := by
  obtain ⟨i,hi⟩ := exists_residual hm
  have hv := varies_iff.mpr hi
  obtain ⟨C,hC⟩ := p.present_active t hv
  exact ⟨C,_,hC,fun _ => p.cell_formula t hv, p.excess t hv⟩

end Mettapedia.Combinatorics.WitnessRigidity
