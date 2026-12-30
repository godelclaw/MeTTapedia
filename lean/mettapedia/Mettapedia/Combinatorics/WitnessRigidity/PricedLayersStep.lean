import Mettapedia.Combinatorics.WitnessRigidity.PricedLayersLoad

/-!
# A private layer that consumes a positive amount at every active test
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Priced.Layers
open Finset
open scoped Classical

noncomputable section

variable {W X P B : Type*} [Preorder P] [AddCommMonoid B] [LinearOrder B]
variable [IsOrderedCancelAddMonoid B] [ExistsAddOfLE B]
variable {R : W → X → Prop} {p : W → X → P} {S T U : Finset W}
variable {w v : W → B} {b c a : B}

omit [ExistsAddOfLE B] in
theorem affordable (hw : Positive w S) (h : Light R p S w b) (y : W) (hy : y ∈ S) :
    w y ≤ b := by
  obtain ⟨x,hx,he⟩ := h y hy
  exact le_trans (single_le_sum (f := w) (fun z hz => (hw z (mem_test.mp hz).1).le)
    (mem_test.mpr ⟨hy,hx,le_rfl⟩)) he

omit [ExistsAddOfLE B] [IsOrderedCancelAddMonoid B] in
theorem nonempty (h : Light R p S w b) (hne : S.Nonempty) (ht : Covers R p S T) :
    T.Nonempty := by
  obtain ⟨y,hy⟩ := hne
  obtain ⟨x,hx,_⟩ := h y hy
  obtain ⟨z,hz,_⟩ := ht y hy x hx
  exact ⟨z,hz⟩

theorem residue (hw : Positive w S) (h : Light R p S w b) (hne : S.Nonempty)
    (ht : Covers R p S T) (hd : T ⊆ S) :
    ∃ (U : Finset W) (v : W → B) (a c : B), U ⊂ S ∧ 0 < a ∧ 0 ≤ c ∧
      b = a + c ∧ Positive v U ∧ Light R p U v c ∧
      ∀ y ∈ S, w y = piece T a y + piece U (v y) y := by
  obtain ⟨y,hy,hm⟩ := exists_min_image T w (nonempty h hne ht)
  let a := w y
  have ha := hw y (hd hy)
  obtain ⟨c,hc,hb⟩ := exists_nonneg_add_of_le (affordable hw h y (hd hy))
  have hh (z : W) : ∃ t, 0 ≤ t ∧ (z ∈ S → w z = piece T a z + t) := by
    by_cases hz : z ∈ S
    · have hp : piece T a z ≤ w z := by
        unfold piece
        split
        · exact hm z ‹_›
        exact (hw z hz).le
      obtain ⟨t,ht,he⟩ := exists_nonneg_add_of_le hp
      exact ⟨t,ht,fun _ => he.symm⟩
    exact ⟨0,le_rfl,fun hm' => (hz hm').elim⟩
  choose v hv he using hh
  have hs : Split S T a w v := ⟨fun z hz => he z hz,fun z _ => hv z⟩
  let U := S.filter fun z => 0 < v z
  have hu : U ⊆ S := filter_subset _ _
  have hn : y ∉ U := by
    have hh' : w y = w y + v y := by simpa [piece,hy,a] using he y (hd hy)
    have hz : v y = 0 := add_left_cancel (hh'.symm.trans (add_zero _).symm)
    simp [U,hz]
  refine ⟨U,v,a,c,⟨hu,fun h' => hn (h' (hd hy))⟩,ha,hc,hb.symm,
    fun z hz => (mem_filter.mp hz).2,reduce hs ha.le hu ht hd (hb.symm ▸ h),?_⟩
  intro z hz
  rw [he z hz]
  by_cases hp : 0 < v z
  · simp [piece,U,hz,hp]
  simp [piece,(hv z).antisymm (not_lt.mp hp) |>.symm]

end

end Mettapedia.Combinatorics.WitnessRigidity.Priced.Layers
