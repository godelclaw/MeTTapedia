import Mettapedia.Combinatorics.WitnessRigidity.PairedTransportRun

/-!
# Two batches of centers whose neighborhoods are small and disjoint
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PairedTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport
open scoped Classical


variable {I X : Type*} [Fintype I] [Fintype X]

def nb (σ : Palette I X) (s : Finset X) :=
  ((univ : Finset I) ×ˢ s).image (fun z => σ z.1 z.2)

omit [Fintype X] in
theorem mem_nb (σ : Palette I X) {s : Finset X} {x : X} (hx : x ∈ s) (i : I) :
    σ i x ∈ nb σ s := mem_image.mpr ⟨(i,x),mem_product.mpr ⟨mem_univ _,hx⟩,rfl⟩

theorem small_batch (σ : Palette I X) {i j : I} (hij : i ≠ j) (b : Finset X)
    {r : ℕ} (hr : 0 < r) (ha : r * b.card + r ≤ Fintype.card X) :
    ∃ s : Finset X, s.card = r ∧ Disjoint s b ∧
      (nb σ s).card ≤ (Fintype.card I - 1) * r + 1 := by
  obtain ⟨s,x,hs,hc,hd⟩ := run ((σ i).trans (σ j).symm) b r hr ha
  refine ⟨s,hs,hd,?_⟩
  let t := (univ.erase i ×ˢ s).image (fun z => σ z.1 z.2)
  have he : nb σ s ⊆ insert (σ j x) t := by
    intro w hw
    obtain ⟨⟨k,y⟩,hz,rfl⟩ := mem_image.mp hw
    obtain ⟨hk,hy⟩ := mem_product.mp hz
    by_cases h : k = i
    · subst k
      rcases hc y hy with hh|hh
      · exact mem_insert_of_mem (mem_image.mpr ⟨(j,_),mem_product.mpr
          ⟨mem_erase.mpr ⟨hij.symm,mem_univ _⟩,hh⟩,(σ j).apply_symm_apply _⟩)
      exact mem_insert.mpr (Or.inl (by rw [← hh]; simp))
    exact mem_insert_of_mem (mem_image.mpr ⟨(k,y),mem_product.mpr ⟨mem_erase.mpr ⟨h,hk⟩,hy⟩,rfl⟩)
  apply (card_le_card he).trans
  apply (card_insert_le _ _).trans
  exact Nat.add_le_add_right (card_image_le.trans (by simp [hs])) _

def skip (σ : Palette I X) (s : Finset X) :=
  ((univ : Finset I) ×ˢ s).image (fun z => (σ z.1).symm z.2)

omit [Fintype X] in
theorem disjoint_nb {σ : Palette I X} {s t : Finset X} (h : Disjoint s (skip σ t)) :
    Disjoint (nb σ s) t := by
  apply disjoint_left.mpr
  intro y hy ht
  obtain ⟨⟨i,x⟩,he,rfl⟩ := mem_image.mp hy
  exact disjoint_left.mp h (mem_product.mp he).2 (mem_image.mpr
    ⟨(i,σ i x),mem_product.mpr ⟨mem_univ _,ht⟩,(σ i).symm_apply_apply x⟩)

theorem batches (σ : Palette I X) {i j : I} (hij : i ≠ j)
    {r l : ℕ} (hr : 0 < r) (hl : (Fintype.card I - 1) * r + 1 ≤ l)
    (ha : r * (Fintype.card I * l) + r ≤ Fintype.card X) (hb : 2*l ≤ Fintype.card X) :
    ∃ a b u v : Finset X, a.card = r ∧ b.card = r ∧ u.card = l ∧ v.card = l ∧
      nb σ a ⊆ u ∧ nb σ b ⊆ v ∧ Disjoint u v := by
  obtain ⟨a,h₁,_,hs⟩ := small_batch σ hij ∅ hr (by simp; omega)
  obtain ⟨u,hu,_,he⟩ := exists_subsuperset_card_eq (subset_univ _) (hs.trans hl)
    (by rw [card_univ]; omega)
  have hn : (skip σ u).card ≤ Fintype.card I * l := card_image_le.trans (by simp [he])
  obtain ⟨b,h₂,hd,ht⟩ := small_batch σ hij (skip σ u) hr
    ((Nat.add_le_add_right (Nat.mul_le_mul_left _ hn) _).trans ha)
  have hsub : nb σ b ⊆ univ \ u := fun x hx => mem_sdiff.mpr
    ⟨mem_univ _,fun h => disjoint_left.mp (disjoint_nb hd) hx h⟩
  obtain ⟨v,hv,hh,he'⟩ := exists_subsuperset_card_eq hsub (ht.trans hl)
    (by rw [card_sdiff_of_subset (subset_univ _),card_univ,he]; omega)
  exact ⟨a,b,u,v,h₁,h₂,he,he',hu,hv,disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hh h')).2 h⟩

end Mettapedia.Combinatorics.WitnessRigidity.PairedTransport
