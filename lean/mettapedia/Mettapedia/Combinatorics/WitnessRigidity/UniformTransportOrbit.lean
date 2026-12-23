import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportBlock

/-!
# A common nonempty pair of matchings inside two supports
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
open Finset JointTest TreeTransport
open scoped Classical


variable {X Y : Type*}

theorem orbit (s : Finset X) (h : s.Nonempty) (f : X → X) (hs : ∀ x ∈ s, f x ∈ s) :
    ∃ t : Finset X, t.Nonempty ∧ t ⊆ s ∧ t.image f = t := by
  let c := s.powerset.filter fun t => t.Nonempty ∧ t.image f ⊆ t
  have hc : s ∈ c := mem_filter.mpr
    ⟨mem_powerset.mpr Subset.rfl,h,image_subset_iff.mpr hs⟩
  obtain ⟨t,ht,hm⟩ := exists_min_image c card ⟨s,hc⟩
  obtain ⟨hts,hn,hf⟩ := mem_filter.mp ht
  have hk := mem_powerset.mp hts
  have hi : t.image f ∈ c := mem_filter.mpr
    ⟨mem_powerset.mpr (hf.trans hk),hn.image f,image_mono f hf⟩
  exact ⟨t,hn,hk,eq_of_subset_of_card_le hf (hm _ hi)⟩

theorem block_maps (s : Finset X) (h : s.Nonempty) (f : X → Y) (g : Y → X)
    (hs : ∀ x ∈ s, g (f x) ∈ s) {π ρ : X × Y → ℝ}
    (hf : ∀ x ∈ s, 0 < π (x,f x)) (hg : ∀ x ∈ s, 0 < ρ (g (f x),f x)) :
    ∃ B : Block X Y, Within B.a π ∧ Within B.b ρ := by
  obtain ⟨t,ht,hsub,he⟩ := orbit s h (g ∘ f) hs
  let a := t.image fun x => (x,f x)
  let b := t.image fun x => (g (f x),f x)
  have ha : rows a = t := by simp [a,rows,image_image,Function.comp_def]
  have hb : rows b = t := by simpa [b,rows,image_image,Function.comp_def] using he
  have hca : cols a = t.image f := by simp [a,cols,image_image,Function.comp_def]
  have hcb : cols b = t.image f := by simp [b,cols,image_image,Function.comp_def]
  have hc : (t.image f).card = t.card := by
    refine le_antisymm card_image_le ?_
    have ht' : (t.image f).image g = t := by simpa [image_image,Function.comp_def] using he
    exact (congrArg card ht'.symm).le.trans card_image_le
  have hl : Single a := by
    have hh : t.card = a.card := le_antisymm
      ((congrArg card ha.symm).le.trans card_image_le) card_image_le
    exact ⟨by rw [ha,hh],by rw [hca,hc,hh]⟩
  have hr : Single b := by
    have hh : t.card = b.card := le_antisymm
      ((congrArg card hb.symm).le.trans card_image_le) card_image_le
    exact ⟨by rw [hb,hh],by rw [hcb,hc,hh]⟩
  refine ⟨⟨a,b,ht.image _,hl,hr,ha.trans hb.symm,hca.trans hcb.symm⟩,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact hf _ (hsub hx)
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact hg _ (hsub hx)



variable [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ} {π ρ : X × Y → ℝ}

def live (p : X → ℝ) := univ.filter fun x => 0 < p x

theorem next_row (h : Joint p q π) (x : X) (hx : 0 < p x) : ∃ y, 0 < π (x,y) := by
  by_contra! hbad
  rw [← h.row x] at hx
  exact hx.not_ge (sum_nonpos fun y _ => hbad y)

theorem inside (h : Joint p q π) (k : Joint p q ρ) (hx : (live p).Nonempty) :
    ∃ B : Block X Y, Within B.a π ∧ Within B.b ρ := by
  obtain ⟨x,hx'⟩ := hx
  obtain ⟨y,_⟩ := next_row h x (mem_filter.mp hx').2
  let _ : Nonempty X := ⟨x⟩
  let _ : Nonempty Y := ⟨y⟩
  choose! f hf using next_row h
  choose! g hg using next_row k.flip
  have hh (u : X) (hu : u ∈ live p) : 0 < π (u,f u) := hf u (mem_filter.mp hu).2
  have hk (u : X) (hu : u ∈ live p) : 0 < ρ (g (f u),f u) :=
    hg (f u) ((hh _ hu).trans_le (h.le_col _ _))
  refine block_maps (live p) ⟨x,hx'⟩ f g ?_ hh hk
  exact fun u hu => mem_filter.mpr ⟨mem_univ _,(hk _ hu).trans_le (k.le_row _ _)⟩


end Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
