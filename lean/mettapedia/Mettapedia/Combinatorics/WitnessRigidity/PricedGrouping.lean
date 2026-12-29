import Mettapedia.Combinatorics.WitnessRigidity.PricedCapacity

/-!
# The isolation threshold when each point can carry several witnesses
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Priced
open Finset CrossRead Isolation LabelCover
open scoped Classical

noncomputable section

variable {W X P Y K : Type*} [Preorder P] {R : W → X → Prop} {p : W → X → P}
variable {s : Finset W} {F : K → Finset Y} {d : Y} {A : Y → Finset W}
variable {allowed : Finset W → Prop} {C : Finset (Finset W)}

variable {b m : ℕ}

theorem grouping_iff :
    (∃ C, BlockCover R p s (fun c => c.card ≤ b) C ∧ C.card ≤ m) ↔
      Small R p s (m*b) := by
  constructor
  · rintro ⟨C,hc,hm⟩
    refine ⟨C.biUnion id,biUnion_subset.mpr (fun c h => (hc.1 c h).1),?_,hc.2⟩
    exact (card_biUnion_le_card_mul C id b (fun c h => (hc.1 c h).2)).trans
      (Nat.mul_le_mul_right _ hm)
  rintro ⟨t,ht,hn,hc⟩
  obtain ⟨F,hF⟩ := Isolation.partition (K := Fin m) (Y := ↥t) (m := b)
    (by rwa [Fintype.card_coe,Fintype.card_fin])
  let D (i : Fin m) := (F i).image Subtype.val
  let C := univ.image D
  refine ⟨C,⟨?_,hc.trans (Covers.of_subset ?_)⟩,card_image_le.trans (by simp)⟩
  · intro c hh
    obtain ⟨i,_,rfl⟩ := mem_image.mp hh
    refine ⟨?_,card_image_le.trans (hF.2 i)⟩
    intro w hw
    obtain ⟨u,_,rfl⟩ := mem_image.mp hw
    exact ht u.property
  · intro w hw
    obtain ⟨i,hi⟩ := hF.1 ⟨w,hw⟩
    exact mem_biUnion.mpr ⟨D i,mem_image_of_mem D (mem_univ i),
      mem_image.mpr ⟨⟨w,hw⟩,hi,rfl⟩⟩

variable [Fintype K] [Fintype Y] [Nonempty K]

theorem bounded_iff :
    UniversalPlacement K Y R p s (fun c => c.card ≤ b) ↔
      ∃ m, Small R p s (m*b) ∧ Fintype.card K * m < Fintype.card Y := by
  rw [placement_iff (by simp)]
  constructor
  · rintro ⟨C,hc,h⟩
    exact ⟨C.card,grouping_iff.mp ⟨C,hc,le_rfl⟩,h⟩
  rintro ⟨m,hs,h⟩
  obtain ⟨C,hc,hm⟩ := grouping_iff.mpr hs
  exact ⟨C,hc,(Nat.mul_le_mul_left _ hm).trans_lt h⟩

theorem uniform_width_iff :
    (∀ d ⊆ s, UniversalPlacement K Y R p d (fun c => c.card ≤ b)) ↔
      ∃ m, width R p s ≤ m*b ∧ Fintype.card K * m < Fintype.card Y := by
  constructor
  · intro h
    obtain ⟨d,hd,hp,he⟩ := width_attained R p s
    obtain ⟨m,⟨c,hc,hm,hcov⟩,hl⟩ := bounded_iff.mp (h d hd)
    exact ⟨m,by have := card_le_card (hp.forced hc hcov); omega,hl⟩
  rintro ⟨m,hw,hl⟩ d hd
  exact bounded_iff.mpr ⟨m,width_spec.mp hw d hd,hl⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Priced
