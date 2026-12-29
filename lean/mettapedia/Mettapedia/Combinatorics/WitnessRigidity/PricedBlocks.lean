import Mettapedia.Combinatorics.WitnessRigidity.LabelPost
import Mettapedia.Combinatorics.WitnessRigidity.PricedIsolation

/-!
# Covering budget observations with permitted groups of witnesses
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Priced
open Finset CrossRead Isolation LabelCover
open scoped Classical

noncomputable section

variable {W X P Y K : Type*} [Preorder P] {R : W → X → Prop} {p : W → X → P}
variable {s : Finset W} {F : K → Finset Y} {d : Y} {A : Y → Finset W}
variable {allowed : Finset W → Prop} {C : Finset (Finset W)}

def Permitted (s : Finset W) (allowed : Finset W → Prop) (A : Y → Finset W) :=
  ∀ y, A y ⊆ s ∧ allowed (A y)

def BlockCover (R : W → X → Prop) (p : W → X → P) (s : Finset W)
    (allowed : Finset W → Prop) (C : Finset (Finset W)) :=
  (∀ c ∈ C, c ⊆ s ∧ allowed c) ∧ Covers R p s (C.biUnion id)

theorem Reveals.blocks (h : Reveals R p s F d A) (ha : Permitted s allowed A)
    {k : K} (hk : d ∈ F k) :
    BlockCover R p s allowed (((F k).erase d).image A) := by
  constructor
  · intro c hc
    obtain ⟨y,_,rfl⟩ := mem_image.mp hc
    exact ha y
  have he : (((F k).erase d).image A).biUnion id = ((F k).erase d).biUnion A := by
    ext w
    simp [mem_biUnion]
  rw [he]
  exact (reveals_iff (fun y => (ha y).1)).mp h k hk

theorem BlockCover.reveal (h : BlockCover R p s allowed C) (ha : Permitted s allowed A)
    (hu : ∀ k, d ∈ F k → ∀ c ∈ C, ∃ y ∈ F k, y ≠ d ∧ A y = c) :
    Reveals R p s F d A := by
  apply (reveals_iff fun y => (ha y).1).mpr
  intro k hk
  apply h.2.trans
  apply Covers.of_subset
  intro w hw
  obtain ⟨c,hc,he⟩ := mem_biUnion.mp hw
  obtain ⟨y,hy,hne,rfl⟩ := hu k hk c hc
  exact mem_biUnion.mpr ⟨y,mem_erase.mpr ⟨hne,hy⟩,he⟩

theorem BlockCover.suffices [Fintype K] [Fintype Y]
    (h : BlockCover R p s allowed C) (h0 : allowed ∅)
    (hu : Fintype.card K * C.card < Fintype.card Y) (F : K → Finset Y) :
    ∃ (d : Y) (A : Y → Finset W), Permitted s allowed A ∧ Reveals R p s F d A := by
  by_cases hn : C.Nonempty
  · have : Nonempty ↥C := Finset.nonempty_coe_sort.mpr hn
    obtain ⟨f,d,hf⟩ := post_choice (L := ↥C) F (by rwa [Fintype.card_coe])
    have ha : Permitted s allowed (fun y => (f y).val) := fun y => h.1 _ (f y).property
    refine ⟨d,_,ha,h.reveal ha ?_⟩
    intro k hk c hc
    obtain ⟨y,hy,hne,he⟩ := hf k hk ⟨c,hc⟩
    exact ⟨y,hy,hne,congrArg Subtype.val he⟩
  obtain ⟨d⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Y by omega)
  have ha : Permitted s allowed (fun _ : Y => ∅) := fun _ => ⟨empty_subset _,h0⟩
  exact ⟨d,_,ha,h.reveal ha (fun _ _ c hc => (hn ⟨c,hc⟩).elim)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Priced
