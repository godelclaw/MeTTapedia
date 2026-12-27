import Mettapedia.Combinatorics.WitnessRigidity.JointRankCounts

/-!
# One private continuation needs only one successful state
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MenuSum
open Finset Priced JointRank
open scoped Classical

variable {I X Y P : Type*} [Fintype I] [Preorder P]

/-- Arbitrary state-dependent prices may share a budget poset. -/
def test (R : X → Y → Prop) (p : X → Y → P) (x : X) (z : Y × P) :=
  R x z.1 ∧ p x z.1 ≤ z.2

theorem private_iff (R : X → Y → Prop) (p : X → Y → P) (s : Finset X) :
    Private (test R p) (fun _ _ => (0:ℕ)) s ↔ Private R p s := by
  constructor
  · intro h x hx
    obtain ⟨⟨y,b⟩,⟨ok,le⟩,only⟩ := h x hx
    exact ⟨y,ok,fun u hu pass cost => only u hu ⟨pass,cost.trans le⟩ le_rfl⟩
  intro h x hx
  obtain ⟨y,ok,only⟩ := h x hx
  exact ⟨(y,p x y),⟨ok,le_rfl⟩,fun u hu pass _ => only u hu pass.1 pass.2⟩

theorem threshold (R : X → Y → Prop) (p : X → Y → P) (s : Finset X) :
    freeWidth (test R p) s = width R p s := by
  simp only [freeWidth,width,private_iff]

variable (S : I → X → Y → Prop) (p : X → Y → P)

theorem subadditive (s : Finset X) :
    width (accepts S) p s ≤ ∑ i, width (S i) p s := by
  obtain ⟨d,hd,h,eq⟩ := width_attained (accepts S) p s
  choose y ok only using fun x : ↥d => h x x.property
  unfold accepts at ok
  choose a pick using ok
  have count : d.card = ∑ i, (univ.filter fun x : ↥d => a x = i).card := by
    simpa using card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := a)
      (fun _ _ => mem_univ _)
  rw [← eq,count]
  apply sum_le_sum
  intro i _
  let f := univ.filter fun x : ↥d => a x = i
  have mem (x : ↥d) (hx : x ∈ f) := (mem_filter.mp hx).2
  rw [← card_image_of_injective f (Subtype.val_injective)]
  apply card_le_width (image_subset_iff.mpr (fun x _ => hd x.property))
  intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  refine ⟨y v,by rw [← mem v hv]; exact pick v,?_⟩
  intro w hw pass e
  obtain ⟨u,_,rfl⟩ := mem_image.mp hw
  exact only v u u.property ⟨i,pass⟩ e

end Mettapedia.Combinatorics.WitnessRigidity.MenuSum
