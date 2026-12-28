import Mettapedia.Combinatorics.WitnessRigidity.GateBudgetIteration

/-!
# Essential coordinates of a monotone Boolean function
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GateBudget
open Finset InversionBatches SharedNot
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {I : Type*} [Fintype I] {h : (I → Bool) → Bool}

def wire (i : I) (x : I → Bool) := x i
attribute [-instance] Fintype.decidablePiFintype in
def bits (I : Type*) [Fintype I] := univ.image (wire (I := I))

def Sensitive (h : (I → Bool) → Bool) :=
  ∀ i, ∃ x y, h x ≠ h y ∧ ∀ j, j ≠ i → x j = y j

attribute [-instance] Fintype.decidablePiFintype in
theorem seen_bits {x y : I → Bool} : Seen (bits I) x y ↔ x ≤ y := by
  constructor
  · intro h i
    exact h _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  · intro h w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact h i

omit [Fintype I] in
theorem wire_inj : Function.Injective (wire (I := I)) := by
  intro i j he
  have hh := congrFun he (fun k => decide (i = k))
  simpa [wire] using hh

attribute [-instance] Fintype.decidablePiFintype in
theorem Sensitive.essential (hs : Sensitive h) :
    Essential (bits I) h (Fintype.card I) := by
  intro U hu hd
  rw [← card_univ]
  apply card_le_card_of_injOn wire _ wire_inj.injOn
  intro i _
  obtain ⟨x,y,hxy,he⟩ := hs i
  have hw : Varies (wire i) := ⟨fun _ => false,fun _ => true,Bool.false_ne_true⟩
  apply mem_filter.mpr
  refine ⟨?_,hw⟩
  by_contra hn
  apply hxy
  apply hd (x := x) (y := y) _ _ (mem_singleton_self _)
  intro w h
  rcases mem_union.mp (hu h) with h'|h'
  · obtain ⟨j,_,rfl⟩ := mem_image.mp h'
    exact he j (fun he' => hn (he' ▸ h))
  exact not_ne_iff.mp fun he' => constant_iff.mpr h' ⟨x,y,he'⟩

attribute [-instance] Fintype.decidablePiFintype in
def cube (h : (I → Bool) → Bool) (hm : Monotone h) (hs : Sensitive h)
    (hz : h (fun _ => false) = false) (ho : h (fun _ => true) = true) : Full (I → Bool) where
  raw := bits I
  out := h
  width := Fintype.card I
  needed := hs.essential
  varies := ⟨_,_,fun he => Bool.false_ne_true (hz.symm.trans (he.trans ho))⟩
  size := card_image_le.trans_eq card_univ
  lo := fun _ => false
  hi := fun _ => true
  bottom _ := seen_bits.mpr fun _ => Bool.false_le _
  top _ := seen_bits.mpr fun _ => Bool.le_true _
  zero := hz
  one := ho
  mono := fun _ _ he => hm (seen_bits.mp he)

end

end Mettapedia.Combinatorics.WitnessRigidity.GateBudget
