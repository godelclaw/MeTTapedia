import Mettapedia.Combinatorics.WitnessRigidity.AliasGrowthHalves

/-!
# A residual of a graph predicate determines the inspected output sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
open Finset CrossRead ResidualMemory SkipProgram
open scoped Classical

noncomputable section

variable {I J Q : Type*} [Fintype J] {k : ℕ} {x y z : Bits I}
variable {c : Bits I → Bits J} {U V : Finset J} {p q r : Bits J}

variable {M : Machine (I ⊕ J) Q} {t s : ℕ} {j : J}
variable {f : Test (I ⊕ J)}

def word (c : Bits I → Bits J) (x : Bits I) : Bits (I ⊕ J) :=
  Sum.elim x (c x)

def graph (c : Bits I → Bits J) : Test (I ⊕ J) :=
  fun w => w ∘ Sum.inr = c (w ∘ Sum.inl)

omit [Fintype J] in
theorem exact_word (c : Bits I → Bits J) (x : Bits I) : graph c (word c x) := rfl

def changeBit (w : Bits I) (i : I) (d : Bool) : Bits I := Function.update w i d

theorem change_other {i j : I} (h : i ≠ j) (d : Bool) (x : Bits I) : changeBit x j d i = x i :=
  Function.update_of_ne h _ _

omit [Fintype J] in
theorem flip (c : Bits I → Bits J) (x : Bits I) (j : J) :
    ¬graph c (changeBit (word c x) (Sum.inr j) (!c x j)) := by
  intro h
  have he : changeBit (word c x) (Sum.inr j) (!c x j) ∘ Sum.inl = x := by
    funext i
    rw [Function.comp_apply,change_other (by simp)]
    rfl
  unfold graph at h
  rw [he] at h
  have hh := congrFun h j
  simp [changeBit] at hh

def used (M : Machine (I ⊕ J) Q) (w : Bits (I ⊕ J)) (t : ℕ) :=
  univ.filter fun j => Sum.inr j ∈ seen M w t

theorem used_iff {w : Bits (I ⊕ J)} : j ∈ used M w t ↔ Sum.inr j ∈ seen M w t :=
  by simp [used]

theorem untouched (h : Wins M = graph c) :
    j ∉ used M (word c x) t ↔ Essential (after M (word c x) t) (Sum.inr j) := by
  rw [used_iff]
  refine ⟨fun hn => ⟨!c x j,?_⟩,absent⟩
  intro eq
  have hw : after M (word c x) t (word c x) := (ResidualMemory.same ..).mpr (h.symm ▸ exact_word c x)
  rw [← eq] at hw
  change Wins M (pin M (word c x) t (changeBit (word c x) (Sum.inr j) (!c x j))) at hw
  rw [h] at hw
  have he : pin M (word c x) t (changeBit (word c x) (Sum.inr j) (!c x j)) =
      changeBit (word c x) (Sum.inr j) (!c x j) := by
    funext i
    by_cases e : i = Sum.inr j
    · subst i; simp [pin,hn]
    simp only [pin,change_other e,ite_self]
  rw [he] at hw
  exact flip _ _ _ hw

theorem covers (h : Wins M = graph c) (x : Bits I) :
    ∃ t, used M (word c x) t = univ := by
  have hh : Wins M (word c x) := h.symm ▸ exact_word c x
  obtain ⟨t,ht⟩ := hh
  refine ⟨t,eq_univ_of_forall fun j => ?_⟩
  by_contra hn
  obtain ⟨d,hd⟩ := (untouched h).mp hn
  have hf := terminal ht
  exact hd (funext fun _ => propext ⟨hf _ _,hf _ _⟩)

theorem support_eq (h : Wins M = graph c)
    (he : after M (word c x) t = after M (word c y) s) :
    used M (word c x) t = used M (word c y) s := by
  ext j
  apply not_iff_not.mp
  rw [untouched h,untouched h,he]

theorem cross (h : Wins M = graph c) (hc : Middle c k)
    (he : after M (word c x) t = after M (word c y) s) :
    positions (c x) (c y) ⊆ used M (word c x) t ∨
    positions (c x) (c y) ⊆ (used M (word c x) t)ᶜ := by
  let w := pin M (word c x) t (word c y)
  have hw : graph c w := by
    rw [← h]
    change after M (word c x) t (word c y)
    rw [he,ResidualMemory.same,h]
    exact exact_word c y
  apply hc.split (z := w ∘ Sum.inl)
  · intro j hj
    rw [← show w ∘ Sum.inr = _ from hw]
    exact ite_eq_left (used_iff.mp hj)
  · intro j hj
    rw [← show w ∘ Sum.inr = _ from hw]
    exact ite_eq_right (mt used_iff.mpr hj)

end

end Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
