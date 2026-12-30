import Mathlib.Algebra.Group.Fin.Basic
import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorTranslate

/-!
# Sharing translations on every common coordinate
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {P : Finset (Finset I)} {τ : I → Fin r}

variable [NeZero l]


abbrev Mask (r l : ℕ) := Fin r → Fin l

def route (τ : I → Fin r) (S : Finset I) (σ : I → Mask r l) : Mask r l :=
  fun j => if h : ∃ i ∈ S, τ i = j then σ h.choose j
    else if h' : S.Nonempty then σ h'.choose j else 0

theorem route_at (h : Set.InjOn τ S) (hi : i ∈ S) (σ : I → Mask r l) :
    route τ S σ (τ i) = σ i (τ i) := by
  have he : ∃ j ∈ S, τ j = τ i := ⟨i,hi,rfl⟩
  simp only [route,dite_eq_left he]
  rw [h he.choose_spec.1 hi he.choose_spec.2]

theorem route_mem (τ : I → Fin r) (hs : S.Nonempty) (j : Fin r) :
    ∃ i ∈ S, ∀ σ : I → Mask r l, route τ S σ j = σ i j := by
  by_cases h : ∃ i ∈ S, τ i = j
  · exact ⟨_,h.choose_spec.1,fun σ => by simp only [route,dite_eq_left h]⟩
  exact ⟨_,hs.choose_spec,fun σ => by simp only [route,dite_eq_right h,dite_eq_left hs]⟩

theorem route_local (τ : I → Fin r) (hp : ∀ S ∈ P, S.Nonempty) :
    Local P (route (l := l) τ) := by
  intro S hs T _ σ y
  constructor
  · rintro rfl
    ext j : 1
    obtain ⟨i,hi,he⟩ := route_mem (l := l) τ (hp S hs) j
    simp [Pi.add_apply,he,phase,hi]
  intro hd
  ext j : 1
  obtain ⟨i,hi,he⟩ := route_mem (l := l) τ (hp S hs) j
  simp [Pi.add_apply,he,phase,disjoint_left.mp hd hi]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
