import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorPack

/-!
# A separate constant digit for repeated incidences at each support size
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {h e v : ℕ}

variable {D E : Finset (Fin r)} {x y : Mask r l}

variable {f : ℕ}


def escape (b h : ℕ) (x : Mask r l) := ∀ i, (x i).val = b^2 + (h-1)

def permits (D : Finset (Fin r)) (b e : ℕ) (x : Mask r l) :=
  x ∈ allowed D b l e ∨ escape b D.card x

theorem escape_exists (r : ℕ) (hl : b^2+b ≤ l) (hd : 1 ≤ h) (hh : h ≤ b) :
    ∃ x : Mask r l, escape b h x :=
  ⟨fun _ => ⟨b^2+(h-1),by omega⟩,fun _ => rfl⟩

theorem escape_free (hd : D.Nonempty) (hx : escape b h x)
    (hy : y ∈ allowed D b l e) (he : e < b) : x ≠ y := by
  rintro rfl
  obtain ⟨i,hi⟩ := hd
  have := mem_box.mp (allowed_small hy he) i hi
  have := hx i
  omega

theorem permits_apart (hx : permits D b e x) (hy : permits E b f y)
    (h : D ⊆ E) (hd : D.card < E.card) (hg : 1 ≤ D.card)
    (he : f ≤ e) (hb : e < b) :
    ∃ j ∈ D, x j ≠ y j := by
  obtain ⟨j,hj⟩ := card_pos.mp hg
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact apart hx hy h hd he
  · refine ⟨j,hj,fun hh => ?_⟩
    have := mem_box.mp (allowed_small hx hb) j hj
    rw [hh,hy] at this
    omega
  · refine ⟨j,hj,fun hh => ?_⟩
    have := mem_box.mp (allowed_small hy (he.trans_lt hb)) j (h hj)
    rw [← hh,hx] at this
    omega
  exact ⟨j,hj,fun hh => by have := hx j; rw [hh,hy] at this; omega⟩

theorem masks (D : Finset (Fin r)) (hb : b = 6*p)
    (hl : b^2+b ≤ l) (hd : 1 ≤ D.card) (hh : D.card ≤ b)
    (hs : Slots b r l t w) :
    ∃ (F : ℕ → Finset (Mask r l × Fin t)) (x : Mask r l),
      Packing D b w b F ∧ escape b D.card x ∧
        ∀ e < b, ∀ z ∈ F e, x ≠ z.1 := by
  obtain ⟨F,hF⟩ := pack D hb (by omega : b^2 < l) hd hs le_rfl
  obtain ⟨x,hx⟩ := escape_exists r hl hd hh
  exact ⟨F,x,hF,hx,fun e he z hz =>
    escape_free (card_pos.mp hd) hx (hF.inside e he z hz) he⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
