import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadWords

/-!
# Two spread distributions have disjoint representatives
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


variable [NeZero b] {f g : J → Fin b}

variable [Fintype J]

omit [NeZero b] [Fintype J] in
theorem meet_large [Fintype I] (e : I → I) (he : Function.Injective e)
    (ha : Fintype.card I < 2*A.card) (hb : Fintype.card I < 2*B.card) :
    ∃ i ∈ A, e i ∈ B := by
  have hh := card_union_add_card_inter (A.image e) B
  rw [card_image_of_injective _ he] at hh
  have := card_le_univ (A.image e ∪ B)
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < (A.image e ∩ B).card)
  obtain ⟨hy,hb⟩ := mem_inter.mp hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  exact ⟨i,hi,hb⟩

omit [NeZero b] [Fintype J] in
def pair (π : Equiv.Perm (Fin t → Fin b)) (χ : History t b J) : History t b J :=
  fun i x => π (fun j => χ j x) i

omit [NeZero b] [Fintype J] in
theorem pair_inj (π : Equiv.Perm (Fin t → Fin b)) :
    Function.Injective (pair (J := J) π) := by
  intro χ ψ he
  funext i x
  have hh : π (fun j => χ j x) = π (fun j => ψ j x) :=
    funext fun j => congrFun (congrFun he j) x
  exact congrFun (π.injective hh) i

theorem Spread.disjoint {C : Finset K} {Y : K → Finset J}
    (hg : Spread G Z r) (hc : Spread C Y r) (ha : G.Nonempty) (hd : C.Nonempty)
    (hk : ∀ i ∈ G, (Z i).card < 2^t) (hl : ∀ j ∈ C, (Y j).card < 2^t)
    (hb : 2*t ≤ b) (hq : 2*t < q) (hr : (2*b*q)^2 ≤ r) :
    ∃ i ∈ G, ∃ j ∈ C, Disjoint (Z i) (Y j) := by
  obtain ⟨π,hπ⟩ := word_pairing hb
  obtain ⟨χ,hχ,hψ⟩ := meet_large (pair π) (pair_inj π)
    (hg.majority ha hk hq hr) (hc.majority hd hl hq hr)
  obtain ⟨i,hi,hs⟩ := (mem_filter.mp hχ).2
  obtain ⟨j,hj,ht⟩ := (mem_filter.mp hψ).2
  rw [empty_union] at hs ht
  refine ⟨i,hi,j,hj,disjoint_left.mpr ?_⟩
  intro x hx hy
  exact hπ (fun k => χ k x) (mem_visible.mp (hs hx)) (mem_visible.mp (ht hy))

def rate (t : ℕ) := (2*(2*t+1)*(2*t+1))^2

omit [NeZero b] in
theorem Spread.cross {C : Finset K} {Y : K → Finset J}
    (hg : Spread G Z (rate t)) (hc : Spread C Y (rate t))
    (ha : G.Nonempty) (hd : C.Nonempty) (ht : Fintype.card J < 2^t) :
    ∃ i ∈ G, ∃ j ∈ C, Disjoint (Z i) (Y j) := by
  let _ : NeZero (2*t+1) := ⟨by omega⟩
  exact hg.disjoint hc ha hd (fun i _ => (card_le_univ _).trans_lt ht)
    (fun i _ => (card_le_univ _).trans_lt ht) (Nat.le_succ (2*t)) (Nat.lt_succ_self _)
    (le_refl _)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
