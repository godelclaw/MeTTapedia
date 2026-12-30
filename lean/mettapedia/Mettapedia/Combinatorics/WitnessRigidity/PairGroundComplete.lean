import Mettapedia.Combinatorics.WitnessRigidity.PairGroundWindow

/-!
# A near-extremal family contains every subset of its core of the prescribed size
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {e : ℕ}

theorem Window.refine (h : Window G C t D e) (hs : Stable t b D e) :
    ∃ R, Dense G C t b D R ∧ (absent G C t R).card < b := by
  obtain ⟨R,hr,hu,hc⟩ := h.select hs.dp (h.density hs.toLarge)
  have he := costly_le G C 1
  rw [mul_one] at he
  have hh := he.trans ((h.misses_le hs.le).trans (Nat.mul_le_mul_left _ (h.small_loss hs)))
  refine ⟨R,⟨hr,hu,hc.trans ?_⟩,lt_of_le_of_lt hc ?_⟩
  · apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (h.few hs.toScale))).trans
    unfold error
    exact le_of_eq (by ring)
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)).trans_lt
  rw [show 2*norm t*(charge t*e)*factor t = expense t*e by unfold expense; ring]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : e ≤ 1+t*cost t+e))
    (hs.limit (by unfold strength; omega))

theorem reverse_replace (hx : x ∈ T) (hy : y ∉ T) :
    replace (replace T x y) y x = T := by
  simp [replace,hy,hx]

theorem missing_star (ht : T ⊆ R) (hc : T.card = t) (hx : x ∈ T) (hn : T ∉ G) :
    R.card-t ≤ (absent G C t R).card := by
  rw [show R.card-t = (R \ T).card by rw [card_sdiff_of_subset ht,hc]]
  apply card_le_card_of_injOn (replace T x)
  · intro y hy
    obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hy
      ((erase_subset _ _).trans ht),(replace_size hx hy').trans hc⟩,?_⟩
    intro hh
    obtain ⟨_,hf,he⟩ := mem_cluster.mp hh
    have hu : x ∈ C (replace T x y) := by
      have hh : x ∈ region C (replace T x y) := he.symm ▸ ht hx
      exact (mem_union.mp hh).resolve_left (by simp [replace,show x ≠ y by
        rintro rfl; contradiction])
    have hv := full_link hf (show y ∈ replace T x y from mem_insert_self ..) hu
    exact hn (reverse_replace hx hy' ▸ hv)
  intro y hy z _ he
  have hu : y ∈ replace T x z := he ▸ (show y ∈ replace T x y from mem_insert_self ..)
  exact (mem_insert.mp hu).resolve_right (fun h => (mem_sdiff.mp hy).2 (mem_erase.mp h).2)

theorem Window.complete (h : Window G C t D e) (hs : Stable t b D e) :
    G = (core G).powersetCard t := by
  apply Subset.antisymm
  · exact fun _ ha => mem_powersetCard.mpr ⟨in_core ha,h.size _ ha⟩
  obtain ⟨R,hr,he⟩ := h.refine hs
  intro T ht
  obtain ⟨ht,hc⟩ := mem_powersetCard.mp ht
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by rw [hc]; exact hs.positive)
  by_contra hn
  have := missing_star (C := C) (ht.trans (h.inside hs hr)) hc hx hn
  have := hr.low
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
