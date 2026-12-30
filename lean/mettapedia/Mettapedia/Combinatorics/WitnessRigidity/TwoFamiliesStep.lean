import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesDemand

/-!
# Pay for one width-controlled replacement and remove two rows
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open PairGround PersistentProbe

variable {c q l v : ℕ}

theorem step (h : Rows G C b (b+a)) (hb : 0 < b) (hv : v ≤ a)
    (hc : b*(v-1) ≤ c) (hA : A ∈ G) (hd : faults G C a A < v) :
    ∃ R : Finset (Finset I), R ⊆ G ∧ R.card+2 = G.card ∧
      ∀ H, Serves R C b v (a+c) H →
        ∃ H' : Finset (Finset I), Serves G C b v (a+c) H' ∧ H'.card ≤ H.card+1 := by
  obtain ⟨y,f⟩ := fan_exists hA (by unfold faults at hd; omega : defect G C A < (C A).card)
  have hp : A.Nonempty := card_pos.mp (by rw [h.size A hA]; exact hb)
  obtain ⟨x,hx⟩ := hp
  let Z := replace A x y
  let R := (G.erase A).erase Z
  have hz : Z ∈ G.erase A := mem_erase.mpr ⟨(f.distinct h x).symm,f.all _ hx⟩
  have hr : R ⊆ G := (erase_subset ..).trans (erase_subset ..)
  have hs : R.card+2 = G.card := by
    change ((G.erase A).erase Z).card+2 = _
    rw [show 2=1+1 by rfl,← add_assoc,card_erase_add_one hz,card_erase_add_one hA]
  refine ⟨R,hr,hs,?_⟩
  intro H hh
  refine ⟨insert (merge C A y) H,⟨?_,?_,?_⟩,card_insert_le ..⟩
  · intro E he
    rcases mem_insert.mp he with rfl|he
    · have h₁ := f.budget h hb
      have h₂ := Nat.mul_le_mul_left b (by omega : faults G C a A ≤ v-1)
      omega
    exact hh.width _ he
  · rintro B hc' ⟨E,he,hx'⟩
    rcases mem_insert.mp he with rfl|he
    · exact f.sound h hc' hx'
    obtain ⟨T,ht,ht'⟩ := hh.sound _ hc' ⟨_,he,hx'⟩
    exact ⟨_,image_mono C hr ht,ht'⟩
  intro X hx' B hB
  by_cases hn : X = A
  · subst X
    exact ⟨_,mem_insert_self ..,f.serves_center h hd hB⟩
  by_cases hn' : X = Z
  · subst X
    exact ⟨_,mem_insert_self ..,f.adjacent h hd hx hB⟩
  have hX : X ∈ R := mem_erase.mpr ⟨hn',mem_erase.mpr ⟨hn,hx'⟩⟩
  obtain ⟨E,he,ht⟩ := hh.complete _ hX _ hB
  exact ⟨_,mem_insert_of_mem he,ht⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
