import Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradeNecessary

/-!
# Cyclic scheduling of equal chains with exact capacities
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
open Finset
open scoped Classical

noncomputable section

variable {G : Type} [Fintype G] {h r b u : ℕ} {i j : G × Fin (h+1)}


def index (i : G × Fin (h+1)) := (Fintype.equivFin G i.1).val*h+i.2.val

def shift (h r b : ℕ) (G : Type) [Fintype G] :=
  (univ : Finset (G × Fin (h+1))).filter fun i => i.2.val < h ∧ index i % r = b

theorem shift_mem : i ∈ shift h r b G ↔ i.2.val < h ∧ index i % r = b := by
  simp [shift]

theorem index_bound (hi : i.2.val < h) : index i < Fintype.card G*h := by
  have hh := Nat.mul_le_mul_right h (Fintype.equivFin G i.1).isLt
  unfold index
  rw [Nat.succ_mul] at hh
  omega

theorem index_inj (hi : i.2.val < h) (hj : j.2.val < h) (he : index i = index j) :
    i = j := by
  have hh : ∀ a c d e : ℕ, d < h → e < h → a*h+d = c*h+e → a ≤ c := by
    intro a c d e _ _ _
    by_contra! h'
    have h'' := Nat.mul_le_mul_right h h'
    rw [Nat.succ_mul] at h''
    omega
  unfold index at he
  have hg := le_antisymm (hh _ _ _ _ hi hj he) (hh _ _ _ _ hj hi he.symm)
  rw [hg] at he
  exact Prod.ext ((Fintype.equivFin G).injective (Fin.ext hg)) (Fin.ext (Nat.add_left_cancel he))

theorem shift_inj (hr : h ≤ r) (hi : i ∈ shift h r b G) (hj : j ∈ shift h r b G)
    (he : i.1 = j.1) : i = j := by
  have hx : index i ≡ index j [MOD r] :=
    (shift_mem.mp hi).2.trans (shift_mem.mp hj).2.symm
  unfold index at hx
  rw [he] at hx
  exact Prod.ext he (Fin.ext ((Nat.ModEq.add_left_cancel' _ hx).eq_of_lt_of_lt
    ((shift_mem.mp hi).1.trans_le hr) ((shift_mem.mp hj).1.trans_le hr)))

theorem shift_cap (hp : 0 < r) (hc : Fintype.card G*h ≤ u*r) :
    (shift h r b G).card ≤ u := by
  let f : G × Fin (h+1) → ℕ := fun i => index i / r
  have he : Set.InjOn f (shift h r b G) := by
    intro i hi j hj hh
    obtain ⟨hl,hm⟩ := shift_mem.mp hi
    obtain ⟨hk,hn⟩ := shift_mem.mp hj
    apply index_inj hl hk
    change index i / r = index j / r at hh
    have hg := Nat.mod_add_div (index i) r
    rw [hh,hm,← hn,Nat.mod_add_div] at hg
    exact hg.symm
  have hs : (shift h r b G).image f ⊆ range u := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr
      ((index_bound (shift_mem.mp hi).1).trans_le hc))
  rw [← card_image_of_injOn he]
  exact (card_le_card hs).trans_eq (card_range _)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
