import Mettapedia.Combinatorics.WitnessRigidity.ArrayScalePrice

/-!
# Choosing an arbitrary replication threshold including the pure clique case
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane ArrayAssembly ArraySpread Real Filter Topology
open TwoFamilies (arrayMinimum pairMinimum)

variable {b r l n p d s m w u k t v : ℕ}
variable {x y z a c h C X α β ε δ : ℝ} {M N W : ℕ → ℕ}


def Available (p l b r : ℕ) :=
  ∃ (G J : Type) (_ : Fintype G) (_ : Fintype J), Fintype.card G = p ∧
    Fintype.card J = p*l ∧ Nonempty (Schedule G J b r l)

theorem clique (hb : 2 ≤ b) (n : ℕ) :
    ∃ (p l : ℕ) (_ : Fact p.Prime), n < p ∧ 0 < l ∧ p = twice b 0*l+1 ∧
      Nonempty (Schedule (ZMod p) (ZMod p × Fin l) b 0 l) := by
  let B := range b
  have hd : Disjoint B ∅ := disjoint_empty_right _
  have he : (edges B ∅).card = b.choose 2 := by simp [edges_card hd,B]
  have hpos : 0 < (edges B ∅).card := by rw [he]; exact Nat.choose_pos hb
  obtain ⟨p,l,fp,hp,hl,hq,P,h⟩ := (edges_simple hd).large hpos n
  refine ⟨p,l,fp,hp,hl,?_,?_⟩
  · rw [hq,he,twice]
    ring
  · have hh := h.blocks hd
    rw [show B.card = b from card_range b,card_empty] at hh
    exact ⟨hh⟩

theorem supply (hb : 2 ≤ b) (r n : ℕ) :
    ∃ p l, 0 < p ∧ n < l ∧ p = twice b r*l+1 ∧ Available p l b r := by
  have hh : ∃ (p l : ℕ) (_ : Fact p.Prime),
      twice b r*n+1 < p ∧ 0 < l ∧ p = twice b r*l+1 ∧
      Nonempty (Schedule (ZMod p) (ZMod p × Fin l) b r l) := by
    rcases Nat.eq_zero_or_pos r with h|h
    · subst r
      exact clique hb _
    exact schedules (by omega) h _
  obtain ⟨p,l,fp,hp,hl,he,h⟩ := hh
  refine ⟨p,l,by omega,?_,he,ZMod p,ZMod p × Fin l,inferInstance,inferInstance,
    ZMod.card p,by rw [Fintype.card_prod,ZMod.card,Fintype.card_fin],h⟩
  exact lt_of_mul_lt_mul_left' (show twice b r*n < twice b r*l by omega)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
