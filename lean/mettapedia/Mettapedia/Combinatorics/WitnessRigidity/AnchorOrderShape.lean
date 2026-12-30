import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderUnion

/-!
# Counting the length of a primitive two-cycle cancellation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

variable {C D : Cycle R} {l x y u w H : ℕ}

structure Shape (n H l x y u w : ℕ) : Prop where
  room : l+x+y ≤ n+1
  left : 0 < u
  right : 0 < w
  primitive : u.Coprime w
  first : u ≤ (l+x)*H
  second : w ≤ (l+y)*H
  both : u+w ≤ (x+y)*H

def span (l x y u w : ℕ) := (l+x)*w+(l+y)*u

def cutoff (n H : ℕ) := ((n+1)^2/2)*H

theorem Shape.swap (h : Shape n H l x y u w) :
    Shape n H l y x w u := by
  refine ⟨by linarith [h.room],h.right,h.left,h.primitive.symm,h.second,h.first,?_⟩
  rw [add_comm w,add_comm y]
  exact h.both

theorem span_swap (l x y u w : ℕ) : span l x y u w = span l y x w u := add_comm _ _

theorem Shape.product (h : Shape n H l x y u w) (hxy : y ≤ x) :
    span l x y u w ≤ 2*x*(l+y)*H := by
  have ha := Nat.mul_le_mul_left (l+y) h.both
  have hb := Nat.mul_le_mul_left (x-y) h.second
  have hs : y + (x-y) = x := Nat.add_sub_of_le hxy
  unfold span
  have hc := congrArg (· * w) hs
  have hd := congrArg (fun z => z*((l+y)*H)) hs
  linarith

theorem Shape.cut (h : Shape n H l x y u w) : span l x y u w ≤ cutoff n H := by
  have hh (i j : ℕ) (hij : i+j ≤ n+1) : 2*i*j*H ≤ cutoff n H := by
    apply Nat.mul_le_mul_right
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    have hu := Nat.pow_le_pow_left hij 2
    have hs : (0:ℤ) ≤ ((i:ℤ)-j)^2 := sq_nonneg _
    have hl : 2*i*j*2 ≤ (i+j)^2 := by
      exact_mod_cast (show 2*(i:ℤ)*j*2 ≤ (i+j)^2 by linarith)
    exact hl.trans hu
  have hr := h.room
  rcases le_total y x with hxy|hxy
  · exact (h.product hxy).trans (hh _ _ (by omega))
  rw [span_swap]
  exact (h.swap.product hxy).trans (hh _ _ (by omega))

theorem common (C D : Cycle R) :
    ∃ l x y : ℕ, (support C ∩ support D).card = l ∧
      C.nodes.card = l+x ∧ D.nodes.card = l+y := by
  let l := (support C ∩ support D).card
  have h1 : l ≤ C.nodes.card := (card_le_card inter_subset_left).trans_eq (length C)
  have h2 : l ≤ D.nodes.card := (card_le_card inter_subset_right).trans_eq (length D)
  exact ⟨l,C.nodes.card-l,D.nodes.card-l,rfl,by omega,by omega⟩

theorem cancel {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ u w g : ℕ, 0 < u ∧ 0 < w ∧ 0 < g ∧ u.Coprime w ∧ a = u*g ∧ b = w*g := by
  obtain ⟨u,w,h,hu,hw⟩ := Nat.exists_coprime a b
  rw [hu] at ha
  rw [hw] at hb
  exact ⟨u,w,a.gcd b,Nat.pos_of_mul_pos_right ha,Nat.pos_of_mul_pos_right hb,
    Nat.pos_of_mul_pos_left ha,h,hu,hw⟩

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
