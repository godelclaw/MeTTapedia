import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderContrast
import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderRamsey

/-!
# From any admissible system of pair reports to simultaneous rate gaps
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Pairing

variable {I H P K U V W X Y : Type*} {n a b : ℕ}

open SpokeFit PatternRate

def Gap (X : Type*) [Fintype X] (g : ℝ) :=
  ∃ (p c : X → X → ℝ), Normal p ∧ Normal c ∧
    (∀ x y, SameSign (p x y) (c x y)) ∧
    (∀ C : Cycle (full X), SameSign (C.weight p) (C.weight c)) ∧
    ∃ r s u v, Rate (cost (full X) p) r ∧ Envelope (alpha (full X) p) s ∧
      Rate (cost (full X) c) u ∧ Envelope (alpha (full X) c) v ∧
      g*r < u ∧ g*v < s

variable [LinearOrder P] [Fintype H] [Fintype P] [Fintype K] [Nonempty H] [Nonempty P]
  {bin : H → H → P → K} {k : ℕ} {g : ℝ}

theorem Bipartite.gap (h : Bipartite bin) (hi : Identifies bin)
    (hu : Fintype.card K ≤ Fintype.card P) (hk : 0 < k)
    (ht : Fintype.card H * (Fintype.card P).choose (k+1) < 2 ^ (k+1).choose 2)
    (hg : 0 ≤ g) (hs : 6 * g * k < Fintype.card H) :
    Gap (H × P) g := by
  obtain ⟨s,hd⟩ := h.switch
  obtain ⟨χ,hχ⟩ := hd.avoid (by omega) ht
  let L := hd.layout χ
  let t := 2 * Fintype.card (H × P) + 1
  let A := 2*(t:ℝ)^3
  have hp : 0 < t := by unfold t; omega
  have ha : 2 ≤ A := le_mul_of_one_le_right (by norm_num)
    (one_le_pow₀ (by exact_mod_cast (show 1 ≤ t from hp)))
  have hh (S) (he : Clique L.frame.good S) : S.card ≤ k := Nat.le_of_lt_succ (hχ _ he)
  have hc := L.frame.penalty hp (A := A) rfl
  have hx := L.frame.norm A 1
  have hy := L.frame.norm A A
  obtain ⟨r,hr⟩ := rate (full _) hx
  obtain ⟨b,hb⟩ := capacity (full _) hx
  obtain ⟨u,hu'⟩ := rate (full _) hy
  obtain ⟨v,hv⟩ := capacity (full _) hy
  refine ⟨_,_,hx,hy,L.frame.single ha,fun C => L.frame.signs C ha,r,b,u,v,hr,hb,hu',hv,
    hc.separation le_rfl hy hk hh hr hb hu' hv hg ?_⟩
  have hl := (hd.safe hi χ A).triple hx hu hr
  rw [Fintype.card_prod,Nat.cast_mul]
  have hw : (0:ℝ) < Fintype.card P := by exact_mod_cast Fintype.card_pos
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl hg) (by positivity))
  linarith [mul_lt_mul_of_pos_right hs hw]

end Pairing
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
