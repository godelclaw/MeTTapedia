import Mettapedia.Combinatorics.WitnessRigidity.NibbleCollisions

/-!
# Expected loss to collisions in one round
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Nibble
open Finset PromiseDepth Concentration Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}


variable [Fintype E] {w : E → Bool}
variable {R : Finset E}


theorem clash_mean (hp : 0 ≤ p) (hq : p ≤ 1) (e f : E) :
    mean (marks E p) (fun w => clash w e f) ≤ p^2 := by
  by_cases h : e = f
  · have hh (w : E → Bool) : clash w e f = 0 := by simp [clash,h,hit]
    simp_rw [hh,mean_const (marks_law _ hp hq)]
    exact sq_nonneg _
  have hh (w : E → Bool) : clash w e f = hit (∀ i ∈ ({e,f} : Finset E), w i = true) := by
    simp [clash,h]
  simp_rw [hh,fixed_bits]
  simp [coin,h]

variable [Fintype V]

theorem Regular.waste (g : Regular H k D δ) (hp : 0 ≤ ε) :
    mean (marks E (chance D ε)) (collisions H) ≤ Fintype.card V * ε^2 := by
  have hd := g.pos
  have h₁ := chance_nn hd hp
  have hh (e f : E) := (clash_mean h₁ (chance_one _ _) e f).trans
    (pow_le_pow_left₀ h₁ (chance_le D ε) 2)
  have he := sum_le_sum (s := (univ : Finset V)) fun v _ =>
    sum_le_sum (s := star H v) fun e _ => sum_le_sum (s := star H v) fun f _ => hh e f
  simp only [sum_const,nsmul_eq_mul,g.degree,card_univ] at he
  unfold collisions
  simp_rw [mean_sum]
  exact he.trans_eq (by field_simp)

def waste (k : ℕ) (R : Finset E) (L : Finset V) :=
  (Fintype.card V:ℝ) - L.card - k*(R.card:ℝ)

theorem Valid.waste_le (h : Valid H R L) (g : Regular H k D δ) (w : E → Bool) :
    waste k (collect H L R w) (rest H L w) ≤ waste k R L + k*collisions H w := by
  have h₁ : ((offered H L w).biUnion H).card ≤ (offered H L w).card*k := by
    apply (card_biUnion_le ..).trans
    simp [g.width]
  have h₂ : (L.card:ℝ) ≤ (rest H L w).card + ((offered H L w).card:ℝ)*k := by
    exact_mod_cast (card_le_card_sdiff_add_card (s := L) (t := (offered H L w).biUnion H)).trans
      (Nat.add_le_add_left h₁ _)
  rw [waste,waste,h.count g]
  push_cast
  linarith [mul_le_mul_of_nonneg_left (discarded H L w) (Nat.cast_nonneg (α := ℝ) k)]

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
