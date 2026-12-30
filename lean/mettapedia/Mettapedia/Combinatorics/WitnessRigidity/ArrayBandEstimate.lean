import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandColumn

/-!
# A finite extension bound with one free scale parameter
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {G H : Finset I} {Z : I → Finset J} {X Y : Finset J}

variable {f : I → ℕ} {P : Finset ℕ}

variable {D : Finset (Fin b × Fin b)} {z : I → Fin b × Fin b}

open Real

variable {x y δ α β ε ρ κ : ℝ}

variable [Fintype I]


def amount (m b t : ℕ) (ρ x : ℝ) :=
  (1+4/b)*x+ρ*(m-x^2)+(area+21/b)/ρ+2*b^2+6*t+1

theorem estimate (hv : Recognizes V u) (hn : 2 ≤ Fintype.card I)
    (hb : 21 ≤ b) (hu : b ≤ u) (ht : 0 < t) (hm : V.card ≤ t^3)
    (he : x*u = Fintype.card I) (hx : ((4*((b*b^2)^2)^2:ℕ):ℝ) ≤ x) (hp : 0 < ρ) :
    ∃ B, V ⊆ B ∧ ArrayCovers B 2 ∧ (∀ T ∈ B, T.card ≤ u) ∧
      ((B.card - V.card : ℕ) : ℝ) ≤ amount V.card b t ρ x := by
  have hb' : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hu' : 0 < u := by omega
  have hU : (0:ℝ) < u := by exact_mod_cast hu'
  obtain ⟨d,hc,hd⟩ := hv.floor_weight hu'
  have hg : 4*((b*b^2)^2)^2 ≤ d := by
    have hh : x ≤ d := by
      apply le_of_mul_le_mul_right _ hU
      rw [he]
      exact_mod_cast hc
    exact_mod_cast hx.trans hh
  obtain ⟨l,hl,hr⟩ := cutoff (show 0 < ρ*b^2 by positivity)
  have h := aggregate hv (by omega) hu hg hp.le (G := univ) (fun i _ => hd i) hr
  obtain ⟨B,hs,hB,hw,hk⟩ := h.finish hv hn hu' ht hm
  have ha := charges hv hd hc hu' he hp.le b
  have hf := total_fees hb hp.le hl u
  have hf' : fees b u (l+1) ρ ≤ ((area+21/b)/ρ+2*b^2)*u := by
    apply le_of_mul_le_mul_left _ hp
    calc
      _ ≤ _ := hf
      _ = _ := by field_simp
  refine ⟨B,hs,hB,hw,?_⟩
  apply le_of_mul_le_mul_right _ hU
  unfold amount
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
