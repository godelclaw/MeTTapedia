import Mettapedia.Combinatorics.WitnessRigidity.AgreementRepairBound
import Mettapedia.Combinatorics.WitnessRigidity.LayerTransportSharp

/-!
# With three readings exponentially small discrepancy can force complete deletion
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport ObservationLaw
open scoped Classical

open LayerTransport

variable {n : ℕ}

theorem cut_blocked (i : Fin n) : Blocked (read n) (read n) (piece i false) (piece i true) := by
  intro r s hr hs hu hv he
  have ha : Apart r s := by
    intro x h₁ h₂
    have l : 0 < piece i false x :=
      ((tail_law i.isLt false).nn x).lt_of_ne (fun h => h₁.ne' (hu _ h.symm))
    have r' : 0 < piece i true x :=
      ((tail_law i.isLt true).nn x).lt_of_ne (fun h => h₂.ne' (hv _ h.symm))
    exact tail_apart _ _ x l r'
  obtain ⟨b,rfl,_⟩ := (only hr hs).mp ((extreme_iff hr hs).mpr ⟨he,ha⟩)
  have hz : piece i false (0,b,0) = 0 := by simp [piece,tail,freq]
  exact (pop_pos (n := n) (b := b) (x := (0,b,0))).mpr rfl |>.ne' (hu _ hz)

theorem cut_loss (i : Fin n) : loss (read n) (read n) (piece i false) (piece i true) =
    (LayerTransport.denom (n-(i.val+1)) : ℝ)⁻¹ := by
  have hp : Law (piece i false) := tail_law i.isLt _
  have hq : Law (piece i true) := tail_law i.isLt _
  have he : Flat (piece i false) (piece i true) := tail_flat _ _
  have h₀ : value (piece i false) (piece i true) (tariff n 0) = 0 :=
    (value_zero hp hq).mpr (two_shifts.mpr he).1
  have h₁ : value (piece i false) (piece i true) (tariff n 1) = 0 :=
    (value_zero hp hq).mpr (two_shifts.mpr he).2
  have h₂ : value (piece i false) (piece i true) (tariff n 2) ≤ LayerTransport.unit i := cut_price i
  apply le_antisymm
  · change ∑ j, value _ _ (tariff n j) ≤ _
    rw [Fin.sum_univ_three,h₀,h₁,zero_add,zero_add]
    exact h₂
  have hn := denom_pos (n-(i.val+1))
  have hl := integer_test hp hq (cut_blocked i) ⟨_,hn,le_rfl,tail_counts _ _ _,tail_counts _ _ _⟩
  rw [← one_div,div_le_iff₀' (by positivity)]
  exact hl

theorem exponential (k : ℕ) {C : ℝ} (h : Repair (read (k+1)) (read (k+1)) C) :
    (LayerTransport.denom k : ℝ) ≤ C := by
  let i : Fin (k+1) := 0
  have hh := (criterion _).mp h (piece i false) (piece i true) (tail_law i.isLt false) (tail_law i.isLt true) (cut_blocked i)
  rw [cut_loss,show (k+1)-(i.val+1) = k by simp [i],← div_eq_mul_inv] at hh
  have hn : (0:ℝ) < LayerTransport.denom k := by exact_mod_cast denom_pos k
  simpa using (le_div_iff₀ hn).mp hh

end Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
