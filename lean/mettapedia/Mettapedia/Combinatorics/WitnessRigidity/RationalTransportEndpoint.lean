import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportFlow
import Mathlib.Tactic.Linarith

/-!
# Following a signed direction until at least one entry disappears
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
open Finset
open scoped Classical

variable {E : Type*} [Fintype E] {u d : E → ℝ}

def support (u : E → ℝ) := univ.filter (fun e => u e ≠ 0)

def Smaller (u v : E → ℝ) := (∀ e, 0 ≤ v e) ∧ Uses u v ∧ (support v).card < (support u).card

omit [Fintype E] in
theorem Uses.trans {w : E → ℝ} (h : Uses u d) (k : Uses d w) : Uses u w :=
  fun i hi => k i (h i hi)

theorem signed (d : E → ℝ) (hd : ∑ e, d e = 0) (hn : d ≠ 0) : ∃ e, 0 < d e := by
  by_contra! h
  apply hn
  funext e
  exact (sum_eq_zero_iff_of_nonpos (fun i _ => h i)).mp hd e (mem_univ _)

theorem endpoint (hu : ∀ i, 0 ≤ u i) (hs : Uses u d) (hd : ∃ i, 0 < d i) :
    ∃ r : ℝ, 0 < r ∧ Smaller u (u + (-r) • d) := by
  let t := univ.filter (fun i => 0 < d i)
  have ht : t.Nonempty := by
    obtain ⟨i,hi⟩ := hd
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image t (fun i => u i / d i) ht
  have hp := (mem_filter.mp hj).2
  have hne : u j ≠ 0 := fun h => hp.ne' (hs j h)
  let r := u j / d j
  have hr : 0 < r := div_pos ((hu j).lt_of_ne (Ne.symm hne)) hp
  have hz : Uses u (u + (-r) • d) := fun i h => by simp [h,hs i h]
  refine ⟨r,hr,?_,hz,card_lt_card ⟨?_,?_⟩⟩
  · intro i
    change 0 ≤ u i + -r * d i
    rw [neg_mul,← sub_eq_add_neg,sub_nonneg]
    rcases lt_or_ge 0 (d i) with h|h
    · exact (le_div_iff₀ h).mp (hmin i (mem_filter.mpr ⟨mem_univ _,h⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos hr.le h).trans (hu i)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp hi).2 (hz i h)⟩
  intro h
  have hh := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ j,hne⟩))).2
  exact hh (by simp [r,div_mul_cancel₀ _ hp.ne'])

end Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
