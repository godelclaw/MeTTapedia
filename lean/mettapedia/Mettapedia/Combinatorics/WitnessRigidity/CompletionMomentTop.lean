import Mettapedia.Combinatorics.WitnessRigidity.LocalCertificateReplay

/-!
# The full coefficient of a set function

Alternating differences extract the contribution involving every
coordinate of a finite set. A subset test contributes exactly when
it requires the entire set.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.CompletionMoment
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]

def sign (s : Finset I) : ℝ := (-1)^s.card
def weight (s : Finset I) := sign (univ : Finset I) * sign s
def top (u : Finset I → ℝ) : ℝ := ∑ s, weight s * u s

omit [DecidableEq I] in
theorem normalized : weight (univ : Finset I) = 1 := by
  simp [weight,sign,← mul_pow]

omit [Fintype I] [DecidableEq I] in
theorem negative (i : I) (s : Finset I) : sign (Parity.toggle i s) = -sign s := by
  unfold sign Parity.toggle
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi]
    have he := card_erase_add_one hi
    calc
      _ = -(-1 : ℝ)^((s.erase i).card + 1) := by rw [pow_succ]; ring
      _ = _ := by rw [he]
  rw [ite_eq_right hi,card_insert_of_notMem hi,pow_succ]
  ring

omit [DecidableEq I] in
theorem cancels {u : Finset I → ℝ} (i : I)
    (h : ∀ s, u (Parity.toggle i s) = u s) : top u = 0 := by
  have hh : top u = -top u := by
    rw [top,← sum_neg_distrib]
    refine Fintype.sum_equiv (Parity.twice i).toPerm _ _ fun s => ?_
    change weight s * u s = -(weight (Parity.toggle i s) * u (Parity.toggle i s))
    rw [h,weight,weight,negative]
    ring
  linarith

theorem subset_top (s : Finset I) :
    top (fun t => if s ⊆ t then 1 else 0) = if s = univ then 1 else 0 := by
  by_cases he : s = univ
  · subst s
    have hh (t : Finset I) : univ ⊆ t ↔ t = univ :=
      ⟨fun h => Subset.antisymm (subset_univ _) h,by rintro rfl; exact Subset.rfl⟩
    simp [top,hh,mul_ite,normalized]
  rw [ite_eq_right he]
  obtain ⟨i,hi⟩ : ∃ i, i ∉ s := by by_contra! h; exact he (eq_univ_of_forall h)
  apply cancels i
  intro t
  have hh : s ⊆ Parity.toggle i t ↔ s ⊆ t := by
    have ha (j : I) (hj : j ∈ s) := Parity.other i j t (show j ≠ i from fun e => hi (e ▸ hj))
    exact ⟨fun h j hj => (ha j hj).mp (h hj),fun h j hj => (ha j hj).mpr (h hj)⟩
  simp [hh]

omit [DecidableEq I] in
theorem top_sub (u v : Finset I → ℝ) :
    top (fun s => u s - v s) = top u - top v := by
  simp [top,mul_sub,sum_sub_distrib]

omit [DecidableEq I] in
theorem top_scale (a : ℝ) (u : Finset I → ℝ) :
    top (fun s => a * u s) = a * top u := by
  simp only [top,mul_sum]
  exact sum_congr rfl fun s _ => by ring

omit [DecidableEq I] in
theorem top_sum {W : Type*} (A : Finset W) (u : W → Finset I → ℝ) :
    top (fun s => ∑ w ∈ A, u w s) = ∑ w ∈ A, top (u w) := by
  simp only [top,mul_sum]
  rw [sum_comm]

omit [DecidableEq I] in
theorem top_const [Nonempty I] (a : ℝ) : top (fun _ : Finset I => a) = 0 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact cancels i fun _ => rfl

end Mettapedia.Combinatorics.WitnessRigidity.CompletionMoment
