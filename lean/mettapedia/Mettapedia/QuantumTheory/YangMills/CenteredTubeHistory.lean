import Mettapedia.QuantumTheory.YangMills.CenteredTubeBudget

/-!
# A common curvature bound for all intermediate fields

Each tested plaquette lies in a periodic tube in at least one of the
four directions. The sum of the four extension budgets, including
the costs of all remaining draws, is nonincreasing under blocking.
No gauge choice or smallness assumption enters this comparison.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge.Tube

open CenteredConnectors CenteredWords CenteredTileBound
open CenteredTileBound.Exchange (linkNoise linkNoise_nn scales scales_ratio ratio noisePrice price_pos)
open SU2WilsonBlockPilot (SU2)

variable {n : Axis → ℕ} {S : Mask n} {H : Seams n} {d : Axis} {k : ℕ}

structure Cover (H : Seams n) (d : Axis) where
  Labels : Type
  [finite : Fintype Labels]
  periods : Axis → ℕ
  [positive : ∀ i, NeZero (periods i)]
  seam : Seams n
  rule : seam = H.cut d
  atlas : Atlas d seam Labels periods

attribute [instance] Cover.finite Cover.positive

structure Frame (S : Mask n) where
  walls : Seams n
  rule : walls.tested = S
  piece : ∀ d, Cover walls d

variable [∀ i, NeZero (n i)]

def Cover.terminal (n : Axis → ℕ) [∀ i, NeZero (n i)] (d : Axis) :
    Cover (Seams.full n) d where
  Labels := Line n d
  periods := shape n d
  seam := (Seams.full n).cut d
  rule := rfl
  atlas := Tube.terminal n d

def Cover.lift (C : Cover H d) (k : ℕ) : Cover (H.refineGrid k) d where
  Labels := C.Labels
  periods := dilate k C.periods
  seam := C.seam.refineGrid k
  rule := by rw [C.rule,Seams.cut_refine]
  atlas := C.atlas.lift k

def Frame.terminal (n : Axis → ℕ) [∀ i, NeZero (n i)] :
    Frame (n := n) (fun _ _ _ => False) where
  walls := Seams.full n
  rule := by funext x i j; simp [Seams.tested,Seams.full]
  piece := Cover.terminal n

def Frame.lift (C : Frame S) (k : ℕ) : Frame (liftMask k S) where
  walls := C.walls.refineGrid k
  rule := by rw [Seams.tested_refine,C.rule]
  piece d := (C.piece d).lift k

namespace Frame

variable (C : Frame S) (U : Field (Box n) SU2)

def cost (C : Frame S) (k : ℕ) (U : Field (Box n) SU2) :=
  ∑ d, (C.piece d).atlas.reserve k U

theorem included (d : Axis) : energy (C.piece d).seam.inside U ≤ energy S U := by
  rw [(C.piece d).rule]
  conv => rhs; rw [← C.rule]
  refine sum_le_sum fun x _ => sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simp [charge,same_axis]
  by_cases h : (C.walls.cut d).inside x i j
  · have hh : C.walls.tested x i j := by
      rintro ⟨hi,hj⟩
      have hid : i = d := by by_contra ht; exact h.1 ⟨ht,hi⟩
      have hjd : j = d := by by_contra ht; exact h.2 ⟨ht,hj⟩
      exact hij (hid.trans hjd.symm)
    simp [charge,h,hh]
  rw [charge,ite_eq_right h]
  exact charge_nn ..

theorem covered : energy S U ≤ ∑ d, energy (C.piece d).seam.inside U := by
  unfold energy
  rw [sum_comm (s := (univ : Finset Axis)) (t := (univ : Finset (Box n)))]
  refine sum_le_sum fun x _ => ?_
  conv => rhs; rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  conv => rhs; rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  by_cases h : S x i j
  · have hh : C.walls.tested x i j := C.rule.symm ▸ h
    obtain ⟨d,hd⟩ : ∃ d, (C.walls.cut d).inside x i j := by
      by_cases hj : C.walls x j
      · exact ⟨j,fun a => hh ⟨a.2,hj⟩,fun a => a.1 rfl⟩
      · exact ⟨i,fun a => a.1 rfl,fun a => hj a.2⟩
    refine le_trans ?_ (single_le_sum (f := fun d => charge (C.piece d).seam.inside U x i j)
      (fun _ _ => charge_nn ..) (mem_univ d))
    rw [(C.piece d).rule,charge,charge,ite_eq_left h,ite_eq_left hd]
  rw [charge,ite_eq_right h]
  exact sum_nonneg fun _ _ => charge_nn ..

theorem lower (k : ℕ) : ratio (scales k) * energy S U ≤ C.cost k U := by
  refine (mul_le_mul_of_nonneg_left (C.covered U) (scales_ratio k).le).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun d _ => (C.piece d).atlas.reserve_lower k U

theorem upper (k : ℕ) : C.cost k U ≤ 32 * energy S U := by
  have hh (d : Axis) : (C.piece d).atlas.reserve k U ≤ 8 * energy S U :=
    ((C.piece d).atlas.reserve_upper k U).trans
      (mul_le_mul_of_nonneg_left (C.included U d) (by norm_num))
  refine (sum_le_sum (s := univ) (fun d _ => hh d)).trans ?_
  simp only [sum_const,card_univ,Axis,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem step (hk : 1 ≤ k) (F : Field (Box (dilate k n)) SU2) :
    C.cost k U ≤ (C.lift k).cost k F + 4 * noisePrice k * linkNoise F U univ := by
  refine (sum_le_sum (s := univ) (fun d _ => (C.piece d).atlas.reserve_step hk F U)).trans ?_
  rw [sum_add_distrib]
  refine add_le_add le_rfl ?_
  simp [Axis,mul_assoc]

end Frame

def cap (k : ℕ) := 4 * max 8 (noisePrice k) / ratio (scales k)

theorem cap_pos (k : ℕ) : 0 < cap k :=
  div_pos (mul_pos (by norm_num) (lt_max_of_lt_left (by norm_num))) (scales_ratio k)

namespace Frame

/-- Curvature budget for any subsequent level with at most N further noise. -/
def allowance (C : Frame S) (k : ℕ) (U : Field (Box n) SU2) (N : ℝ) :=
  (C.cost k U + 4 * noisePrice k * N) / ratio (scales k)

variable (C : Frame S) (U : Field (Box n) SU2) {N : ℝ}

theorem enough (k : ℕ) (hN : 0 ≤ N) : energy S U ≤ C.allowance k U N := by
  apply (le_div_iff₀ (scales_ratio k)).mpr
  rw [mul_comm]
  exact (C.lower U k).trans (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) (price_pos k).le) hN))

theorem bounded (k : ℕ) (hN : 0 ≤ N) :
    C.allowance k U N ≤ cap k * (energy S U + N) := by
  rw [allowance,cap,div_mul_eq_mul_div,mul_add]
  refine div_le_div_of_nonneg_right (add_le_add ((C.upper U k).trans ?_)
    (mul_le_mul_of_nonneg_right ?_ hN)) (scales_ratio k).le
  · exact mul_le_mul_of_nonneg_right
      (by linarith only [le_max_left (8:ℝ) (noisePrice k)]) (energy_nn S U)
  · exact mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num)

theorem advance (hk : 1 ≤ k) (F : Field (Box (dilate k n)) SU2) (N : ℝ) :
    C.allowance k U N ≤ (C.lift k).allowance k F (linkNoise F U univ + N) := by
  apply div_le_div_of_nonneg_right _ (scales_ratio k).le
  rw [mul_add,← add_assoc]
  exact add_le_add (C.step U hk F) le_rfl

end Frame

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge.Tube
