import Mettapedia.Combinatorics.WitnessRigidity.LabelTwice
import Mettapedia.Combinatorics.WitnessRigidity.LabelResidual

/-!
# One palette entry survives all residual columns with probability at least three quarters
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Y L : Type*} {F : K → Finset Y} {d : Y}
variable {J U : Finset K} {q n : ℕ}

variable [Fintype L] {R : L → Finset Y}

variable {Ω P : Type*} [Fintype Ω] {g : Ω → Y → P}

omit [Fintype L] in
theorem Quadratic.charge {T S : Finset Y} (hg : Quadratic g (2*q))
    (ht : 16384 * q ≤ T.card) (hs : S.card ≤ 2*T.card) (hn : 0 < S.card) (a : P) :
    4 * (∑ w, tick (hits g T a w = 0) : ℕ) ≤ share q S * Fintype.card Ω := by
  have he : 4 * (∑ w, tick (hits g T a w = 0)) * S.card ≤ q * Fintype.card Ω := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < T.card by omega)
    have hh := Nat.mul_le_mul_right (Fintype.card Ω) (Nat.mul_le_mul_right q ht)
    have hu := Nat.mul_le_mul_left (T.card * (∑ w, tick (hits g T a w = 0))) hs
    nlinarith only [hh,hu,hg T a]
  rw [share,div_mul_eq_mul_div,le_div_iff₀ (Nat.cast_pos.mpr hn)]
  exact_mod_cast he

def overlooked (g : Ω → Y → P) (F : K → Finset Y) (J U : Finset K)
    (d : Y) (R : L → Finset Y) (a : P) (w : Ω) :=
  ∃ j ∈ J \ U, hits g (rest (F j) d R) a w = 0

theorem Reduction.occasional (h : Light F (Fintype.card L) J) (hd : ∀ j ∈ J, d ∈ F j)
    (hr : Reduction F J U d R) (hg : Quadratic g (2 * Fintype.card L))
    (a : P) :
    4 * (∑ w, tick (overlooked g F J U d R a w)) ≤ Fintype.card Ω := by
  have he (w : Ω) : tick (overlooked g F J U d R a w) ≤
      ∑ j ∈ J \ U, tick (hits g (rest (F j) d R) a w = 0) := by
    by_cases hw : overlooked g F J U d R a w
    · rw [tick_true hw]
      obtain ⟨j,hj,hz⟩ := hw
      apply le_trans _ (single_le_sum (f := fun i =>
        tick (hits g (rest (F i) d R) a w = 0)) (fun _ _ => Nat.zero_le _) hj)
      simp [hz]
    rw [tick_false hw]
    exact Nat.zero_le _
  apply le_trans (Nat.mul_le_mul_left 4 (sum_le_sum (s := univ) (fun w _ => he w)))
  rw [sum_comm]
  have hh := sum_le_sum (s := J \ U) (fun j hj => hg.charge (hr.large j hj)
    (hr.half j hj) (card_pos.mpr ⟨_,hd j (mem_sdiff.mp hj).1⟩) a)
  have hl : (∑ j ∈ J \ U, share (Fintype.card L) (F j)) ≤ 1 :=
    (h.sub sdiff_subset).le
  rw [← sum_mul,← mul_sum,← Nat.cast_sum] at hh
  have hu := hh.trans (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _))
  rw [one_mul] at hu
  exact_mod_cast hu

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
