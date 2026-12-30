import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderPotential

/-!
# A common nonnegative multiplier from tests on two coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

def Single (v w : I → ℝ) := ∀ i, v i ≤ 0 → w i ≤ 0

def Certified (v w : I → ℝ) :=
  Single v w ∧ ∀ i j, 0 < v i → v j < 0 → (-v j)*w i + v i*w j ≤ 0

def Mixtures (v w : I → ℝ) :=
  ∀ i j (m n : ℕ), m*v i + n*v j ≤ 0 → m*w i + n*w j ≤ 0

theorem integer_between {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    ∃ m n : ℕ, n*x < (m:ℝ) ∧ (m:ℝ) ≤ n*y := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(y-x))
  have hl := (div_lt_iff₀ (sub_pos.mpr h)).mp hn
  refine ⟨⌊n*x⌋₊+1,n,?_,?_⟩ <;> push_cast
  · exact Nat.lt_floor_add_one _
  linarith [Nat.floor_le (show 0 ≤ n*x by positivity)]

variable {v w : I → ℝ}

theorem Mixtures.single (h : Mixtures v w) : Single v w := by
  intro i hi
  simpa using h i i 1 0 (by simpa)

theorem Mixtures.certified (h : Mixtures v w) : Certified v w := by
  refine ⟨h.single,?_⟩
  intro i j hi hj
  have hw := h.single j hj.le
  by_contra! hn
  have hp : 0 < w i := by
    by_contra! hu
    exact hn.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) hu)
      (mul_nonpos_of_nonneg_of_nonpos hi.le hw))
  have hr : -w j / w i < -v j / v i := (div_lt_div_iff₀ hp hi).mpr (by linarith)
  obtain ⟨m,n,hm,hu⟩ := integer_between (div_nonneg (by linarith) hp.le) hr
  rw [← mul_div_assoc,div_lt_iff₀ hp] at hm
  rw [← mul_div_assoc,le_div_iff₀ hi] at hu
  linarith [h i j m n (by linarith)]

theorem Certified.bound (h : Certified v w) [Finite I] :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i, w i ≤ t*v i := by
  let _ := Fintype.ofFinite I
  let A := univ.filter (fun i => 0 < v i ∧ 0 < w i)
  rcases A.eq_empty_or_nonempty with h0|hn
  · refine ⟨0,le_rfl,?_⟩
    intro i
    rw [zero_mul]
    rcases le_or_gt (v i) 0 with hi|hi
    · exact h.1 i hi
    exact le_of_not_gt fun hw => notMem_empty i (h0 ▸ (mem_filter.mpr ⟨mem_univ i,hi,hw⟩ : i ∈ A))
  obtain ⟨i,hi,hh⟩ := exists_max_image A (fun j => w j / v j) hn
  obtain ⟨hv,hw⟩ := (mem_filter.mp hi).2
  have hp := div_nonneg hw.le hv.le
  refine ⟨_,hp,?_⟩
  intro j
  rcases lt_trichotomy (v j) 0 with hj|hj|hj
  · rw [div_mul_eq_mul_div,le_div_iff₀ hv]
    linarith [h.2 i j hv hj]
  · simpa only [hj,mul_zero] using h.1 j hj.le
  rcases le_or_gt (w j) 0 with hu|hu
  · exact hu.trans (mul_nonneg hp hj.le)
  exact (div_le_iff₀ hj).mp (hh j (mem_filter.mpr ⟨mem_univ j,hj,hu⟩))

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
