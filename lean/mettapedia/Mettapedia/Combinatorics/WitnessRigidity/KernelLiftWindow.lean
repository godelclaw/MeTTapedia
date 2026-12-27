import Mettapedia.Combinatorics.WitnessRigidity.KernelLiftRobust

/-!
# Hidden resampling and a sharp test of conditional fairness
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.KernelLift
open Finset JointTest LinearBudget
open scoped Classical

variable {I J X Y : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]

noncomputable section

variable {P : I → ℝ} {Q : J → ℝ} {w : I × J → ℝ}
variable {p : X → ℝ} {q : Y → ℝ} {f : X × Y → ℝ}
variable {r : I → X → ℝ} {s : J → Y → ℝ}
variable {K : I × J → X × Y → ℝ}
variable {a : X → ℝ} {b : Y → ℝ} {g : I × J → ℝ}
variable {U : X → Prop} {V : Y → Prop} {R : I → Prop} {T : J → Prop}

def Reads (s : J → Y → ℝ) (V : Y → Prop) (T : J → Prop) :=
  ∀ j y, 0 < s j y → (V y ↔ T j)

omit [Fintype I] [Fintype J] in
theorem Local.pos (hk : Local r s K) {i : I} {j : J} {x : X} {y : Y}
    (h : 0 < K (i,j) (x,y)) : 0 < r i x ∧ 0 < s j y :=
  ⟨h.trans_le ((hk i j).le_row x y),h.trans_le ((hk i j).le_col x y)⟩

omit [Fintype I] [Fintype J] in
theorem Local.window (hk : Local r s K) (hV : Reads s V T) (a : X → ℝ) :
    pull K (tensor a (bit V)) = tensor (pull r a) (bit T) := by
  ext ⟨i,j⟩
  change mean (K (i,j)) _ = mean (r i) a * bit T j
  rw [← (hk i j).left a,mean,mean,sum_mul]
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  rcases ((hk i j).nn (x,y)).eq_or_lt with he|he
  · simp [← he]
  · simp [tensor,bit,hV j y (hk.pos he).2]

omit [Fintype I] [Fintype J] in
theorem Local.transpose (hk : Local r s K) : Local s r (fun z w => K z.swap w.swap) :=
  fun i j => (hk j i).flip

omit [Fintype I] [Fintype J] in
theorem Local.other (hk : Local r s K) (hU : Reads r U R) (b : Y → ℝ) :
    pull K (tensor (bit U) b) = tensor (bit R) (pull s b) := by
  ext ⟨i,j⟩
  change mean (K (i,j)) _ = bit R i * mean (s j) b
  rw [← (hk i j).right b,mean,mean,mul_sum]
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  rcases ((hk i j).nn (x,y)).eq_or_lt with he|he
  · simp [← he]
  · simp [tensor,bit,hU i x (hk.pos he).1]

theorem robust (hk : Local r s K) (hV : Reads s V T)
    (hp : Law P) (hq : Law Q) (ha : Full P) (hb : Full Q) (a : X → ℝ) :
    (∀ ⦃w⦄, Joint P Q w → mean (push K w) (tensor a (bit V)) = 0) ↔
      (∀ j, ¬ T j) ∨ (∀ j, T j) ∧ mean (push r P) a = 0 ∨ ∀ i, mean (r i) a = 0 := by
  simp_rw [integrate,hk.window hV]
  exact window (a := pull r a) hp hq ha hb

end

end Mettapedia.Combinatorics.WitnessRigidity.KernelLift
