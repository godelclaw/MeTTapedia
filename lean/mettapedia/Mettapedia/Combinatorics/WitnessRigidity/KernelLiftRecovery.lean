import Mettapedia.Combinatorics.WitnessRigidity.KernelLiftSplit

/-!
# Recovering every price visible before the hidden refinement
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
variable {α : X → I} {β : Y → J} {g : I × J → ℝ}

/-- Only supported pairs are observed. -/
def Factors (p : X → ℝ) (q : Y → ℝ) (α : X → I) (β : Y → J) (f : X × Y → ℝ) :=
  ∃ g : I × J → ℝ, ∀ x y, 0 < p x → 0 < q y → f (x,y) = g (α x,β y)

theorem mean_eq {D : Type*} [Fintype D] {μ : D → ℝ} (hn : ∀ z, 0 ≤ μ z)
    {f g : D → ℝ} (h : ∀ z, 0 < μ z → f z = g z) :
    mean μ f = mean μ g := by
  refine sum_congr rfl fun z _ => ?_
  rcases (hn z).eq_or_lt with he|he
  · rw [← he,zero_mul,zero_mul]
  · rw [h z he]

theorem Local.pull_eq (ha : Split p α P r) (hb : Split q β Q s) (hk : Local r s K)
    (h : ∀ x y, 0 < p x → 0 < q y → f (x,y) = g (α x,β y)) : pull K f = g := by
  ext ⟨i,j⟩
  apply Eq.trans _ (mean_const ((hk i j).law (ha.localLaw i)) (g (i,j)))
  apply mean_eq (hk i j).nn
  rintro ⟨x,y⟩ hz
  have he := hk.pos hz
  rw [h x y (ha.active he.1) (hb.active he.2),ha.visible i x he.1,hb.visible j y he.2]

theorem coarse {π : X × Y → ℝ} (ha : Split p α P r) (hb : Split q β Q s)
    (hπ : Joint p q π) : Joint P Q (push (record α β) π) := by
  have he := (record_local α β).combine hπ
  rwa [ha.project,hb.project] at he

theorem fine (ha : Split p α P r) (hb : Split q β Q s)
    (hk : Local r s K) (hw : Joint P Q w) : Joint p q (push K w) := by
  have he := hk.combine hw
  rwa [ha.restore,hb.restore] at he

def roundTrip (α : X → I) (β : Y → J) (K : I × J → X × Y → ℝ)
    (π : X × Y → ℝ) := push K (push (record α β) π)

theorem Factors.preserved {π : X × Y → ℝ} (ha : Split p α P r) (hb : Split q β Q s)
    (hk : Local r s K) (hf : Factors p q α β f) (hπ : Joint p q π) :
    mean (roundTrip α β K π) f = mean π f := by
  obtain ⟨g,hg⟩ := hf
  rw [roundTrip,integrate,hk.pull_eq ha hb hg,integrate,record_pull]
  symm
  apply mean_eq hπ.nn
  exact fun ⟨x,y⟩ hz => hg x y (hz.trans_le (hπ.le_row x y)) (hz.trans_le (hπ.le_col x y))

theorem section_law (ha : Split p α P r) (hb : Split q β Q s) (hk : Local r s K)
    (w : I × J → ℝ) : push (record α β) (push K w) = w := by
  ext t
  have eq (μ : I × J → ℝ) : mean μ (point t) = μ t := by simp [mean,point,mul_ite]
  rw [← eq (push _ (push K w)),integrate,integrate,hk.pull_eq ha hb (g := point t),eq]
  intro x y _ _
  rw [record_pull]

end

end Mettapedia.Combinatorics.WitnessRigidity.KernelLift
