import Mettapedia.Combinatorics.WitnessRigidity.LinearBudgetPair

/-!
# Three regimes for preservation of a fixed threshold
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LinearBudget
open Finset JointTest
open scoped Classical

variable {I X : Type*} [Fintype X]

noncomputable section

variable {Y : Type*} [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π ρ : X × Y → ℝ}
variable {f : X × Y → ℝ} {T : X × Y → Prop}

/-- An additive lower bound tight on all selected entries. -/
def Tight (T : X × Y → Prop) (f : X × Y → ℝ) :=
  ∃ (a : X → ℝ) (b : Y → ℝ), (∀ x y, a x + b y ≤ f (x,y)) ∧
    ∀ x y, T (x,y) → a x + b y = f (x,y)

def Positive (T : X × Y → Prop) (f : X × Y → ℝ) :=
  ∃ (a : X → ℝ) (b : Y → ℝ), (∀ x y, a x + b y ≤ f (x,y)) ∧
    ∀ x y, T (x,y) → 0 ≤ a x + b y ∧ (0 < f (x,y) → 0 < a x + b y)

theorem Tight.passes (h : Tight T f) : Passes T f := by
  obtain ⟨a,b,ha,hb⟩ := h
  exact passes_iff.mpr ⟨1,a,b,zero_le_one,fun x y => (ha x y).trans_eq (one_mul _).symm,
    fun x y ht => (hb x y ht).ge⟩

theorem mixed (hp : ∃ z, T z ∧ 0 < f z) (hn : ∃ z, T z ∧ f z < 0) :
    Passes T f ↔ Tight T f := by
  refine ⟨fun h => ?_,Tight.passes⟩
  obtain ⟨l,a,b,hl,ha,hb⟩ := passes_iff.mp h
  have he (x y) (ht : T (x,y)) := (hb x y ht).trans (ha x y)
  obtain ⟨⟨x,y⟩,ht,h₁⟩ := hp
  obtain ⟨⟨u,v⟩,hs,h₂⟩ := hn
  have h₃ : l = 1 := by
    have hu := nonpos_of_mul_nonpos_left
      (show (1-l)*f (x,y) ≤ 0 by linarith [he x y ht]) h₁
    have hv := nonpos_of_mul_nonpos_left
      (show (l-1)*(-f (u,v)) ≤ 0 by linarith [he u v hs]) (neg_pos.mpr h₂)
    linarith
  subst l
  simp only [one_mul] at ha
  exact ⟨a,b,ha,fun x y ht => le_antisymm (ha x y) (hb x y ht)⟩

theorem nonpositive (hn : ∀ z, T z → f z ≤ 0) : Passes T f := by
  apply passes_iff.mpr
  refine ⟨0,fun _ => 0,fun _ => 0,le_rfl,by simp,?_⟩
  exact fun x y ht => by simpa using hn (x,y) ht

theorem Positive.passes (h : Positive T f) : Passes T f := by
  obtain ⟨a,b,ha,hb⟩ := h
  let d (z : Subtype T) := a z.val.1 + b z.val.2
  have h₀ (z : Subtype T) : 0 ≤ d z := (hb _ _ z.property).1
  obtain ⟨l,hl,hf⟩ := one_price (a := d) (f := fun z => f z.val)
    (fun z hz => le_of_not_gt fun h => hz.not_gt ((hb _ _ z.property).2 h))
    (fun _ z _ hz => (hz.not_ge (h₀ z)).elim)
  apply passes_iff.mpr
  refine ⟨l,fun x => l*a x,fun y => l*b y,hl,?_,?_⟩
  · intro x y
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (ha x y) hl
  · intro x y ht
    rw [← mul_add]
    exact hf ⟨(x,y),ht⟩

theorem nonnegative (hn : ∀ z, T z → 0 ≤ f z) (hp : ∃ z, T z ∧ 0 < f z) :
    Passes T f ↔ Positive T f := by
  refine ⟨fun h => ?_,Positive.passes⟩
  obtain ⟨l,a,b,hl,ha,hb⟩ := passes_iff.mp h
  obtain ⟨⟨x,y⟩,ht,h₁⟩ := hp
  have hh : 0 < l := lt_of_le_of_ne hl fun he => by
    have hu := (hb x y ht).trans (ha x y)
    rw [← he,zero_mul] at hu
    exact h₁.not_ge hu
  refine ⟨fun x => a x/l,fun y => b y/l,?_,?_⟩
  · intro x y
    rw [← add_div,div_le_iff₀ hh,mul_comm (f (x,y))]
    exact ha x y
  · intro x y hs
    rw [← add_div]
    exact ⟨div_nonneg ((hn _ hs).trans (hb x y hs)) hl,
      fun h₀ => div_pos (h₀.trans_le (hb x y hs)) hh⟩

/-- On a mixed support, one fixed passing threshold already forces
price improvement for every plan on that support. -/
theorem Tight.better (h : Tight T f) (hπ : Joint p q π) (hρ : Joint p q ρ)
    (ht : ∀ z, 0 < ρ z → T z) : mean ρ f ≤ mean π f := by
  obtain ⟨a,b,ha,hb⟩ := h
  let g (z : X × Y) := a z.1 + b z.2
  have hg (π) (h : Joint p q π) : mean π g = mean p a + mean q b :=
    (mean_add π (fun z => a z.1) (fun z => b z.2)).trans (congrArg₂ _ (h.left a) (h.right b))
  have he : mean ρ f = mean ρ g := by
    apply sum_congr rfl
    intro z _
    rcases (hρ.nn z).eq_or_lt with h|h
    · simp [← h]
    exact congrArg (ρ z * ·) (hb _ _ (ht z h)).symm
  rw [he,hg ρ hρ,← hg π hπ]
  exact mean_mono hπ.nn fun z => ha _ _

end

end Mettapedia.Combinatorics.WitnessRigidity.LinearBudget
