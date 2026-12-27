import Mettapedia.Combinatorics.WitnessRigidity.KernelLiftSection

/-!
# Exact cost of forgetting hidden correlations at a single threshold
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

/-- The interaction is visible. The separate unary terms need not be. -/
def Visible (α : X → I) (β : Y → J) (f : X × Y → ℝ) :=
  ∃ (g : I × J → ℝ) (a : X → ℝ) (b : Y → ℝ),
    ∀ x y, f (x,y) = g (α x,β y) + (a x + b y)

theorem Visible.preserve (ha : Split p α P r) (hb : Split q β Q s) (hk : Local r s K)
    (hf : Visible α β f) {π : X × Y → ℝ} (hπ : Joint p q π) :
    mean (roundTrip α β K π) f = mean π f := by
  obtain ⟨g,a,b,hg⟩ := hf
  let c := fun z : X × Y => g (α z.1,β z.2)
  have he : f = c + ((fun z => a z.1) + (fun z => b z.2)) := funext fun _ => hg _ _
  have hv : Factors p q α β c := ⟨g,fun _ _ _ _ => rfl⟩
  have hw : Joint p q (roundTrip α β K π) := fine ha hb hk (coarse ha hb hπ)
  simp only [he,mean_add,hv.preserved ha hb hk hπ,hw.left,hw.right,hπ.left,hπ.right]

theorem Visible.keeps (ha : Split p α P r) (hb : Split q β Q s) (hk : Local r s K)
    (hf : Visible α β f) : Keeps p q α β K f :=
  fun _ hπ h => (hf.preserve ha hb hk hπ).trans_le h

theorem visible_of_zero (hl : Law p) (hr : Law q) (hp : Full p) (hq : Full q)
    (hc : ZeroForAll p q (f - correction α β K f)) : Visible α β f := by
  obtain ⟨a,b,he⟩ := (constant_iff hl hr hp hq).mp hc.fixed
  refine ⟨pull K f,a,b,fun x y => ?_⟩
  specialize he x y
  rw [Pi.sub_apply,correction,record_pull] at he
  exact (sub_eq_iff_eq_add'.mp he)

theorem decompose (ha : Split p α P r) (hb : Split q β Q s) (hk : Local r s K)
    (hp : Full p) (hq : Full q) (hm : Straddles P Q (pull K f)) (hi : InteriorPoint P Q K) :
    Keeps p q α β K f ↔ Visible α β f := by
  refine ⟨fun h => ?_,Visible.keeps ha hb hk⟩
  have hc : ZeroForAll p q (f - correction α β K f) := by
    intro π hπ
    rw [mean_sub,correct,(strong ha hb hk hm hi).mp h hπ,sub_self]
  exact visible_of_zero ha.marginal hb.marginal hp hq hc

theorem Split.same_cell (ha : Split p α P r) (hp : Full p) (x : X) : 0 < r (α x) x := by
  have hh := ha.joint_mass (α x) x
  rw [ite_eq_left rfl] at hh
  exact pos_of_mul_pos_right (hh.trans_gt (hp x)) (ha.full _).le

theorem interior_product (ha : Split p α P r) (hb : Split q β Q s)
    (hp : Full p) (hq : Full q) : InteriorPoint P Q (product r s) := by
  refine ⟨_,independent ha.law hb.law,?_⟩
  rintro ⟨x,y⟩
  refine sum_pos' ?_ ⟨(α x,β y),mem_univ _,?_⟩
  · intro z _
    exact mul_nonneg (mul_nonneg (ha.full _).le (hb.full _).le)
      (mul_nonneg ((ha.localLaw _).nn x) ((hb.localLaw _).nn y))
  · exact mul_pos (mul_pos (ha.full _) (hb.full _))
      (mul_pos (ha.same_cell hp x) (hb.same_cell hq y))

theorem independent_iff (ha : Split p α P r) (hb : Split q β Q s)
    (hp : Full p) (hq : Full q) (hm : Straddles P Q (pull (product r s) f)) :
    Keeps p q α β (product r s) f ↔ Visible α β f :=
  decompose ha hb (product_local ha.localLaw hb.localLaw) hp hq hm (interior_product ha hb hp hq)

end

end Mettapedia.Combinatorics.WitnessRigidity.KernelLift
