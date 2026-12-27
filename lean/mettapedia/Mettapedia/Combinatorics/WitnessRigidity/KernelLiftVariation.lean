import Mettapedia.Combinatorics.WitnessRigidity.KernelLiftPlan

/-!
# Every coupling has the same price exactly for additive tables on the support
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

def Full {X : Type*} (p : X → ℝ) := ∀ x, 0 < p x

def ConstantCost (p : X → ℝ) (q : Y → ℝ) (f : X × Y → ℝ) :=
  ∀ ⦃π ρ⦄, Joint p q π → Joint p q ρ → mean π f = mean ρ f

def Additive (f : X × Y → ℝ) :=
  ∃ (a : X → ℝ) (b : Y → ℝ), ∀ x y, f (x,y) = a x + b y

def cross (x u : X) (y v : Y) :=
  fun z : X × Y => (point x z.1 - point u z.1) * (point y z.2 - point v z.2)

theorem cross_cost (x u : X) (y v : Y) :
    mean (cross x u y v) f = f (x,y) - f (x,v) - (f (u,y) - f (u,v)) := by
  simp [mean,cross,sub_mul,mul_sub,sum_sub_distrib,Fintype.sum_prod_type,point,ite_mul,mul_ite]
  ring

theorem cross_plan {w' : X × Y → ℝ} (h : Joint p q w') (x u : X) (y v : Y) (t : ℝ)
    (hn : ∀ z, 0 ≤ (w' + t • cross x u y v) z) :
    Joint p q (w' + t • cross x u y v) := by
  refine ⟨hn,fun i => ?_,fun j => ?_⟩
  · simp only [cross,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,h.row]
    rw [← mul_sum,← mul_sum,sum_sub_distrib]
    simp [point]
  · simp only [cross,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,h.col]
    rw [← mul_sum,← sum_mul,sum_sub_distrib]
    simp [point]

theorem wiggle {D : Type*} [Fintype D] {v : D → ℝ} (hv : Full v) (g : D → ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ x, 0 ≤ (v + t • g) x := by
  cases isEmpty_or_nonempty D with
  | inl he => exact ⟨1,one_pos,fun x => (he.false x).elim⟩
  | inr he =>
    let step (x) := v x / (|g x|+1)
    obtain ⟨i,_,hi⟩ := exists_min_image univ step univ_nonempty
    have hs : 0 < step i := div_pos (hv i) (by positivity)
    refine ⟨step i,hs,fun x => ?_⟩
    have ht := (le_div_iff₀ (by positivity : 0 < |g x|+1)).mp (hi x (mem_univ _))
    change 0 ≤ v x + step i * g x
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs (g x)) hs.le]

theorem ConstantCost.square (hp : Law p) (hq : Law q) (ha : Full p) (hb : Full q)
    (h : ConstantCost p q f) (x u : X) (y v : Y) :
    f (x,y) - f (x,v) = f (u,y) - f (u,v) := by
  let w : X × Y → ℝ := fun z => p z.1 * q z.2
  have hw : Joint p q w := independent hp hq
  have hs : Full w := fun z => mul_pos (ha z.1) (hb z.2)
  obtain ⟨t,ht,hn⟩ := wiggle hs (cross x u y v)
  have he := h (cross_plan hw x u y v t hn) hw
  have hr := ConditionalGrid.avg w (cross x u y v) f 1 t
  rw [one_smul,he,one_mul,cross_cost] at hr
  exact sub_eq_zero.mp ((mul_eq_zero.mp (add_left_cancel (hr.symm.trans (add_zero _).symm))).resolve_left ht.ne')

theorem constant_iff (hp : Law p) (hq : Law q) (ha : Full p) (hb : Full q) :
    ConstantCost p q f ↔ Additive f := by
  constructor
  · intro h
    obtain ⟨u,_⟩ := show ∃ u, 0 < p u from by
      by_contra! hn
      exact one_pos.not_ge (hp.total ▸ sum_nonpos (fun x _ => hn x))
    obtain ⟨v,_⟩ := show ∃ v, 0 < q v from by
      by_contra! hn
      exact one_pos.not_ge (hq.total ▸ sum_nonpos (fun y _ => hn y))
    refine ⟨fun x => f (x,v), fun y => f (u,y) - f (u,v),fun x y => ?_⟩
    linarith [h.square hp hq ha hb x u y v]
  · rintro ⟨a,b,he⟩ π ρ hπ hρ
    have hh : f = (fun z => a z.1) + (fun z => b z.2) := funext fun _ => he _ _
    rw [hh,mean_add,mean_add,hπ.left,hπ.right,hρ.left,hρ.right]

end

end Mettapedia.Combinatorics.WitnessRigidity.KernelLift
