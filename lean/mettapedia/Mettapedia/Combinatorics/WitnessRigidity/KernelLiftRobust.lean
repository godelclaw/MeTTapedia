import Mettapedia.Combinatorics.WitnessRigidity.KernelLiftVariation

/-!
# Exact fairness for all couplings of the observed laws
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

def ZeroForAll (p : X → ℝ) (q : Y → ℝ) (f : X × Y → ℝ) :=
  ∀ ⦃π⦄, Joint p q π → mean π f = 0

def tensor (a : X → ℝ) (b : Y → ℝ) (z : X × Y) := a z.1 * b z.2

def Flat (a : X → ℝ) := ∀ x u, a x = a u

theorem independent_mean (p a : X → ℝ) (q b : Y → ℝ) :
    mean (tensor p q) (tensor a b) = mean p a * mean q b := by
  simp only [mean,tensor,Fintype.sum_prod_type,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem ZeroForAll.fixed (h : ZeroForAll p q f) : ConstantCost p q f :=
  fun _ _ hπ hρ => (h hπ).trans (h hρ).symm

theorem rank_one (hp : Law p) (hq : Law q) (ha : Full p) (hb : Full q)
    {a : X → ℝ} {b : Y → ℝ} :
    ZeroForAll p q (tensor a b) ↔
      (mean p a = 0 ∨ mean q b = 0) ∧ (Flat a ∨ Flat b) := by
  constructor
  · intro h
    refine ⟨mul_eq_zero.mp ((independent_mean p a q b).symm.trans (h (independent hp hq))),?_⟩
    apply or_iff_not_imp_left.mpr
    intro hn
    obtain ⟨x,u,hu⟩ := not_forall.mp hn |>.imp fun _ h => not_forall.mp h
    intro y v
    have h₀ := h.fixed.square hp hq ha hb x u y v
    simp only [tensor] at h₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (a x-a u)*(b y-b v) = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr hu))
  · rintro ⟨hz,he⟩ π hπ
    have ht : Additive (tensor a b) := by
      rcases he with he|he
      · have : Nonempty X := by
          by_contra! h
          simpa using hp.total
        let u := Classical.choice this
        exact ⟨fun _ => 0,fun y => a u*b y,fun x y => by simp [tensor,he x u]⟩
      · have : Nonempty Y := by
          by_contra! h
          simpa using hq.total
        let v := Classical.choice this
        exact ⟨fun x => a x*b v,fun _ => 0,fun x y => by simp [tensor,he y v]⟩
    exact ((constant_iff hp hq ha hb).mpr ht hπ (independent hp hq)).trans
      ((independent_mean p a q b).trans (mul_eq_zero.mpr hz))

theorem window (hp : Law p) (hq : Law q) (ha : Full p) (hb : Full q)
    {a : X → ℝ} {V : Y → Prop} :
    ZeroForAll p q (tensor a (bit V)) ↔
      (∀ y, ¬ V y) ∨ (∀ y, V y) ∧ mean p a = 0 ∨ ∀ x, a x = 0 := by
  rw [rank_one hp hq ha hb]
  constructor
  · rintro ⟨hm,hf⟩
    apply or_iff_not_imp_left.mpr
    intro hv
    obtain ⟨v,hv⟩ := not_forall.mp hv |>.imp fun _ h => not_not.mp h
    have hu := hm.resolve_right fun h => ((event_zero hq.nn V).mp h.le v (hb v)) hv
    rcases hf with hf|hf
    · right
      intro x
      have hh : a = fun _ => a x := funext fun _ => hf _ _
      exact (mean_const hp _).symm.trans (by rw [← hh,hu])
    · left
      refine ⟨fun y => ?_,hu⟩
      by_contra hn
      have hh := hf y v
      norm_num [bit,hv,hn] at hh
  · rintro (hn|⟨hv,ha⟩|hz)
    · exact ⟨.inr (by simp [mean,bit,hn]),.inr (by simp [Flat,bit,hn])⟩
    · exact ⟨.inl ha,.inr (by simp [Flat,bit,hv])⟩
    · exact ⟨.inl (by simp [mean,hz]),.inl (by simp [Flat,hz])⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.KernelLift
