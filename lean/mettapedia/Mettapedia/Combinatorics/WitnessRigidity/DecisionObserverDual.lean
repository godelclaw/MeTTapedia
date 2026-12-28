import Mettapedia.Combinatorics.WitnessRigidity.DecisionObserverModel

/-!
# Finite prices are complete even for an infinite set of requests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DecisionObserver
open Finset JointTest
open scoped Classical

variable {I X Y Z A : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype A] [Nonempty A]

noncomputable section

variable {B : I → X → A → ℝ} {C : I → Y → A → ℝ} {D : I → Z → A → ℝ}
  {t p ε δ : I → ℝ} {s : Finset I}

theorem Meets.upper (h : Meets B t) (s : Finset I) (hp : ∀ i, 0 ≤ p i) :
    cost s p t ≤ value B s p := by
  obtain ⟨q,hq,ht⟩ := h
  have he : cost s p (fun i => mean q (fun f => payoff B f i)) =
      mean q (fun f => cost s p (payoff B f)) := by
    simp only [cost,mean,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
  calc
    _ ≤ cost s p (fun i => mean q (fun f => payoff B f i)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ht i) (hp i)
    _ = _ := he
    _ ≤ mean q (fun _ => value B s p) :=
      sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (bound B s p f) (hq.nn f)
    _ = _ := mean_const hq _

theorem meets_iff : Meets B t ↔
    ∀ s p, (∀ i, 0 ≤ p i) → cost s p t ≤ value B s p := by
  refine ⟨fun h s _ => h.upper s,fun h => ?_⟩
  let loss (i : I) (f : X → A) := t i - payoff B f i
  have hm : ∀ g, Mix loss g → ∃ f, g f ≤ 0 := by
    rintro g ⟨s,w,hw,_,hg⟩
    obtain ⟨f,hf⟩ := attained B s w
    refine ⟨f,?_⟩
    rw [← hg]
    simp only [loss,mul_sub,sum_sub_distrib]
    exact sub_nonpos.mpr ((h s w hw).trans_eq hf.symm)
  obtain ⟨q,hq,ht⟩ := (law_iff loss).mpr hm
  refine ⟨q,hq,fun i => ?_⟩
  have hi := ht i
  simp only [loss,mul_sub,sum_sub_distrib,← sum_mul,hq.total,one_mul] at hi
  exact sub_nonpos.mp hi

/-- Each simultaneous guarantee may use its own replacement policy. -/
def Transfers (B : I → X → A → ℝ) (C : I → Y → A → ℝ) (ε : I → ℝ) :=
  ∀ t, Meets B t → Meets C (t - ε)

theorem transfer_iff : Transfers B C ε ↔
    ∀ s p, (∀ i, 0 ≤ p i) → value B s p ≤ value C s p + cost s p ε := by
  have he (t : I → ℝ) (s : Finset I) (p : I → ℝ) :
      cost s p (t - ε) = cost s p t - cost s p ε := by
    simp [cost,mul_sub,sum_sub_distrib]
  constructor
  · intro h s p hp
    obtain ⟨f,hf⟩ := attained B s p
    have hh := (h _ (pure B f)).upper s hp
    rwa [he,hf,sub_le_iff_le_add] at hh
  intro h t ht
  apply meets_iff.mpr
  intro s p hp
  rw [he,sub_le_iff_le_add]
  exact (ht.upper s hp).trans (h s p hp)

omit [Nonempty A] in
theorem Transfers.chain (h : Transfers B C ε) (k : Transfers C D δ) :
    Transfers B D (ε + δ) := by
  intro t ht
  rw [← sub_sub]
  exact k _ (h _ ht)

end

end Mettapedia.Combinatorics.WitnessRigidity.DecisionObserver
