import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportBridge

/-!
# A common denominator for all boundary masses clears all the flows of a rigid family
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
open Finset
open scoped Classical
variable {E Z I : Type*} [Fintype E] [Fintype Z] [Fintype I]
variable {a b : E → Z} {L : Z → Prop} {u : I × E → ℝ} {w : Z → ℝ}
variable {m : ℕ}

omit [Fintype I] [Fintype E] in
theorem grid.balance {v : Z → ℝ} (h : grid m v) (f : Z → Z) :
    grid m (balance f v) := by
  choose c hc using h
  intro t
  refine ⟨∑ z, if f z = t then c z else 0,?_⟩
  simp [RationalTransport.balance,mul_sum,mul_ite,hc]

omit [Fintype I] in
theorem Forest.integral {x : E → ℝ} (h : Forest a b x) (hg : grid m (net a b x)) :
    grid m x := by
  intro e
  by_cases he : x e = 0
  · exact ⟨0,by simp [he]⟩
  let f := label a b (omitEdge x e)
  have hn : f (a e) ≠ f (b e) := h.bridge he
  have hh : balance f (net a b x) (f (a e)) = x e := by
    rw [balance_net,sum_eq_single e]
    · simp [unitAt,Ne.symm hn]
    · intro j _ hj
      by_cases hz : x j = 0
      · simp [hz]
      have heq : f (a j) = f (b j) :=
        linked (u := omitEdge x e) (by simp [omitEdge,Ne.symm hj,hz])
      rw [heq,sub_self,mul_zero]
    · simp
  simpa only [hh] using hg.balance f (f (a e))

theorem Rigid.precision [Nonempty I] (h : Rigid a b u L) (hu : Family a b L u w) :
    ∃ m : ℕ, 0 < m ∧ m ≤ ceiling I Z ∧ grid m w ∧ grid m u := by
  obtain ⟨m,hm,hk,hg⟩ := RationalTransport.precision h.fixed hu.total hu.flow
  refine ⟨m,hm,hk,hg,?_⟩
  rintro ⟨i,e⟩
  exact (h.forest i).integral (m := m) (by rw [hu.flow]; exact hg) e

end Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
