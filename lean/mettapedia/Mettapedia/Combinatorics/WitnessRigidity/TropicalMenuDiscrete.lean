import Mettapedia.Combinatorics.WitnessRigidity.TropicalMenuModel

/-!
# Rounding row shifts simultaneously at a positive assignment margin
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TropicalMenu
open Finset Priced SpokeFit PatternRate CostDual
open scoped Classical

variable {I W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w : I → W} {x : I → X} {q : I → ℝ} {ε : ℝ} {n m k : ℕ}
variable [Fintype I]

theorem grid (q : I → ℝ) (h : 0 < ε) :
    ∃ (a : ℝ) (k : ℕ) (c : I → Fin (k+1)), ∀ i,
      (c i).val * ε ≤ q i - a ∧ q i - a < (c i).val * ε + ε := by
  obtain ⟨a,low⟩ := (Set.finite_range q).bddBelow
  let f (i) := ⌊(q i - a)/ε⌋₊
  obtain ⟨k,up⟩ := (Set.finite_range f).bddAbove
  refine ⟨a,k,fun i => ⟨f i,Nat.lt_succ_of_le (up (Set.mem_range_self i))⟩,fun i => ?_⟩
  have pos := div_nonneg (sub_nonneg.mpr (low (Set.mem_range_self i))) h.le
  have e := (div_lt_iff₀ h).mp (Nat.lt_floor_add_one ((q i - a)/ε))
  rw [add_mul,one_mul] at e
  exact ⟨(le_div_iff₀ h).mp (Nat.floor_le pos),e⟩

theorem Minor.discrete (a : Minor R p w x) :
    ∃ (ε : ℝ) (k : ℕ) (c : I → Fin (k+1)), 0 < ε ∧
      Local R p w x (fun i => (c i).val * ε) := by
  obtain ⟨e,q,pos,le⟩ := a.gap
  obtain ⟨u,k,c,fit⟩ := grid q pos
  refine ⟨e,k,c,pos,a.1,fun i j r ne => ?_⟩
  linarith [(fit i).1, (fit j).2, le i j r ne]

/-- At zero cost a strict adjustment is exactly a triangular order. -/
theorem Minor.zero (a : Minor R (fun _ _ => 0) w x) [Fintype W] :
    Triangular R univ (Fintype.card I) := by
  obtain ⟨q,h⟩ := minor_iff.mp a
  have pat : Pattern R univ w x (fun i j => q i ≤ q j) := by
    refine ⟨h.rows,fun _ => mem_univ _,a.1,fun i j le e => ?_⟩
    by_contra ne
    exact le.not_gt (by simpa using h.2 j _ e ne)
  obtain ⟨c,m⟩ := pat.realize
  exact triangular_of_le m

end Mettapedia.Combinatorics.WitnessRigidity.TropicalMenu
