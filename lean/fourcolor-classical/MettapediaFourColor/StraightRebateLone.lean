import MettapediaFourColor.StraightRebateBinary

/-!
# Interpreting the binary price tests around a lone high vertex
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction hiding none
open Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

open View

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}


open Incidence

variable (h : LastRules R) (d : G.Dart) (num : G.degree d.fst = n + 5)
  (high : 7 ≤ G.degree d.fst) (alone : ¬Touch G d.fst)
include geo h num high alone

theorem not_crowded (small : n + 5 ≤ 9) :
    Transfer.crowded (flags (n := n) (rowTier R d)) = false := by
  have t := small_lone geo h high (num.symm ▸ small) alone
  let c (v) : ℕ := if G.degree v = 5 then 1 else 0
  have read := sum_petals d num geo.cyclic c
  have m : (rim_fives G d.fst).card = ∑ i : Index n, c (petal R d i) := by
    refine Eq.trans ?_ read
    unfold c
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    rfl
  have r : (∑ i, if flags (n := n) (rowTier R d) i then 0 else 1) ≤
      ∑ i : Index n, c (petal R d i) := by
    refine le_trans ?_ (Equiv.sum_comp (Equiv.neg _)
      (fun k => c (petal R d k))).le
    apply Finset.sum_le_sum
    intro i _
    change _ ≤ c (places R d i)
    simp [flags,c,rowTier,(tier_of (geo.minimum_degree _)).1]
  rw [m,num] at t
  unfold Transfer.crowded
  exact decide_eq_false (by omega)

theorem not_covered {w : ℕ} [NeZero w] (cs : List (Template n w)) :
    Transfer.covered cs (flags (n := n) (rowTier R d)) = false := by
  have deny (C : Template n w) : ¬ Transfer.across C (flags (n := n) (rowTier R d)) := by
    intro test
    obtain ⟨k,hit⟩ := of_decide_eq_true test
    refine h.bad _ high alone (fit_rim geo C.numbered C.win d num ?_ (-k) ?_)
    · intro i
      have := geo.minimum_degree (petal R d i)
      have bound : G.degree (petal R d i) ≤ 6 :=
        le_of_not_gt fun b => alone ⟨_,petal_adjacent R d _,b⟩
      omega
    intro i hi
    rw [show -k-i = -(k+i) by abel]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change G.degree (places R d (k+i)) = 5
    simpa [flags,rowTier,(tier_of (geo.minimum_degree _)).1] using hit i hi
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨c,_,b⟩ := List.any_eq_true.mp hit
  exact (Bool.or_eq_true _ _ |>.mp b).elim (deny c) (deny c.mirror)


theorem lone_bound (small : G.degree d.fst ≤ 10) :
    plain (n := n) (rowTier R d) ≤ 3840 * ((G.degree d.fst : ℤ) - 6) + 3288 := by
  let f : Index n → ℕ := rowTier R d
  have low (i) : f i = 5 ∨ f i = 6 := by
    have ub : ¬7 ≤ G.degree (places R d i) := fun q => alone ⟨_,petal_adjacent R d _,q⟩
    have t := geo.minimum_degree (places R d i)
    rcases (by omega : G.degree (places R d i) = 5 ∨ G.degree (places R d i) = 6) with a|a
    · exact .inl ((tier_of t).1.mpr a)
    exact .inr ((tier_of t).2.1.mpr a)
  obtain ⟨c,read⟩ := Surround.read_row low
  rw [num]
  change plain f ≤ _
  rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) with rfl|rfl|rfl|rfl
  · have eq : ![readFlag (c 0),readFlag (c 1),readFlag (c 2),readFlag (c 3),
          readFlag (c 4),readFlag (c 5),readFlag (c 6)] = f := by
      funext i
      fin_cases i <;> exact read _
    have test := alone7 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6)
    dsimp only at test
    rw [eq] at test
    exact test (not_crowded geo h d num high alone (by decide))
  · have eq : ![readFlag (c 0),readFlag (c 1),readFlag (c 2),readFlag (c 3),
          readFlag (c 4),readFlag (c 5),readFlag (c 6),readFlag (c 7)] = f := by
      funext i
      fin_cases i <;> exact read _
    have test := alone8 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7)
    dsimp only at test
    rw [eq] at test
    exact test (not_crowded geo h d num high alone (by decide))
  · have eq : ![readFlag (c 0),readFlag (c 1),readFlag (c 2),readFlag (c 3),
          readFlag (c 4),readFlag (c 5),readFlag (c 6),readFlag (c 7),readFlag (c 8)] = f := by
      funext i
      fin_cases i <;> exact read _
    have test := alone9 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8)
    dsimp only at test
    rw [eq] at test
    exact test (not_crowded geo h d num high alone (by decide))
  · have eq : ![readFlag (c 0),readFlag (c 1),readFlag (c 2),readFlag (c 3),
          readFlag (c 4),readFlag (c 5),readFlag (c 6),readFlag (c 7),readFlag (c 8),
          readFlag (c 9)] = f := by
      funext i
      fin_cases i <;> exact read _
    have test := alone10 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9)
    dsimp only at test
    rw [eq] at test
    exact test (not_covered geo h d num high alone book10)

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
