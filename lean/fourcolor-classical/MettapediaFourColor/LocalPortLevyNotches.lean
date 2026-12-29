import MettapediaFourColor.LocalPortLevySeven

/-! # Two exterior positions at an eight or a nine -/

namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
open SimpleGraph Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
open FourColor.Augment.Local.Port.Height.Flood (Fives)
open Straight.Surround Straight.Surround.LeafPay Wheel.Parallel Wheel.Parallel.Plate
open Curvature.Seam (Heavy Tips)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {s t : Finset W} {h p q x y z u v a b c e f j : W}
  [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
  {d : ℕ} [NeZero d] {r : Fin d → W}

open Wheel.Parallel.Junction (backRow)

def Broken (R : Data G) (s : Finset W) :=
  ∃ (h : W) (d : ℕ) (_ : NeZero d), G.degree h = d ∧
    ∃ r : Fin d → W, RimAt R h r ∧
      (((d = 8 ∨ d = 9) ∧ ∀ i, i ≠ 0 → i ≠ 4 → r i ∈ s) ∨
       ((d = 12 ∨ d = 13) ∧ ∀ i, i ≠ 0 → r i ∈ s))

variable [Fintype W]

include geo
theorem eight_pair {r : Fin 8 → W} (sub : s ⊆ Fives G)
    (clean : Curvature.Seam.Clear R s) (o : RimAt R h r) (d : G.degree h = 8)
    (l : r 0 ∉ s) (t : r 3 ∉ s) (m : ∀ i, i ≠ 0 → i ≠ 3 → r i ∈ s) :
    cost G s h ≤ 12 := by
  have a := m 1 (by decide) (by decide)
  have b := m 2 (by decide) (by decide)
  have one : bid G s h (r 1) = 0 := by
    refine eight_gap geo sub clean.localGaps o d l a b fun i u => m i ?_ ?_ <;>
      rintro rfl <;> contradiction
  have two : bid G s h (r 2) = 0 := by
    apply eight_gap (reflect_geo geo) sub clean.reverse (backRow o 3) d t b a
    intro i u
    apply m
    all_goals fin_cases i <;> first | contradiction | decide
  have pay := dimer geo o l t
  rw [eight_sum geo o,off l,last_off t,off t,last_off l]
  have x : edge G s h (r 4) (r 5) ≤ 4 := edge_le
  have y : edge G s h (r 5) (r 6) ≤ 4 := edge_le
  have z : edge G s h (r 6) (r 7) ≤ 4 := edge_le
  omega

theorem nine_pair {r : Fin 9 → W} (sub : s ⊆ Fives G)
    (clean : Curvature.Seam.Clear R s) (o : RimAt R h r) (d : G.degree h = 9)
    (l : r 0 ∉ s) (t : r 3 ∉ s) (m : ∀ i, i ≠ 0 → i ≠ 3 → r i ∈ s) :
    cost G s h ≤ 18 := by
  have a := m 1 (by decide) (by decide)
  have b := m 2 (by decide) (by decide)
  have one : bid G s h (r 1) = 1 := by
    refine nine_gap geo sub clean.localGaps o d l a b fun i u => m i ?_ ?_ <;>
      rintro rfl <;> contradiction
  have two : bid G s h (r 2) = 1 := by
    apply nine_gap (reflect_geo geo) sub clean.reverse (backRow o 3) d t b a
    intro i u
    apply m
    all_goals fin_cases i <;> first | contradiction | decide
  have pay := dimer geo o l t
  rw [nine_sum geo o,off l,last_off t,off t,last_off l]
  have x : edge G s h (r 4) (r 5) ≤ 4 := edge_le
  have y : edge G s h (r 5) (r 6) ≤ 4 := edge_le
  have z : edge G s h (r 6) (r 7) ≤ 4 := edge_le
  have w : edge G s h (r 7) (r 8) ≤ 4 := edge_le
  omega

variable [DecidableEq W]
theorem gaps_pair (num : G.degree h = d) (gap : (spokesIn G sᶜ h).card = 2) :
    ∃ r : Fin d → W, RimAt R h r ∧ ∃ i, i ≠ 0 ∧ r 0 ∉ s ∧ r i ∉ s ∧
      ∀ j, j ≠ 0 → j ≠ i → r j ∈ s := by
  obtain ⟨x,m,y,n,diff⟩ := Finset.one_lt_card.mp (show 1 < (spokesIn G sᶜ h).card by omega)
  obtain ⟨nx,hx⟩ := mem_spokesIn.mp m
  obtain ⟨ny,hy⟩ := mem_spokesIn.mp n
  obtain ⟨r,o,rfl⟩ := RimAt.around geo num hx
  obtain ⟨j,rfl⟩ := o.covers hy
  have eq : ({r 0,r j} : Finset W) = spokesIn G sᶜ h := by
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,m,n]
    simp [gap,diff]
  refine ⟨r,o,j,fun a => diff (congrArg r a.symm),Finset.mem_compl.mp nx,
    Finset.mem_compl.mp ny,?_⟩
  intro i t u
  by_contra v
  have mem : r i ∈ spokesIn G sᶜ h := mem_spokesIn.mpr ⟨Finset.mem_compl.mpr v,o.spoke i⟩
  rw [← eq,Finset.mem_insert,Finset.mem_singleton] at mem
  exact mem.elim (fun a => t (o.dist a)) (fun a => u (o.dist a))

omit geo [Fintype W] [DecidableEq W] [G.LocallyFinite] in
theorem swap (k : Fin d) (m : ∀ i : Fin d, i ≠ 0 → i ≠ k → r i ∈ s) :
    ∀ i : Fin d, i ≠ 0 → i ≠ -k → r (i+k) ∈ s := by
  intro i l u
  exact m _ (fun h => u (eq_neg_of_add_eq_zero_left h)) (fun h => l (add_right_cancel
    (by simpa using h : i + k = 0 + k)))

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
