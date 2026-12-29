import MettapediaFourColor.StraightRelayEndpoints
import MettapediaFourColor.StraightPoleOctagon
import MettapediaFourColor.LocalPortTernaryEveryOtherNine

/-! # Spacing on a nonagon and in longer cyclic lists -/

namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Dual.Moment Port.Wheel.Parallel ExceptionalCoreCollision
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y z a b c e t p q r s : W} [Fintype W]
  (geo : WheelGeometricDomain.Data R) (h : StripRules R)

namespace Relay

open Port.Wheel Ternary

theorem binary {d : ℕ} [NeZero d] (f : Fin d → ℕ)
    (pair : ∀ i, f i + f (i + 1) ≤ 1) :
    2 * ∑ i, f i ≤ d := by
  have t := Finset.sum_le_sum (s := Finset.univ) fun i _ => pair i
  have shift : (∑ i, f (i + 1)) = ∑ i, f i := Equiv.sum_comp (Equiv.addRight (1 : Fin d)) f
  rw [Finset.sum_add_distrib,shift,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul] at t
  omega

/-- Four separated marks in seven places have to alternate. If
that never happens, summing over the nine seven-place windows
gives at most 27, so the number of marks is at most three. -/
theorem nine_count (f : Index 4 → ℕ) (pair : ∀ i, f i + f (i + 1) ≤ 1)
    (miss : ∀ i, f i = 1 → f (i + 2) = 1 → f (i + 4) = 1 → f (i + 6) = 1 → False) :
    ∑ i, f i ≤ 3 := by
  have step (i j : Index 4) : f (i+j) + f (i+(j+1)) ≤ 1 := by
    rw [← add_assoc]
    exact pair _
  have win (i : Index 4) : f (i + 0) + f (i + 1) + f (i + 2) + f (i + 3) +
      f (i + 4) + f (i + 5) + f (i + 6) ≤ 3 := by
    have e0 := step i 0
    have e1 := step i 1
    have e2 := step i 2
    have e3 := step i 3
    have e4 := step i 4
    have e5 := step i 5
    have e6 := step i 6
    have b := miss i
    norm_num at e0 e1 e2 e3 e4 e5 e6 ⊢
    by_contra! extra
    exact b (by omega) (by omega) (by omega) (by omega)
  have shift (j : Index 4) : (∑ i, f (i+j)) = ∑ i, f i := Equiv.sum_comp (Equiv.addRight j) f
  have t := Finset.sum_le_sum (s := Finset.univ) fun i _ => win i
  simp only [Finset.sum_add_distrib,shift,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul] at t
  omega

include geo
omit [Fintype W] in
theorem half [Finite W] (high : 7 ≤ G.degree a) :
    2 * (rim_fives G a).card ≤ 2 * (G.degree a / 2) + closePairs G a := by
  obtain ⟨x, e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
  let d : G.Dart := ⟨(a, x), e⟩
  let n := G.degree a - 5
  have num : G.degree d.fst = n + 5 := (Nat.sub_add_cancel (show 5 ≤ G.degree a by omega)).symm
  obtain ⟨l,r,k,u,v,_⟩ := ends geo d num
  have lu : 2 * ∑ i : Index n, l i ≤ n + 5 := binary l u
  have rv : 2 * ∑ i : Index n, r i ≤ n + 5 := binary r v
  change 2 * (rim_fives G d.fst).card ≤ 2 * (G.degree d.fst / 2) + closePairs G d.fst
  omega

include h in
theorem nine (size : G.degree a = 9) (low : ¬Touch G a) :
    2 * (rim_fives G a).card ≤ 6 + closePairs G a := by
  obtain ⟨x, e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
  let d : G.Dart := ⟨(a, x), e⟩
  have num : G.degree d.fst = 4+5 := size
  have small (i : Index 4) : G.degree (petal R d i) = 5 ∨ G.degree (petal R d i) = 6 := by
    have := geo.minimum_degree (petal R d i)
    have sm : ¬7 ≤ G.degree (petal R d i) := fun b => low ⟨_,petal_adjacent R d _,b⟩
    omega
  have miss (i : Index 4) (e0 : G.degree (petal R d i) = 5)
      (e2 : G.degree (petal R d (i+2)) = 5) (e4 : G.degree (petal R d (i+4)) = 5)
      (e6 : G.degree (petal R d (i+6)) = 5) : False := by
    apply h.bad a (by omega) low
    apply fit_rim geo everyOtherNine_order everyOtherNine_repair d num small (i + 6)
    have shape : ∀ j : Index 4, everyOtherNine.width j = 1 →
        j = 0 ∨ j = 2 ∨ j = 4 ∨ j = 6 := by decide +kernel
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases shape j hj with rfl|rfl|rfl|rfl
    · rwa [sub_zero]
    · rwa [show i+6-2 = i+4 by abel]
    · rwa [show i+6-4 = i+2 by abel]
    rwa [add_sub_cancel_right]
  obtain ⟨l,r,k,u,v,marks⟩ := ends geo d num
  have := nine_count l u fun i r s t p =>
    miss i (marks _ (.inl r)) (marks _ (.inl s)) (marks _ (.inl t)) (marks _ (.inl p))
  have := nine_count r v fun i r s t p =>
    miss i (marks _ (.inr r)) (marks _ (.inr s)) (marks _ (.inr t)) (marks _ (.inr p))
  change 2 * (rim_fives G d.fst).card ≤ 6 + closePairs G d.fst
  omega

end Relay
end
end FourColor.Augment.Local.Straight.Surround
