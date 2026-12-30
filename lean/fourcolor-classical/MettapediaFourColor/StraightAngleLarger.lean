import MettapediaFourColor.StraightAngleRows

/-!
# The eight and nine cases
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

variable {a : W}
variable (h : Guards R) (high : 7 ≤ G.degree a)
include geo h high

theorem eight_offer_alone (eight : G.degree a = 8) (lone : ¬Touch G a) : offer R a ≤ 120 := by
  by_contra! breach
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
  let d : G.Dart := ⟨(a,x),e⟩
  have low (i : Index 3) : G.degree (petal R d i) = 5 ∨ G.degree (petal R d i) = 6 := by
    have ub : ¬7 ≤ G.degree (petal R d i) := fun q => lone ⟨_,petal_adjacent R d _,q⟩
    have := geo.minimum_degree (petal R d i)
    omega
  let f : Index 3 → ℕ := rowTier R d
  have small (i) : f i = 5 ∨ f i = 6 :=
    (low (-i)).imp (tier_of (geo.minimum_degree _)).1.mpr (tier_of (geo.minimum_degree _)).2.1.mpr
  obtain ⟨c,read⟩ := read_row small
  have shape : ![readFlag (c 0),readFlag (c 1),readFlag (c 2),readFlag (c 3),
      readFlag (c 4),readFlag (c 5),readFlag (c 6),readFlag (c 7)] = f := by
    simp only [read]
    funext i
    fin_cases i <;> rfl
  have test := eight_check (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7)
  dsimp only at test
  rw [shape] at test
  have hit := test (breach.trans_eq (offer_row geo d (n := 3) eight))
  apply h.bad a high lone
  simp only [Marks,f,rowTier,(tier_of (geo.minimum_degree _)).1] at hit
  rcases hit with m|m|m|m|m|m|m|m
  · exact marked_fit geo mirrorEight_order mirrorEight_repair d eight low m
  · exact marked_fit geo splitEight_order splitEight_repair d eight low m
  · exact marked_fit geo alternatingEight_order alternatingEight_repair d eight low m
  · exact marked_fit geo offsetEight_order offsetEight_repair d eight low m
  · exact marked_fit geo everyOtherEight_order everyOtherEight_repair d eight low m
  · exact marked_fit geo distantEight_order distantEight_repair d eight low m
  · exact marked_fit geo pairedShort_order pairedShort_repair d eight low m
  exact marked_fit geo pairedLong_order pairedLong_repair d eight low m

theorem eight_offer_marked (eight : G.degree a = 8) (unique : ¬JointAt G a) :
    offer R a ≤ 120 := by
  by_contra! breach
  by_cases touch : Touch G a
  case neg => exact breach.not_ge (eight_offer_alone geo h high eight touch)
  obtain ⟨x,e,big⟩ := touch
  obtain ⟨d,hd,last⟩ := expose (n := 3) (R := R) e.symm
  subst a
  let f : Index 3 → ℕ := rowTier R d
  let c (i) := decide (f i = 5)
  have small (i : Index 3) (ne : i ≠ 7) :
      G.degree (places R d i) = 5 ∨ G.degree (places R d i) = 6 := by
    have b : ¬7 ≤ G.degree (places R d i) := by
      intro q
      refine unique ⟨_,_,?_,petal_adjacent R d _,q,e,big⟩
      intro eq
      exact ne (neg_injective (petal_injective R d geo.cyclic (n := 3) eight
        (show petal R d (-i) = petal R d (-(7 : Index 3)) from eq.trans last.symm)))
    have := geo.minimum_degree (places R d i)
    omega
  have read (i : Index 3) (ne : i ≠ 7) : readFlag (c i) = f i := by
    have t := tier_of (geo.minimum_degree (places R d i))
    have low : f i = 5 ∨ f i = 6 := (small i ne).imp t.1.mpr t.2.1.mpr
    rcases low with u|u <;> simp [readFlag,c,u]
  have shape : ![readFlag (c 0),readFlag (c 1),readFlag (c 2),readFlag (c 3),
      readFlag (c 4),readFlag (c 5),readFlag (c 6),7] = f := by
    funext i
    fin_cases i <;> try exact read _ (by decide)
    exact ((tier_of (geo.minimum_degree (places R d (7 : Index 3)))).2.2.mpr
      (show 7 ≤ G.degree (petal R d (-Arc.last 3)) by rwa [last])).symm
  have test := marked_check (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6)
  dsimp only at test
  rw [shape] at test
  have hit := test (breach.trans_eq (offer_row geo d (n := 3) eight))
  have low : G.degree d.snd ≤ 6 :=
    (small 0 (by decide)).elim (fun k => k.le.trans (by decide)) Eq.le
  simp only [tripleEnds,eightGaps,longPass,splitPass,f,rowTier,(tier_of (geo.minimum_degree _)).1,
    (tier_of (geo.minimum_degree _)).2.1] at hit
  rcases hit with ⟨j,w⟩|u|v|w
  · exact h.shut (two_runs_window geo d eight j w)
  · exact h.closed d eight low (eightGaps_open u)
  · exact h.closed d eight low (longPass_open v)
  exact h.closed d eight low (splitPass_open w)

theorem nine_offer_alone (nine : G.degree a = 9) (lone : ¬Touch G a) : offer R a ≤ 160 := by
  by_contra! breach
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
  let d : G.Dart := ⟨(a,x),e⟩
  have low (i : Index 4) : G.degree (petal R d i) = 5 ∨ G.degree (petal R d i) = 6 := by
    have ub : ¬7 ≤ G.degree (petal R d i) := fun q => lone ⟨_,petal_adjacent R d _,q⟩
    have := geo.minimum_degree (petal R d i)
    omega
  let f : Index 4 → ℕ := rowTier R d
  have small (i) : f i = 5 ∨ f i = 6 :=
    (low (-i)).imp (tier_of (geo.minimum_degree _)).1.mpr (tier_of (geo.minimum_degree _)).2.1.mpr
  obtain ⟨c,read⟩ := read_row small
  have shape : ![readFlag (c 0),readFlag (c 1),readFlag (c 2),readFlag (c 3),
      readFlag (c 4),readFlag (c 5),readFlag (c 6),readFlag (c 7),readFlag (c 8)] = f := by
    simp only [read]
    funext i
    fin_cases i <;> rfl
  have test := nine_check (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8)
  dsimp only at test
  rw [shape] at test
  have hit := test (breach.trans_eq (offer_row geo d (n := 4) nine))
  apply h.bad a high lone
  simp only [Marks,f,rowTier,(tier_of (geo.minimum_degree _)).1] at hit
  rcases hit with m|m|m|m|m
  · exact marked_fit geo splitNine_order splitNine_repair d nine low m
  · exact marked_fit geo tripleNine_order tripleNine_repair d nine low m
  · exact marked_fit geo everyOtherNine_order everyOtherNine_repair d nine low m
  · exact marked_fit geo pairedNear_order pairedNear_repair d nine low m
  exact marked_fit geo pairedFar_order pairedFar_repair d nine low m


theorem full_offer (big : 8 ≤ G.degree a) :
    offer R a ≤ 40 * ((G.degree a : ℤ) - 5) := by
  by_cases eight : G.degree a = 8 ∧ largeDegree G a < 2
  · have := eight_offer_marked geo h high eight.1 (mt joint_iff.mpr (not_le.mpr eight.2))
    omega
  by_cases nine : G.degree a = 9 ∧ largeDegree G a = 0
  · have := nine_offer_alone geo h high nine.1 (mt large_iff.mpr (by omega))
    omega
  have := offer_bulk geo high
  omega

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle
