import MettapediaFourColor.StraightAngleEuler

/-!
# Equality at twelve large vertices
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

open EndCount (QuietWings)

/-- No slack is available on either type of vertex or on any edge. -/
structure Tight (R : Data G) : Prop where
  low : ∀ v, G.degree v ≤ 6 → net R v = if G.degree v = 5 then -40 else 0
  high : ∀ v, 7 ≤ G.degree v → net R v = 40 * ((G.degree v : ℤ) - 5)
  edge : ∀ d : G.Dart, entry R d + entry R d.symm = 0

include geo
theorem agree (h : Guards R) (mass : ∑ v, net R v = 0) (d : G.Dart) :
    entry R d + entry R d.symm = 0 := by
  let f (v w : W) := fromTo R v w + fromTo R w v
  have pos (v w : W) : 0 ≤ f v w := by
    by_cases a : G.Adj v w
    · simp only [f,fromTo,along,dite_eq_left a,dite_eq_left a.symm]
      exact edge geo h ⟨(v,w),a⟩
    simp [f,fromTo,along,a,mt Adj.symm a]
  have z : ∑ v, ∑ w, f v w = 0 := by
    simp only [f,Finset.sum_add_distrib]
    conv_lhs => rhs; rw [Finset.sum_comm]
    unfold net at mass
    rw [mass,zero_add]
  have a := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ =>
    Finset.sum_nonneg fun w _ => pos v w)).mp z d.fst (Finset.mem_univ _)
  have b := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => pos d.fst w)).mp a
    d.snd (Finset.mem_univ _)
  simp only [f,fromTo,along,dite_eq_left d.adj,dite_eq_left d.adj.symm] at b
  exact b

theorem tight (h : Guards R) (noTurn : ¬SoleTurn G) (quiet : QuietWings G)
    (no : ¬Supplies R) (size : (LargeFaces G).card ≤ 12) : Tight R := by
  let lhs (v : W) := net R v + (if G.degree v = 5 then 40 else 0)
  let rhs (v : W) := if 7 ≤ G.degree v then 40 * ((G.degree v : ℤ) - 6) + 40 else 0
  have cmp (v : W) (_ : v ∈ Finset.univ) : lhs v ≤ rhs v := by
    have := vertex geo h noTurn quiet no v
    have := allowance_max (largeDegree G v)
    unfold lhs rhs
    split_ifs <;> omega
  have demand : ∑ v, rhs v ≤ ∑ v, lhs v - ∑ v, net R v := by
    unfold lhs rhs
    rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter]
    change ∑ v ∈ LargeFaces G, (40 * ((G.degree v : ℤ) - 6) + 40) ≤
      (∑ v, net R v) + (∑ _v ∈ Fives G, (40:ℤ)) - ∑ v, net R v
    have dirs : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
      rw [Directions,Finset.card_sigma]
      exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
      Finset.sum_const,nsmul_eq_mul,← Nat.cast_sum,← dirs]
    have := h.balance
    omega
  have := nonnegative geo h
  have := Finset.sum_le_sum cmp
  have eq (v : W) := (Finset.sum_eq_sum_iff_of_le cmp).mp (by omega) v (Finset.mem_univ _)
  refine ⟨?_,?_,agree geo h (by omega)⟩
  · intro v small
    have := eq v
    unfold lhs rhs at this
    split_ifs <;> omega
  intro v high
  have := eq v
  unfold lhs rhs at this
  split_ifs at this <;> omega

theorem Tight.limit (s : Tight R) (v : W) (high : 7 ≤ G.degree v) :
    G.degree v + largeDegree G v ≤ 10 := by
  have := s.high v high
  have := bulk geo high
  omega

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle
