import MettapediaFourColor.StraightBranchMixLinks

/-!
# Keeping the cheaper rule where the two systems never meet
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge.Branch
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

namespace Mix
open Port.Height.Flood

def tax (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  if Tall G p ∧ Seven G p ∧ Triangle G p then 6 else dues G p

include geo
omit [Fintype W] in
theorem not_high (dp : G.degree p = 5) (off : ¬ Tall G p) :
    Wide.tender G p + Border.extra G p ≤ sent G p := by
  rw [Wide.tender, Border.extra, ← Finset.sum_add_distrib, sent]
  apply Finset.sum_le_sum
  intro h e
  have above := geo.minimum_degree h
  have below : ¬8 ≤ G.degree h := fun b => off ⟨_, (G.mem_neighborFinset _ _).mp e, b⟩
  rcases show G.degree h = 5 ∨ G.degree h = 6 ∨ G.degree h = 7 by omega with dh|dh|dh
  · simp [fee, dp, bill, Wide.supplement, Border.grant, Relief.invoiceAt, dh]
  · have u : Wide.supplement G p h ≤ 6 := by
      unfold Wide.supplement
      split_ifs <;> decide
    simp only [fee, bill, Border.grant, dp, dh, off, not_false_eq_true,
      ne_eq]
    norm_num
    split <;> omega
  simp [fee, bill, Wide.supplement, Border.grant, dh]

omit [Fintype W] in
theorem other [Finite W] (dp : G.degree p = 5) (shut : ¬ HasWindow R)
    (tall : Tall G p) (simple : ¬Seven G p ∨ ¬Triangle G p) : 10 ≤ sent G p := by
  obtain ⟨x, e⟩ := (degree_pos_iff_exists_adj (G := G) (v := p)).mp (by omega)
  apply (Relief.source geo (⟨(p,x), e⟩ : G.Dart) dp shut).trans
  unfold Relief.paidBy sent
  apply Finset.sum_le_sum
  intro h m
  have ph : G.Adj p h := (G.mem_neighborFinset _ _).mp m
  change Relief.invoiceAt G p h ≤ fee G p h
  simp only [fee, tall, not_true_eq_false, and_false, ↓reduceIte]
  split
  · rename_i dh
    have no := simple.resolve_left (fun off => off ⟨h,ph,dh⟩)
    simp [Relief.invoiceAt, bill, (show ¬Tag G p from fun t => no t.triangle), dp, dh, no]
  exact le_rfl

variable (ok : Clear R) (blocked : ¬ SmallMove geo)
include ok blocked

theorem deliver (dp : G.degree p = 5) :
    10 + dues G p + (∑ z ∈ Fives G, Border.transfer G p z) ≤
    sent G p + tax G p + (if p ∈ secured G then 2 else 0) +
    ∑ x ∈ Fives G, Border.transfer G x p := by
  by_cases tall : Tall G p
  · by_cases s : Seven G p ∧ Triangle G p
    · have tax6 : tax G p = 6 := ite_eq_left ⟨tall, s⟩
      have := (mixed geo ok.still.guards dp).2 s.2 tall
      have two := single_debt (p := p) geo ok blocked
      omega
    push Not at s
    have simple : ¬Seven G p ∨ ¬Triangle G p := or_iff_not_imp_left.mpr fun h =>
      s (not_not.mp h)
    have off (z) : ¬ Border.owes G p z := by
      rcases simple with n|n
      · exact fun a => n (branch_link geo ok blocked a)
      exact owed n
    have eq : tax G p = dues G p := ite_eq_right (fun a => s a.2.1 a.2.2)
    have nil : (∑ z ∈ Fives G, Border.transfer G p z) = 0 := by simp [Border.transfer, off]
    have := other geo dp ok.still.guards.shut tall simple
    omega
  have := Border.deliver geo ok blocked dp
  have b := not_high geo dp tall
  have d := no_dues (Or.inl tall)
  omega

end Mix

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
