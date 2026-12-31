import MettapediaFourColor.LocalPortFiveSixFiveGain
import MettapediaFourColor.LocalPortPivotBalance

/-!
# A charge for putting a fault at the last five

Apply the common orbit law to the same patch with a different
payment. The signed charge retained at the exposed vertex pays
for every complete assignment with its sole defect at HZ.
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling.FiveSixFive
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment Pricing
open PlanarCuts.Measure PlanarCuts.Measure.Nine
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

noncomputable section
attribute [local instance] Classical.propDecidable
open Nine.Pivot

theorem missZ (w : Nine.Rim) (x y z h : Ink) :
    patch.miss 0 (.inr 3) w (paint4 x y z h) ↔
      h = z ∧ allowX w x ∧ allowY w x y ∧ allowZ w y z ∧
        h ≠ x ∧ h ≠ y ∧ h ≠ w 5 ∧ h ≠ w 6 ∧ h ≠ w 7 ∧ h ≠ w 8 := by
  rw [agree]
  simp [allowX,allowY,allowZ,links,paste,paint4,and_assoc]
  tauto

theorem pivot_score {w : Nine.Rim} (no : ∀ c, ¬ patch.accepts w c) :
    earned w = -patch.tickets 0 (.inr 3) w := by
  rw [Patch.tickets, ← Finset.sum_neg_distrib]
  refine transfer (w := w) (Pivot.score w) _ ?_
  intro x y z h
  have bad := no (paint4 x y z h)
  rw [finish] at bad
  rw [missZ]
  by_cases a : allowX w x
  case neg => simp [a]
  by_cases b : allowY w x y
  case neg => simp [b]
  by_cases c : allowZ w y z
  case neg => simp [c]
  rw [ite_eq_left a, ite_eq_left b, ite_eq_left c, Pivot.score]
  by_cases d : h ≠ x ∧ h ≠ y ∧ h ≠ w 5 ∧ h ≠ w 6 ∧ h ≠ w 7 ∧ h ≠ w 8
  · have eq : h = z := by
      by_contra e
      exact bad ⟨⟨a,b,c,d.2.1,e,d.2.2.2.2.1,d.2.2.2.2.2⟩,d.1,d.2.2.1,d.2.2.2.1⟩
    rw [ite_eq_left d, ite_eq_left eq, ite_eq_left ⟨eq,a,b,c,d⟩]
  · simp [d]

def pricePivot : OrbitPrice (blank patch)
    (fun w => -patch.tickets 0 (.inr 3) w - charge w) := by
  refine from_negative 4 (Schedule.quotePrice Pivot.row) ?_
    (fun w h => Schedule.check_price Pivot.row Pivot.valid w h.1)
  rintro w ⟨zero,ok,no⟩
  have v := Pivot.balance w zero ok
  rw [pivot_score no] at v
  exact le_sub_iff_add_le.mpr v

variable {W : Type} [Fintype W] [DecidableEq W] {H G : SimpleGraph W}
  {P : (W → Ink) → Prop} {z : Fin 9 → W} {f : Fin 4 → W}

theorem pivot_account (real : Real patch H G z f) (disk : PlanarCuts H z)
    (fail : Failure H G P) :
    4 ^ 4 * Moment.count P G (f 0) (f 3) +
      (∑ p ∈ slice H P, charge (relative (p ∘ z))) ≤ (0 : ℤ) := by
  have paid := on_window pricePivot (A := ⟨H,z⟩) disk fail.stable (visible_blank real disk fail)
  simp_rw [mul_sub,mul_neg,Finset.sum_sub_distrib,Finset.sum_neg_distrib] at paid
  have seen := real.read_count fail.stable (real.named_centre (i := 0) 3)
  unfold Patch.load at seen
  rw [seen,sum_population] at paid
  change 0 ≤ -(4 ^ 4 * Moment.count P G (f 0) (f 3)) -
    (∑ p ∈ slice H P, charge (relative (p ∘ z))) at paid
  omega

end
end FourColor.Augment.Local.Port.Dual.Rolling.FiveSixFive
