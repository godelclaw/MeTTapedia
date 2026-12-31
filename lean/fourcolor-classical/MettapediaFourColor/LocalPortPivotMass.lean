import MettapediaFourColor.LocalPortPivotExchange

/-!
# What is left after cancelling the free choices

There are four erased interior vertices. A single opening
contributes 256 to the exterior account. Each fixed assignment
can pay at most 66, and its exterior neighbours must witness
all three other colours.
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling.FiveSixFive
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment Pricing
open PlanarCuts.Measure PlanarCuts.Measure.Nine
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

noncomputable section
attribute [local instance] Classical.propDecidable
open Nine.Pivot

variable {W : Type} {H G : SimpleGraph W} {P : (W → Ink) → Prop}
  {p q : W → Ink} {z : Fin 9 → W} {f : Fin 4 → W}

/-- The complete exterior witness includes its actual colours
and every required adjacency at the pivot. -/
def Signal (H : SimpleGraph W) (z : Fin 9 → W) (p : W → Ink) :=
  charge (reading z p) < 0 ∧ Fixed H (z 5) p

def accrual (H : SimpleGraph W) (z : Fin 9 → W) (p : W → Ink) :=
  charge (reading z p) + (if Signal H z p then (66 : ℤ) else 0)

theorem weight_bound (w : Nine.Rim) : -66 ≤ charge w := by
  have cap : (ask w).1 ≤ 66 := by
    unfold ask rate
    split_ifs <;> simp
  unfold charge
  split <;> omega

theorem charged (neg : accrual H z p < 0) : charge (reading z p) < 0 ∧ ¬Fixed H (z 5) p := by
  unfold accrual at neg
  have low := weight_bound (reading z p)
  by_cases sig : Signal H z p
  · rw [ite_eq_left sig] at neg
    omega
  · rw [ite_eq_right sig, add_zero] at neg
    exact ⟨neg,fun h => sig ⟨neg,h⟩⟩

variable [DecidableEq W]

theorem compensate (inj : Function.Injective z) (st : Stable H P) (ok : Vertex.Proper H p)
    (mem : P p) (neg : accrual H z p < 0) :
    ∃ q, Vertex.Proper H q ∧ P q ∧ base (z 5) q = base (z 5) p ∧
      -accrual H z p ≤ accrual H z q := by
  obtain ⟨low,free⟩ := charged neg
  obtain ⟨a,ne,walk⟩ := spare free
  let q := Function.update p (z 5) a
  have b : base (z 5) q = base (z 5) p := by simp [base,q]
  refine ⟨q,Vertex.route_proper ok walk,(st ok walk).mpr mem,b,?_⟩
  have alt : reading z q 5 ≠ (ask (reading z q)).2 := by
    rw [same_ask inj b, ← picked low]
    simp only [reading,relative,Function.comp_apply,
      base_eq b (inj.ne (show (0:Fin 9) ≠ 5 by decide))]
    exact fun e => ne ((Function.update_self (z 5) a p).symm.trans (add_right_cancel e))
  have pval : charge (reading z p) = -((ask (reading z p)).1 : ℤ) :=
    ite_eq_left (picked low)
  have qval : charge (reading z q) = ((ask (reading z p)).1 : ℤ) := by
    rw [charge,ite_eq_right alt,same_ask inj b]
  rw [accrual,accrual,pval,qval]
  split_ifs <;> omega

variable [Fintype W]

def signals (H : SimpleGraph W) (z : Fin 9 → W) (P : (W → Ink) → Prop) :=
  (slice H P).filter (fun p => Signal H z p)

theorem signal_mass (real : Real patch H G z f) (disk : PlanarCuts H z)
    (inj : Function.Injective z) (fail : Failure H G P) :
    128 * Moment.count P G (f 0) (f 3) ≤ (33 : ℤ) * (signals H z P).card := by
  have good : 0 ≤ ∑ p ∈ slice H P, accrual H z p := by
    refine fibre_balance _ (base (z 5)) _
      (fun p q e a b => one_choice inj e (charged a).1 (charged b).1) ?_
    intro p hp neg
    obtain ⟨ok,mem⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨q,hq,pq,eq,le⟩ := compensate inj fail.stable ok mem neg
    exact ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq,pq⟩,eq,le⟩
  simp only [accrual, reading, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul] at good
  change 0 ≤ (∑ p ∈ slice H P, charge (relative (p ∘ z))) +
    ((signals H z P).card : ℤ) * 66 at good
  have paid := pivot_account real disk fail
  omega

end
end FourColor.Augment.Local.Port.Dual.Rolling.FiveSixFive
