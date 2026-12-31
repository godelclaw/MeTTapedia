import MettapediaFourColor.LocalPortConfluenceCount
import MettapediaFourColor.LocalPortDecagonWord

/-!
# A three-input identity on actual openings
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling.Confluence
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment Pricing
open PlanarCuts.Measure PlanarCuts.Measure.Decagon
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096


noncomputable section
attribute [local instance] Classical.propDecidable

def loc : Fin 4 → Mark 10 5 :=
  ![(0,.inr 1),(2,.inr 3),(0,.inr 4),(0,.inl 8)]

def coef (d : Bool) : Fin 4 → ℤ :=
  ![-price d,-price d,-price d,price d]

theorem budget (d : Bool) (w : Decagon.Rim) (hw : w ∈ blank patch) :
    (∑ a ∈ splits, quotePrice d a w) ≤
      ∑ i, coef d i * patch.tickets (loc i).1 (loc i).2 w := by
  obtain ⟨zero,ok,no⟩ := hw
  refine (bounded d w zero ok).trans_eq ?_
  rw [total d no, Fin.sum_univ_four]
  simp only [Patch.tickets, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [weight,mul_ite,mul_one,mul_zero]
  rfl

def law (d : Bool) : OrbitPrice (blank patch)
    (fun w => ∑ i, coef d i * patch.tickets (loc i).1 (loc i).2 w) :=
  from_negative 5 (quotePrice d) (budget d) (fun w h => check_price d w h.1)

variable {W : Type} {H G : SimpleGraph W} {p : W → Ink} {P : (W → Ink) → Prop}
  {z : Fin 10 → W} {f : Fin 5 → W}

/-- Only the last three boundary positions meet the hub. -/
def distinct (z : Fin 10 → W) :=
  ∀ i j : Fin 10, 7 ≤ i → 7 ≤ j → z i = z j → i = j

theorem names (real : Real patch H G z f) (sep : distinct z) (i : Fin 4) :
    Named patch z f (loc i).1 (loc i).2 := by
  fin_cases i
  · exact real.named_centre 1
  · exact real.named_centre 3
  · exact real.named_centre 4
  · change Named patch z f 0 (.inl 8)
    rintro (l|l) edge eq
    · have test : ∀ a : Fin 10,
          ((.inr 0, .inl a) ∈ links ∨ (.inl a, .inr 0) ∈ links) →
          7 ≤ a := by decide +kernel
      exact congrArg Sum.inl (sep _ 8 (test l (edge.elim id Or.symm)) (by decide) eq)
    · exact (real.away l 8 eq).elim

variable [Fintype W] [DecidableEq W]

/-- Every term counts complete fields in the same exterior class. -/
theorem merge (real : Real patch H G z f) (pl : PlanarCuts H z) (sep : distinct z)
    (fail : Failure H G P) :
    Moment.count P G (f 0) (z 8) =
      Moment.count P G (f 0) (f 1) + Moment.count P G (f 2) (f 3) +
        Moment.count P G (f 0) (f 4) := by
  have cmp (d : Bool) := comparison real pl fail loc (coef d) (names real sep) (law d)
  have h := cmp false
  have k := cmp true
  rw [Fin.sum_univ_four] at h k
  change 0 ≤ -2 * Moment.count P G (f 0) (f 1) + -2 * Moment.count P G (f 2) (f 3) +
    -2 * Moment.count P G (f 0) (f 4) + 2 * Moment.count P G (f 0) (z 8) at h
  change 0 ≤ -(-2) * Moment.count P G (f 0) (f 1) + -(-2) * Moment.count P G (f 2) (f 3) +
    -(-2) * Moment.count P G (f 0) (f 4) + -2 * Moment.count P G (f 0) (z 8) at k
  omega

end
end FourColor.Augment.Local.Port.Dual.Rolling.Confluence
