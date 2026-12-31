import MettapediaFourColor.LocalPortFiveSixFiveCount

/-!
# A strict increase along a five, six, five sector

In one stable exterior class, a fault at the first spoke forces
a full colouring or a fault at one of two later spokes with
strictly more realisations. The two requests use the same class.
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling.FiveSixFive
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment Pricing
open PlanarCuts.Measure PlanarCuts.Measure.Nine
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

noncomputable section
attribute [local instance] Classical.propDecidable

def entry : Mark 9 4 := (0, .inr 1)
def exitAt : Fin 2 → Fin 9 := ![5,6]
def target (i : Fin 2) : Mark 9 4 := (0,.inl (exitAt i))

theorem budget (w : Nine.Rim) (hw : w ∈ blank patch) :
    (∑ a ∈ splits, quotePrice a w) ≤
      difference patch entry target (fun _ => 16) 36 w := by
  obtain ⟨zero,ok,no⟩ := hw
  refine (bounded w zero ok).trans_eq ?_
  rw [total no, difference, Fin.sum_univ_two]
  simp only [entry,target,exitAt,Matrix.cons_val_zero, Matrix.cons_val_one,
    Patch.tickets, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [weight,mul_ite,mul_one,mul_zero]

def law : OrbitPrice (blank patch) (difference patch entry target (fun _ => 16) 36) :=
  from_negative 4 quotePrice budget (fun w h => check_price w h.1)

variable {W : Type} {H G : SimpleGraph W} {p : W → Ink} {P : (W → Ink) → Prop}
  {z : Fin 9 → W} {f : Fin 4 → W}

/-- Only positions five through eight have to be distinct. -/
def distinct (z : Fin 9 → W) :=
  ∀ i j : Fin 9, 5 ≤ i → 5 ≤ j → z i = z j → i = j

theorem names (real : Real patch H G z f) (sep : distinct z) (i : Fin 2) :
    Named patch z f (target i).1 (target i).2 := by
  rintro (l|l) edge eq
  · have ss : 5 ≤ l := by
      have test : ∀ a : Fin 9,
          ((.inr 0, .inl a) ∈ links ∨ (.inl a, .inr 0) ∈ links) →
          5 ≤ a := by decide +kernel
      exact test l (edge.elim id Or.symm)
    have t : 5 ≤ exitAt i := (show ∀ j, 5 ≤ exitAt j by decide +kernel) i
    exact congrArg Sum.inl (sep _ _ ss t eq)
  · exact (real.away l (exitAt i) eq).elim

variable [Fintype W] [DecidableEq W]

theorem nine_four (real : Real patch H G z f) (pl : PlanarCuts H z) (sep : distinct z)
    (fail : Failure H G P) :
    9 * Moment.count P G (f 0) (f 1) ≤
      4 * (Moment.count P G (f 0) (z 5) + Moment.count P G (f 0) (z 6)) := by
  let loc : Option (Fin 2) → Mark 9 4 := fun j => j.elim entry target
  let c : Option (Fin 2) → ℤ := fun j => j.elim (-36) (fun _ => 16)
  have summation : difference patch entry target (fun _ => 16) 36 =
      fun u => ∑ i, c i * patch.tickets (loc i).1 (loc i).2 u := by
    funext u
    rw [Fintype.sum_option]
    simp [loc,c,difference,sub_eq_add_neg,add_comm]
  have h := comparison real pl fail loc c
    (by
      rintro (_|i)
      · exact real.named_centre 1
      · exact names real sep i) (summation ▸ law)
  rw [Fintype.sum_option, Fin.sum_univ_two] at h
  change 0 ≤ -36 * Moment.count P G (f 0) (f 1) +
    (16 * Moment.count P G (f 0) (z 5) + 16 * Moment.count P G (f 0) (z 6)) at h
  omega

theorem advance (real : Real patch H G z f) (pl : PlanarCuts H z) (sep : distinct z)
    (st : Stable H P) (start : Defect G (f 0) (f 1) p) (mem : P p) :
    (∃ q, P q ∧ Vertex.Proper G q) ∨ ∃ i q,
      Moment.count P G (f 0) (f 1) < Moment.count P G (f 0) (z (exitAt i)) ∧
      Defect G (f 0) (z (exitAt i)) q ∧ P q :=
  Pricing.gain real pl st entry target (fun _ => 16) 36 (real.named_centre 1)
    (names real sep) (by intro; decide) (by rw [Fin.sum_univ_two]; decide) law start mem

end
end FourColor.Augment.Local.Port.Dual.Rolling.FiveSixFive
