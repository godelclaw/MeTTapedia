import Mettapedia.Combinatorics.WitnessRigidity.KernelLiftLeast

/-!
# Even arbitrary decoders must see the row and column differences
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.KernelLift
open Finset JointTest LinearBudget
open scoped Classical

variable {I J X Y : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]

noncomputable section

variable {P : I → ℝ} {Q : J → ℝ} {w : I × J → ℝ}
variable {p : X → ℝ} {q : Y → ℝ} {f : X × Y → ℝ}
variable {r : I → X → ℝ} {s : J → Y → ℝ}
variable {K : I × J → X × Y → ℝ}
variable {α : X → I} {β : Y → J} {g : I × J → ℝ}

/-- The expected cost is recoverable from the joint law of the two
observations and the given fine marginals. -/
def Recoverable (p : X → ℝ) (q : Y → ℝ) (α : X → I) (β : Y → J) (f : X × Y → ℝ) :=
  ∀ ⦃π ρ⦄, Joint p q π → Joint p q ρ →
    push (record α β) π = push (record α β) ρ → mean π f = mean ρ f

theorem recoverable_iff (ha : Split p α P r) (hb : Split q β Q s) (hp : Full p) (hq : Full q) :
    Recoverable p q α β f ↔ Visible α β f := by
  have hk := product_local ha.localLaw hb.localLaw
  constructor
  · intro h
    have hc : ZeroForAll p q (f - correction α β (product r s) f) := by
      intro π hπ
      rw [mean_sub,correct,sub_eq_zero]
      exact h hπ (fine ha hb hk (coarse ha hb hπ)) (section_law ha hb hk _).symm
    exact visible_of_zero ha.marginal hb.marginal hp hq hc
  intro hf π ρ hπ hρ he
  rw [← hf.preserve ha hb hk hπ,← hf.preserve ha hb hk hρ,roundTrip,roundTrip,he]

theorem calibrated_iff (ha : Split p α P r) (hb : Split q β Q s) (hk : Local r s K)
    (hp : Full p) (hq : Full q) (hm : Straddles P Q (pull K f)) (hi : InteriorPoint P Q K) :
    Keeps p q α β K f ↔ Recoverable p q α β f :=
  (decompose ha hb hk hp hq hm hi).trans (recoverable_iff ha hb hp hq).symm

theorem coarsest [Nonempty X] [Nonempty Y]
    (ha : Split p α P r) (hb : Split q β Q s) (hp : Full p) (hq : Full q)
    {T : Type*} (F : T → X × Y → ℝ) :
    (∀ t, Recoverable p q α β (F t)) ↔ Refines α (rowsOf F) ∧ Refines β (colsOf F) := by
  simp_rw [recoverable_iff ha hb hp hq]
  exact profiles

end

end Mettapedia.Combinatorics.WitnessRigidity.KernelLift
