import MettapediaFourColor.StraightPoleReceiptRim

/-!
# A degree test on an adjacent pair of sevens
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open GeometricWheelIndependentHats (seam petal_seam_iff)
open Fin.NatCast

/-- All but at most one neighbour private to this end are pentagons. -/
def RichEnd (G : SimpleGraph W) [G.LocallyFinite] (a b : W) : Prop :=
  ∃ x, ∀ y, G.Adj a y → y ≠ b → ¬G.Adj b y → y ≠ x → G.degree y = 5

/-- Only the first end has a bound on the exceptional private neighbour. -/
def RichPair (G : SimpleGraph W) [G.LocallyFinite] : Prop :=
  ∃ a b, G.Adj a b ∧ G.degree a = 7 ∧ G.degree b = 7 ∧
    (∀ y, G.Adj a y → G.Adj b y → G.degree y = 6) ∧
    (∀ y, G.Adj a y → y ≠ b → G.degree y ≤ 6) ∧ RichEnd G a b ∧ RichEnd G b a

include geo in
theorem present_end (ab : G.Adj a b) (da : G.degree a = 7) :
    ∃ d : G.Dart, d.fst = a ∧ places R d (1 : Index 2) = b := by
  let e : G.Dart := ⟨(a,b),ab⟩
  let d := R.vertexRotation e
  have eq : d.fst = a := R.vertexRotation_fst e
  refine ⟨d,eq,?_⟩
  change ((R.vertexRotation ^ (6 : ℕ)) (R.vertexRotation e)).snd = b
  rw [← Equiv.Perm.mul_apply,← pow_succ]
  exact congrArg (·.snd) (show (R.vertexRotation ^ (6+1 : ℕ)) e = e by
    rw [show 6+1 = G.degree e.fst from da.symm,FacialStarCompletion.pow_degree R geo.cyclic e])

theorem rich_seam (d : G.Dart) (hub : G.degree d.fst = 2+5)
    (rich : RichEnd G (places R d (1 : Index 2)) d.fst) :
    G.degree (seam R geo d hub (-1)) = 5 ∨ G.degree (seam R geo d hub (-2)) = 5 := by
  let s := seam R geo d hub
  obtain ⟨x,h⟩ := rich
  have room := fun i : Index 2 => geo.minimum_degree (petal R d i)
  have f (i : Index 2) (side : i = -1 ∨ i = -2) (hx : s i ≠ x) : G.degree (s i) = 5 := by
    refine h _ ((petal_seam_iff R geo d hub _ i).mpr ?_)
      (WheelHatReading.hat_ne_hub R d geo.cyclic hub geo.triangular room i)
      (WheelHatReading.hub_not_adj_hat R d geo.cyclic hub geo.triangular room geo.triangle_facial i) hx
    rcases side with rfl|rfl <;> decide
  by_cases e : s (-1) = x
  · right
    refine f _ (.inr rfl) (fun u => ?_)
    exact (show (-2 : Index 2) ≠ -1 by decide)
      (WheelHatReading.hat_injective R d geo.cyclic hub geo.triangular room
        geo.triangle_facial geo.four_cycle_chord (u.trans e.symm))
  exact .inl (f _ (.inl rfl) e)

end
end FourColor.Augment.Local.Straight.Surround
