import MettapediaFourColor.StraightPoleLowRules
import MettapediaFourColor.LocalPortTernaryAcross

/-!
# Two separated pentagons force a large vertex between them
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

open Window
abbrev Across (f : Index 0 → ℕ) :=
  ∀ j, f (j+1) = 5 → f (j+3) = 5 → f (j+2) = 7

abbrev Opposed (f : Index 1 → ℕ) :=
  ∀ j, f (j+1) = 5 → f (j+4) = 5 → f (j+2) = 7 ∨ f (j+3) = 7

section
variable (h : PairChecks R) (d : G.Dart)
include geo h

omit [Fintype W] in
theorem PairChecks.across [Finite W] (five : G.degree d.fst = 5) : Across (rowTier R d) := by
  intro j a b
  have p (i : Index 0) := tier_of (geo.minimum_degree (places R d i))
  have x := (p _).1.mp a
  have y := (p _).1.mp b
  by_contra no
  have lo : G.degree (places R d (j+2 : Index 0)) ≤ 6 := by
    have := mt (p _).2.2.mpr no
    omega
  have z : G.degree (places R d (j+2 : Index 0)) = 6 := by
    have nz : rowTier R d (j+2 : Index 0) ≠ 5 := by
      intro c
      exact (PairChecks.small_rules geo h d (n := 0) five (by omega)).2.2 j ⟨a,c,b⟩
    have := mt (p _).1.mpr nz
    have := geo.minimum_degree (places R d (j+2 : Index 0))
    omega
  apply h.stop d five acrossFive acrossFive_works rfl rfl j
  intro i
  fin_cases i <;> first | exact .inl rfl | exact .inr x | exact .inr y | exact .inr z

omit [Fintype W] in
theorem PairChecks.opposed [Finite W] (six : G.degree d.fst = 6) : Opposed (rowTier R d) := by
  intro j a b
  have p (i : Index 1) := tier_of (geo.minimum_degree (places R d i))
  have x := (p _).1.mp a
  have y := (p _).1.mp b
  by_contra no
  have r := (PairChecks.small_rules geo h d (n := 1) six (by omega)).2.2 j
  have t := PairChecks.no_bends geo h d six j a b
  have either (i : Index 1) (lt : rowTier R d i ≠ 7) :
      rowTier R d i = 5 ∨ rowTier R d i = 6 := by
    have := mt (p i).2.2.mpr lt
    have := geo.minimum_degree (places R d i)
    unfold rowTier
    rw [(p i).1,(p i).2.1]
    omega
  rcases either _ (fun h => no (.inl h)) with l|l <;>
    rcases either _ (fun h => no (.inr h)) with u|u
  · exact r ⟨a,l,u⟩
  · exact t (.inl ⟨l,u⟩)
  · exact t (.inr ⟨l,u⟩)
  have f := (p _).2.1.mp l
  have g := (p _).2.1.mp u
  apply h.stop d six acrossSix acrossSix_works rfl rfl j
  intro i
  fin_cases i <;> first | exact .inl rfl | exact .inr x | exact .inr y | exact .inr f | exact .inr g

end

variable (h : Guards R) (d : G.Dart)
include geo h

theorem across (five : G.degree d.fst = 5) : Across (rowTier R d) :=
  PairChecks.across geo (h.checks geo).paired d five

theorem opposed (six : G.degree d.fst = 6) : Opposed (rowTier R d) :=
  PairChecks.opposed geo (h.checks geo).paired d six

end
end FourColor.Augment.Local.Straight.Surround
