import MettapediaFourColor.StraightPoleTops
import MettapediaFourColor.LocalPortTernaryBends

/-!
# From corner repairs to the restrictions on small rims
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

/-- The cluster argument only inspects windows that include a five. -/
structure FiveChecks (R : Data G) : Prop where
  cov : Covered G
  guard : Protected G
  stop : ∀ {n : ℕ} (d : G.Dart), G.degree d.fst = n + 5 →
    ∀ (f : Index n → ℕ), Works f → f 1 = 5 → ∀ j : Index n,
      Matches f (fun i => G.degree (petal R d (-(j + i)))) → False

include geo in
theorem Guards.checks (h : Guards R) : FiveChecks R :=
  ⟨h.cov,h.guard,fun {_} d deg f w _ j hit => h.shut (rotate_window geo d deg f w j hit)⟩

/-- The low-degree accounts only need windows with two deleted
neighbours. In that case the omitted region contains a connected
triple, so a field can also be supplied by the geometry of the exterior. -/
structure PairChecks (R : Data G) : Prop where
  cov : Covered G
  guard : Protected G
  stop : ∀ {n : ℕ} (d : G.Dart), G.degree d.fst = n + 5 →
    ∀ (f : Index n → ℕ), Works f → f 1 = 5 → keeps f 2 = false → ∀ j : Index n,
      Matches f (fun i => G.degree (petal R d (-(j + i)))) → False

omit [Fintype W] in
theorem FiveChecks.paired (h : FiveChecks R) : PairChecks R :=
  ⟨h.cov,h.guard,fun {_} d deg f w a _ => h.stop d deg f w a⟩

section
variable {n : ℕ} (h : PairChecks R) (d : G.Dart) (deg : G.degree d.fst = n + 5)
include geo h deg

omit [Fintype W] in
theorem PairChecks.small_rules [Finite W] (low : G.degree d.fst ≤ 6) :
    LowRules (n := n) (rowTier R d) := by
  let _ := Fintype.ofFinite W
  let z : Index n → W := places R d
  have adj (i) : G.Adj d.fst (z i) := petal_adjacent R d _
  have pent (i) := (tier_of (geo.minimum_degree (z i))).1
  refine ⟨?_,?_,?_⟩
  · intro i f
    rw [read_tops geo d deg,large_iff]
    exact h.cov ((pent i).mp f) (adj i).symm low
  · intro i l c r
    rw [read_tops geo d deg,joint_iff]
    exact h.guard ((tier_of (geo.minimum_degree (z (i+1)))).2.2.mp c)
      (places_adj geo d deg i).symm (adj _).symm (places_adj geo d deg (i+1))
      (adj i) (adj _) (places_ne geo d deg i) ((pent i).mp l) low ((pent _).mp r)
  intro j u
  obtain ⟨a,b,c⟩ := u
  have x := (pent _).mp a
  have y := (pent _).mp b
  have w := (pent _).mp c
  clear a b c
  rcases show n = 0 ∨ n = 1 by omega with rfl|rfl
  · apply h.stop d deg crownFive crownFive_works rfl rfl j
    intro i
    fin_cases i <;> first | exact .inl rfl | exact .inr x | exact .inr y | exact .inr w
  apply h.stop d deg shortFan shortFan_works rfl rfl j
  intro i
  fin_cases i <;> first | exact .inl rfl | exact .inr x | exact .inr y | exact .inr w

omit deg [Fintype W] in
theorem PairChecks.no_bends (six : G.degree d.fst = 6) : Bends (rowTier R d) := by
  intro j a b h'
  have p (i : Index 1) := tier_of (geo.minimum_degree (places R d i))
  have x := (p _).1.mp a
  have y := (p _).1.mp b
  rcases h' with ⟨l,r⟩|⟨l,r⟩
  · have u := (p _).1.mp l
    have v := (p _).2.1.mp r
    apply h.stop d six bendFive bendFive_works rfl rfl j
    intro i
    fin_cases i <;>
      first | exact .inl rfl | exact .inr x | exact .inr y | exact .inr u | exact .inr v
  have u := (p _).2.1.mp l
  have v := (p _).1.mp r
  apply h.stop d six turnBackFive turnBackFive_works rfl rfl j
  intro i
  fin_cases i <;>
      first | exact .inl rfl | exact .inr x | exact .inr y | exact .inr u | exact .inr v

end

section
variable {n : ℕ} (h : FiveChecks R) (d : G.Dart) (deg : G.degree d.fst = n + 5)
include geo h deg

omit [Fintype W] in
theorem FiveChecks.small_rules [Finite W] (low : G.degree d.fst ≤ 6) :
    LowRules (n := n) (rowTier R d) :=
  PairChecks.small_rules geo h.paired d deg low

end

variable {n : ℕ} (h : Guards R) (d : G.Dart) (deg : G.degree d.fst = n + 5)
include geo h deg

theorem small_rules (low : G.degree d.fst ≤ 6) : LowRules (n := n) (rowTier R d) :=
  FiveChecks.small_rules geo (h.checks geo) d deg low

omit deg in
theorem no_bends (six : G.degree d.fst = 6) : Bends (rowTier R d) :=
  PairChecks.no_bends geo (h.checks geo).paired d six

end
end FourColor.Augment.Local.Straight.Surround
