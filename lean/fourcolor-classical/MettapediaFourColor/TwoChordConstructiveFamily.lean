import MettapediaFourColor.TwoChordCapField
import MettapediaFourColor.TwoChordCapProjection
import MettapediaFourColor.BinaryBoundaryAnnulus
import MettapediaFourColor.AnnularCollarInduction

/-!
# A closed constructive family across the fixed-boundary obstruction

The left cap is the twice-exchanged disk and the right cap is the
universally repaired exchanged disk. A joint binary cap field supplies
both short bases. The same collar operation then supplies arbitrary
length, and the right cap reconstructs from that one complete field.
The prescribed smaller field which cannot extend remains an obstruction;
the successful construction uses a different, explicitly proved joint field.
-/

namespace FourColor.TwoChordConstructiveFamily

open SimpleGraph Color CappedAnnulus Mettapedia.GraphTheory.FourColor
set_option backward.isDefEq.respectTransparency false

noncomputable section

abbrev A := TwoChordCap.certified
abbrev right := MixedCapFamily.cap .exchanged
abbrev Vertex (n : ℕ) := CappedAnnulus.Vertex A right n
abbrev graph (n : ℕ) := CappedAnnulus.graph A right n
abbrev middle (n : ℕ) := AnnularCollar.Band A n

theorem binary : ∀ j, BinaryBoundaryAnnulus.Binary (TwoChordCap.freeValue j) :=
  TwoChordCap.free_binary

def analyticBase (n : ℕ) : (middle n).Coloring Color :=
  BinaryBoundaryAnnulus.colouring TwoChordCap.freeValue binary A TwoChordCap.capField
    TwoChordCap.boundary_profile n

def seeds : AnnularCollar.Seeds A := fun r => analyticBase r.val

theorem seeded_cap (r : Fin 2) (v : CappedAnnulus.Cap A) :
    seeds r (.inl (.inl v)) = TwoChordCap.capField v := rfl

/-- The core field, its eight free observations and every later repair
belong to one whole colouring. No favourable boundary hypothesis is input. -/
theorem closed_induction (n : ℕ) :
    ∃ full : (graph n).Coloring Color,
      (∀ v : CappedAnnulus.Cap A, full (.inl (.inl v)) = TwoChordCap.capField v) ∧
      SphericalSixStarSupply.Sphere (graph n) (CappedAnnulus.rotation A right n) := by
  obtain ⟨field,cap_fixed⟩ := AnnularCollar.iterate A seeds n
  obtain ⟨full,fixed⟩ := CappedAnnulus.reconstruct_right
    (MixedCapFamily.projection .exchanged) (MixedCapFamily.active .exchanged)
    (MixedCapFamily.unattached .exchanged true) (MixedCapFamily.repairs .exchanged) A n field
  refine ⟨full,?_,CappedAnnulus.sphere _ _ _⟩
  intro v
  exact (fixed (.inl (.inl v)) (by change ¬False; trivial)).trans
    ((cap_fixed v).trans (seeded_cap _ v))

theorem independent_geometry (n : ℕ) :
    SphericalSixStarSupply.Sphere (graph n) (CappedAnnulus.rotation A right n) :=
  CappedAnnulus.sphere _ _ _

theorem degree_domain (n : ℕ) (v : Vertex n) :
    (graph n).degree v = 5 ∨ (graph n).degree v = 6 ∨ (graph n).degree v = 7 := by
  rw [(CappedAnnulus.rows A right n).degree]
  rcases v with (v | v) | ⟨i,c⟩
  · simp only [CappedAnnulus.rows,CappedAnnulus.star,List.length_map]
    change (A.template false v).length = 5 ∨ (A.template false v).length = 6 ∨
      (A.template false v).length = 7
    revert v
    decide +kernel
  · simp only [CappedAnnulus.rows,CappedAnnulus.star,List.length_map]
    change (right.template true v).length = 5 ∨ (right.template true v).length = 6 ∨
      (right.template true v).length = 7
    revert v
    decide +kernel
  · exact Or.inr (Or.inl rfl)

theorem vertex_count (n : ℕ) : Fintype.card (Vertex n) = 72+16*n := by
  rw [CappedAnnulus.vertex_count]
  change 28+28+16*(n+1) = 72+16*n
  omega

theorem native_first_step (n : ℕ) :
    Hypermap.PlanarBridgelessPlainPrecubic
      ((MixedCapFamily.clusterData .exchanged).rightCarrier A n).dual ∧
    Nat.card ((MixedCapFamily.clusterData .exchanged).RightDart A n) < Nat.card (graph n).Dart :=
  ⟨(MixedCapFamily.clusterData .exchanged).right_admissible A n,
    (MixedCapFamily.clusterData .exchanged).right_strict_darts A n 0 1
      (by decide +kernel) (by change (0 : ℕ) < 20; decide +kernel)
      (by change (1 : ℕ) < 20; decide +kernel)⟩

theorem smaller_vertex_count (n : ℕ) :
    Fintype.card (CappedAnnulus.Vertex A CoupledCapTemplates.collapsed n) = 53+16*n := by
  rw [CappedAnnulus.vertex_count]
  change 28+9+16*(n+1) = 53+16*n
  omega

theorem first_dart_decrease (n : ℕ) :
    Nat.card (graph n).Dart = Nat.card (middle n).Dart+114 := by
  have before := CappedAnnulus.dart_balance A right n
  have after := CappedAnnulus.dart_balance A CoupledCapTemplates.collapsed n
  rw [CappedAnnulus.vertex_count] at before after
  change Nat.card (graph n).Dart+12 = 6*(28+28+16*(n+1)) at before
  change Nat.card (middle n).Dart+12 = 6*(28+9+16*(n+1)) at after
  omega

/-- Every nonterminal length supplies the next native step with fresh
geometry. The short bases have one binary construction, not two tables. -/
theorem continuing_native_step (n : ℕ) :
    SphericalSixStarSupply.Sphere (middle (n+2))
      (CappedAnnulus.rotation A CoupledCapTemplates.collapsed (n+2)) ∧
    SphericalSixStarSupply.Sphere (middle n)
      (CappedAnnulus.rotation A CoupledCapTemplates.collapsed n) ∧
    Hypermap.PlanarBridgelessPlainPrecubic (AnnularCollar.clusterData.rightCarrier A n).dual ∧
    Nat.card (AnnularCollar.clusterData.RightDart A n) < Nat.card (middle (n+2)).Dart ∧
    Nat.card (middle (n+2)).Dart = Nat.card (middle n).Dart+192 :=
  AnnularCollar.renewed_guards A n

theorem total_dart_balance (n : ℕ) : Nat.card (graph n).Dart =
    Nat.card (middle (n%2)).Dart+114+192*(n/2) := by
  have before := CappedAnnulus.dart_balance A right n
  have after := CappedAnnulus.dart_balance A CoupledCapTemplates.collapsed (n%2)
  rw [CappedAnnulus.vertex_count] at before after
  change Nat.card (graph n).Dart+12 = 6*(28+28+16*(n+1)) at before
  change Nat.card (middle (n%2)).Dart+12 = 6*(28+9+16*(n%2+1)) at after
  have division := Nat.mod_add_div n 2
  omega

theorem obstruction_and_success (n : ℕ) :
    (∃ field : (MixedCapFamily.graph .collapsed .exchanged n).Coloring Color,
      ¬∃ full : (graph n).Coloring Color,
        ∀ c : Column, full (.inr (0,c)) = field (.inr (0,c))) ∧
      Nonempty ((graph n).Coloring Color) := by
  exact ⟨TwoChordCap.prescribed_witness_obstruction n,⟨(closed_induction n).choose⟩⟩

theorem unbounded (bound : ℕ) : ∃ n, bound < Fintype.card (Vertex n) :=
  CappedAnnulus.unbounded A right bound

end
end FourColor.TwoChordConstructiveFamily
