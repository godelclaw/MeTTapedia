import MettapediaFourColor.TwoChordJointHistory

/-!
# A complete supplied reduction history with compatible selected witnesses

Both cap operations and every subsequent collar have actual planar
smaller carriers and strict retained-dart descent. The three complete
graph fields agree pointwise at every retained observation. The binary
terminal history reaches one of two uniformly constructed short bases.
The separate obstruction refutes every-colouring cap transport, while
this theorem supplies successful compatible choices on the same class.
-/

namespace FourColor.TwoChordJointFamily

open SimpleGraph CappedAnnulus BinaryBoundaryAnnulus
set_option backward.isDefEq.respectTransparency false

noncomputable section

abbrev Middle (n : ℕ) := CappedAnnulus.Vertex CoupledCapTemplates.collapsed A n
abbrev Terminal (n : ℕ) :=
  CappedAnnulus.Vertex CoupledCapTemplates.collapsed CoupledCapTemplates.collapsed n
abbrev terminal (n : ℕ) :=
  CappedAnnulus.graph CoupledCapTemplates.collapsed CoupledCapTemplates.collapsed n

theorem remaining_counts (n : ℕ) :
    Fintype.card (Middle n) = 53+16*n ∧ Fintype.card (Terminal n) = 34+16*n := by
  rw [CappedAnnulus.vertex_count,CappedAnnulus.vertex_count]
  change (9+28+16*(n+1) = 53+16*n) ∧ (9+9+16*(n+1) = 34+16*n)
  omega

theorem total_dart_balance (n : ℕ) : Nat.card (graph n).Dart =
    Nat.card (terminal (n%2)).Dart+228+192*(n/2) := by
  have before := CappedAnnulus.dart_balance A A n
  have after := CappedAnnulus.dart_balance CoupledCapTemplates.collapsed
    CoupledCapTemplates.collapsed (n%2)
  rw [CappedAnnulus.vertex_count] at before after
  change Nat.card (graph n).Dart+12 = 6*(28+28+16*(n+1)) at before
  change Nat.card (terminal (n%2)).Dart+12 = 6*(9+9+16*(n%2+1)) at after
  have division := Nat.mod_add_div n 2
  omega

theorem compatible_native_caps (n : ℕ) :
    (TwoChordCap.clusterData.leftCarrier A n).GraphColoring (firstNativeField n) ∧
    (TwoChordCap.clusterData.rightCarrier CoupledCapTemplates.collapsed n).GraphColoring
      (secondNativeField n) ∧
    (∀ v : Vertex n, v ∉ leftActive active A n →
      colouring n v = middleField n (leftProject TwoChordCap.projection A n v)) ∧
    (∀ v : Middle n, v ∉ rightActive active CoupledCapTemplates.collapsed n →
      middleField n v = terminalField b binary n
        (rightProject TwoChordCap.projection CoupledCapTemplates.collapsed n v)) :=
  ⟨firstNativeField_proper n,secondNativeField_proper n,first_reconstructs n,second_reconstructs n⟩

/-- This one actual signal is supplied by the seven-vertex core. Every
collar preserves it with fresh native geometry and strict actual descent. -/
theorem compatible_native_collars (n : ℕ) :
    (AnnularCollar.longCarrier CoupledCapTemplates.collapsed n).GraphColoring
      (BinaryCollarHistory.longNativeField b binary n) ∧
    (∀ v : AnnularCollar.Long CoupledCapTemplates.collapsed n,
      AnnularCollar.fromLong CoupledCapTemplates.collapsed n v ∉
        rightActive AnnularCollar.active CoupledCapTemplates.collapsed n →
      terminalField b binary (n+2) v =
        terminalField b binary n
          (AnnularCollar.waveProject CoupledCapTemplates.collapsed n v)) ∧
    FourColor.Hypermap.PlanarBridgelessPlainPrecubic
      (AnnularCollar.longCarrier CoupledCapTemplates.collapsed n).dual ∧
    Nat.card (AnnularCollar.LongDart CoupledCapTemplates.collapsed n) <
      Nat.card (terminal (n+2)).Dart ∧
    Nat.card (terminal (n+2)).Dart = Nat.card (terminal n).Dart+192 := by
  have guards := AnnularCollar.renewed_guards CoupledCapTemplates.collapsed n
  exact ⟨BinaryCollarHistory.longNativeField_proper b binary n,
    BinaryCollarHistory.long_commutes b binary n,
    AnnularCollar.long_admissible _ n,AnnularCollar.long_strict_darts _ n,guards.2.2.2.2⟩

/-- The collar coordinates preserve the source rotation, rather than
merely supplying a different planar embedding of the same graph. -/
theorem collar_rotation (n : ℕ)
    (d : (CappedAnnulus.graph CoupledCapTemplates.collapsed AnnularCollar.certified n).Dart) :
    AnnularCollar.dartEquiv CoupledCapTemplates.collapsed n
        ((CappedAnnulus.rotation CoupledCapTemplates.collapsed
          AnnularCollar.certified n).vertexRotation d) =
      (CappedAnnulus.rotation CoupledCapTemplates.collapsed CoupledCapTemplates.collapsed
        (n+2)).vertexRotation (AnnularCollar.dartEquiv CoupledCapTemplates.collapsed n d) :=
  AnnularCollar.dart_rotation _ n d

theorem even_consumer : Nonempty ((graph 2).Coloring Color) ∧
    Fintype.card (Vertex 2) = 104 ∧ Fintype.card (Middle 2) = 85 ∧
    Fintype.card (Terminal 2) = 66 ∧ Fintype.card (Terminal 0) = 34 :=
  ⟨⟨colouring 2⟩,vertex_count 2,(remaining_counts 2).1,
    (remaining_counts 2).2,(remaining_counts 0).2⟩

theorem odd_consumer : Nonempty ((graph 3).Coloring Color) ∧
    Fintype.card (Vertex 3) = 120 ∧ Fintype.card (Middle 3) = 101 ∧
    Fintype.card (Terminal 3) = 82 ∧ Fintype.card (Terminal 1) = 50 :=
  ⟨⟨colouring 3⟩,vertex_count 3,(remaining_counts 3).1,
    (remaining_counts 3).2,(remaining_counts 1).2⟩

end
end FourColor.TwoChordJointFamily
