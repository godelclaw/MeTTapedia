import MettapediaFourColor.NativeSimpleSaturatedFrontier
import MettapediaFourColor.NativeSimpleEarBatch

/-!
# The actual eleven-valent fan supplied by five isolated ears

Joint deletion retains a simple spherical map, ten distinct five-valent
core neighbours, and complete-colouring reconstruction. Euler curvature
gives seventeen odd vertices outside the retained core. Thus this operation
alone does not enter an eight-odd colouring domain. The compatible repair
of its supplied fan is a separate obligation.
-/
namespace FourColor.NativeFiveEarFanGeometry

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply
open NativeJointEarSupply NativeTightEarInterface

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
  (remaining : NativeSimpleSaturatedFrontier.Residual R core)
  (odd : (NativeCoreParity.oddOutside R core).card = 12)
  (five : (threes R core).card = 5)
  (F : NativeEarBatch.Form R (threes R core))

abbrev marker : F.Vertex := NativeTightEarBatch.marker R core F

include geometry remote remaining odd five in
theorem core_degree : degree F.map (marker R core F) = 11 := by
  have balance := F.degree_balance (marker R core F)
  rw [NativeTightEarBatch.marker_value] at balance
  have all : (threes R core).filter (fun u => (rotationPrimalGraph R).Adj u core) =
      threes R core := by
    apply Finset.filter_eq_self.mpr
    intro u member
    obtain ⟨away,three⟩ := (Finset.mem_filter.mp member).2
    exact (NativeTightEarPacking.near R core remote u away three).symm
  rw [all,five] at balance
  have curvature := curvature_balance R core geometry remaining.degrees
  rw [odd,five] at curvature
  omega

include remaining in
theorem simple : NativeSimpleCore.Simple F.map := by
  intro a b sameSource sameTarget
  apply F.injective
  apply remaining.simple
  · rw [← F.source_preserved,← F.source_preserved,sameSource]
  · rw [← F.edge_preserved,← F.edge_preserved,
      ← F.source_preserved,← F.source_preserved,sameTarget]

abbrev Connector := {d : R.D // d ∈ marked R core} × Bool

def endpoint (x : Connector R core) : V := target R (connector R x.1.val x.2)

theorem endpoint_away (x : Connector R core) : endpoint R core x ≠ core := by
  have notLoop := (R.no_self_loops (connector R x.1.val x.2)).symm
  rwa [connector_source R core x.1.val x.1.property x.2] at notLoop

include geometry remaining in
theorem endpoint_six (x : Connector R core) : degree R (endpoint R core x) = 6 :=
  connector_six R core geometry remaining.isolated x.1.val x.1.property x.2

include geometry remaining in
theorem endpoint_injective : Function.Injective (endpoint R core) := by
  rintro ⟨⟨d,hd⟩,s⟩ ⟨⟨e,he⟩,t⟩ same
  have equal : d = e := by
    by_contra different
    exact remaining.noShared ⟨d,hd,e,he,different,s,t,same⟩
  subst e
  have side : s = t := by
    by_contra different
    exact connector_ne R core geometry d hd s t different same
  subst t
  rfl

include geometry remaining in
theorem endpoint_survives (x : Connector R core) : endpoint R core x ∉ threes R core := by
  intro member
  have three := (Finset.mem_filter.mp member).2.2
  have six := endpoint_six R core geometry remaining x
  omega

def lifted (x : Connector R core) : F.Vertex :=
  (F.covers (endpoint R core x) (endpoint_survives R core geometry remaining x)).choose

theorem lifted_value (x : Connector R core) :
    F.vertexMap (lifted R core geometry remaining F x) = endpoint R core x :=
  (F.covers (endpoint R core x) (endpoint_survives R core geometry remaining x)).choose_spec

include geometry remaining in
theorem lifted_injective : Function.Injective (lifted R core geometry remaining F) := by
  intro x y same
  apply endpoint_injective R core geometry remaining
  rw [← lifted_value R core geometry remaining F x,
    ← lifted_value R core geometry remaining F y,same]

include geometry remaining in
theorem lifted_adjacent (x : Connector R core) :
    (rotationPrimalGraph F.map).Adj (marker R core F)
      (lifted R core geometry remaining F x) := by
  apply (F.adjacency _ _).mpr
  rw [NativeTightEarBatch.marker_value,lifted_value]
  exact ⟨connector R x.1.val x.2,
    connector_source R core x.1.val x.1.property x.2,rfl⟩

include geometry remote remaining in
theorem lifted_five (x : Connector R core) :
    degree F.map (lifted R core geometry remaining F x) = 5 := by
  have balance := F.degree_balance (lifted R core geometry remaining F x)
  rw [lifted_value,endpoint_six R core geometry remaining x] at balance
  have bound := NativeEarConnectorReading.neighbour_count R core geometry remote
    remaining.noShared (endpoint R core x) (endpoint_away R core x)
  have ear : target R x.1.val ∈ threes R core := by
    obtain ⟨source,three⟩ := marked_data R core x.1.val x.1.property
    have away := (R.no_self_loops x.1.val).symm
    rw [source] at away
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,away,three⟩
  have positive : 0 < ((threes R core).filter
      (fun u => (rotationPrimalGraph R).Adj u (endpoint R core x))).card := by
    apply Finset.card_pos.mpr
    exact ⟨target R x.1.val,Finset.mem_filter.mpr
      ⟨ear,connector_edge R geometry x.1.val x.2⟩⟩
  omega

include geometry remote five in
theorem connector_card : Fintype.card (Connector R core) = 10 := by
  simp only [Connector,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,
    NativeTightEarPacking.marked_card R core geometry remote,five]

include geometry remote remaining five in
theorem ten_neighbours : ∃ petals : Finset F.Vertex,
    petals.card = 10 ∧ ∀ v ∈ petals,
      (rotationPrimalGraph F.map).Adj (marker R core F) v ∧ degree F.map v = 5 := by
  let petals := Finset.univ.image (lifted R core geometry remaining F)
  refine ⟨petals,?_,?_⟩
  · rw [Finset.card_image_of_injective _ (lifted_injective R core geometry remaining F),
      Finset.card_univ,connector_card R core geometry remote five]
  · intro v member
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp member
    exact ⟨lifted_adjacent R core geometry remaining F x,
      lifted_five R core geometry remote remaining F x⟩

include geometry remote remaining odd five in
theorem odd_exact : (NativeCoreParity.oddOutside F.map (marker R core F)).card = 17 := by
  have profile : ∀ v, v ≠ marker R core F →
      degree F.map v = 3 ∨ degree F.map v = 5 ∨ degree F.map v = 6 := by
    intro v away
    exact Or.inr (NativeTightEarBatch.outside_degrees R core geometry remaining.degrees remote
      remaining.isolated remaining.noShared F v away)
  have empty : threes F.map (marker R core F) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v member
    obtain ⟨away,three⟩ := (Finset.mem_filter.mp member).2
    rcases profile v away with h | h | h
    · have survived := NativeTightEarBatch.outside_degrees R core geometry remaining.degrees
        remote remaining.isolated remaining.noShared F v away
      omega
    · omega
    · omega
  have balance := curvature_balance F.map (marker R core F) F.geometry profile
  rw [empty,Finset.card_empty,core_degree R core geometry remote remaining odd five F] at balance
  omega

include geometry remote remaining odd five in
theorem no_eight_odd_marker (next : F.Vertex) :
    ¬ (NativeCoreParity.oddOutside F.map next).card ≤ 8 := by
  have count := odd_exact R core geometry remote remaining odd five F
  have subset : (NativeCoreParity.oddOutside F.map (marker R core F)).erase next ⊆
      NativeCoreParity.oddOutside F.map next := by
    intro v member
    obtain ⟨different,inside⟩ := Finset.mem_erase.mp member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,different,
      (Finset.mem_filter.mp inside).2.2⟩
  have bound := Finset.card_le_card subset
  have erased := Finset.pred_card_le_card_erase
    (s := NativeCoreParity.oddOutside F.map (marker R core F)) (a := next)
  omega

include geometry remote remaining odd five in
theorem supplied : ∃ F : NativeEarBatch.Form R (threes R core),
    NativeSimpleCore.Simple F.map ∧ degree F.map (marker R core F) = 11 ∧
    (∀ v, v ≠ marker R core F → degree F.map v = 5 ∨ degree F.map v = 6) ∧
    (∃ petals : Finset F.Vertex, petals.card = 10 ∧ ∀ v ∈ petals,
      (rotationPrimalGraph F.map).Adj (marker R core F) v ∧ degree F.map v = 5) ∧
    (NativeCoreParity.oddOutside F.map (marker R core F)).card = 17 ∧
    (∀ next, ¬ (NativeCoreParity.oddOutside F.map next).card ≤ 8) ∧
    Fintype.card F.map.D + 30 = Fintype.card R.D ∧
    Fintype.card F.map.D < Fintype.card R.D ∧
    (∀ colour : (rotationPrimalGraph F.map).Coloring (Fin 4),
      ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
        ∀ v, full (F.vertexMap v) = colour v) := by
  obtain ⟨F⟩ := NativeTightEarBatch.supplied R core geometry remaining.isolated
  refine ⟨F,simple R core remaining F,
    core_degree R core geometry remote remaining odd five F,
    NativeTightEarBatch.outside_degrees R core geometry remaining.degrees remote
      remaining.isolated remaining.noShared F,
    ten_neighbours R core geometry remote remaining five F,
    odd_exact R core geometry remote remaining odd five F,
    no_eight_odd_marker R core geometry remote remaining odd five F,?_,?_,F.reconstruct⟩
  all_goals
    have count := F.dart_count
    rw [five] at count
    omega

end
end FourColor.NativeFiveEarFanGeometry
