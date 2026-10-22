import MettapediaFourColor.MixedCapFamily
import MettapediaFourColor.CappedAnnulusRepair
import MettapediaFourColor.RimPatchRepair
import MettapediaFourColor.SingleClusterProjection

/-!
# Existing list laws supply the mixed cap reconstruction contracts

Each actual cap projects to the same nine-vertex pole/free-port graph.
The wheel consumes Franklin's even-cycle argument. The coupled and
exchanged disks consume the two uniform rim arguments. Their restrictions
come from one complete smaller colouring, with exact quotient observations.
-/

namespace FourColor.MixedCapFamily

open SimpleGraph CappedAnnulus
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536

noncomputable section

theorem cap_map (k : Kind) (side : Bool) :
    (cap k).graph.map (collapse k side) = (cap .collapsed).graph := by
  ext u v
  constructor
  · rintro ⟨different,x,y,edge,hx,hy⟩
    rcases (projection k).edge_sound side x y edge with same | kept
    · exact (different (hx.symm.trans (same.trans hy))).elim
    · simpa only [projection,capAdj,hx,hy] using kept
  · intro edge
    obtain ⟨x,y,lifted,hx,hy⟩ := (projection k).edge_complete side u v edge
    exact ⟨edge.ne,x,y,lifted,hx,hy⟩

def capQuotientIso (k : Kind) (side : Bool) :
    SingleClusterQuotient.source (cluster k) (cap k).graph ≃g (cap .collapsed).graph :=
  SingleClusterProjection.iso (cluster k) 0 (root_inside k) (collapse k side)
    (collapse_fibres k side) (collapse_surjective k side) _ _ (cap_map k side)

def exchangedOccurrence : RimPatchOccurrence.Data (cap .exchanged).graph where
  chorded := true
  p := 2
  q := 4
  petal := {
    toFun := ThetaCappedBand.capPetal
    inj' := ThetaCappedBand.capPetalEmbedding.injective
    map_rel_iff' := by decide +kernel }
  cluster := cluster .exchanged
  active_inside := by decide +kernel
  cluster_connected := cluster_connected .exchanged
  rigid_independent := by decide +kernel
  upper_free := ![22,21,20]
  lower_free := ![23,24,25,26,27]
  upper_free_outside := by decide +kernel
  lower_free_outside := by decide +kernel
  upper_free_adj := by decide +kernel
  lower_free_adj := by decide +kernel
  junction_ports := by decide +kernel
  upper_ports := by decide +kernel
  lower_ports := by decide +kernel

theorem repair_of_rim (k : Kind) (P : RimPatchOccurrence.Data (cap k).graph)
    (cluster_eq : P.cluster = cluster k) (active_eq : P.active = active k) :
    Repairs (projection k) (active k) := by
  intro side field
  have root_in : (0 : Cap (cap k)) ∈ P.cluster := by rw [cluster_eq]; exact root_inside k
  have fibres : ∀ u v, collapse k side u = collapse k side v ↔
      u = v ∨ u ∈ P.cluster ∧ v ∈ P.cluster := by
    simpa only [cluster_eq] using collapse_fibres k side
  let E := SingleClusterProjection.iso P.cluster 0 root_in (collapse k side) fibres
    (collapse_surjective k side) (cap k).graph (cap .collapsed).graph (cap_map k side)
  obtain ⟨full,fixed⟩ := RimPatchRepair.reconstruct P (field.comp E.toHom)
  refine ⟨full,?_⟩
  intro v outside
  rw [fixed v (by rwa [active_eq])]
  apply congrArg field
  exact SingleClusterProjection.value_quotient P.cluster 0 root_in (collapse k side) fibres v

def wheelRim : cycleGraph 8 ↪g (cap .wheel).graph where
  toFun := EvenWheelCapTemplate.petal
  inj' := EvenWheelCapTemplate.occurrence.petal_injective
  map_rel_iff' := fun {i j} => by
    change EvenWheelCapTemplate.graph.Adj (EvenWheelCapTemplate.petal i)
      (EvenWheelCapTemplate.petal j) ↔ (cycleGraph 8).Adj i j
    exact EvenWheelCapTemplate.occurrence.rim_adj i j

theorem wheel_active (v : Cap (cap .wheel)) :
    v ∈ Set.range wheelRim ↔ v ∈ active .wheel := by
  revert v
  decide +kernel

theorem wheel_free_edge : ∀ side : Bool, ∀ i : Fin 8,
    (cap .collapsed).graph.Adj (collapse .wheel side (EvenWheelCapTemplate.free i)) 0 := by
  decide +kernel

theorem wheel_rigid : ∀ side : Bool, ∀ v : Cap (cap .wheel),
    (v = 0 ∨ v ∈ EvenWheelCapTemplate.occurrence.hats) → collapse .wheel side v = 0 := by
  change ∀ side : Bool, ∀ v : Cap (cap .wheel),
    (v = 0 ∨ 9 ≤ v.val ∧ v.val < 17) → collapse .wheel side v = 0
  decide +kernel

theorem wheel_retained : ∀ side : Bool, ∀ u v : Cap (cap .wheel),
    u ∉ Set.range wheelRim → v ∉ Set.range wheelRim → (cap .wheel).graph.Adj u v →
      (cap .collapsed).graph.Adj (collapse .wheel side u) (collapse .wheel side v) := by
  decide +kernel

theorem wheel_repairs : Repairs (projection .wheel) (active .wheel) := by
  intro side field
  obtain ⟨cycle,avoid⟩ := EvenWheelListRepair.repair (field 0)
    (by decide +kernel : Even 8)
    (fun i => field (collapse .wheel side (EvenWheelCapTemplate.free i)))
    (fun i => field.valid (wheel_free_edge side i))
  let outside : Cap (cap .wheel) → Color := fun v => field (collapse .wheel side v)
  have ports : ∀ i v, (cap .wheel).graph.Adj (wheelRim i) v →
      v ∉ Set.range wheelRim → cycle i ≠ outside v := by
    intro i v edge not_rim
    by_cases hub : v = 0
    · change cycle i ≠ field (collapse .wheel side v)
      rw [wheel_rigid side v (Or.inl hub)]
      exact (avoid i).1
    · have not_petal : ∀ j, v ≠ EvenWheelCapTemplate.occurrence.petal j := by
        intro j same
        exact not_rim ⟨j,by change EvenWheelCapTemplate.petal j = v; exact same.symm⟩
      change EvenWheelCapTemplate.graph.Adj (EvenWheelCapTemplate.petal i) v at edge
      rcases EvenWheelCapTemplate.occurrence.attachments i v edge hub not_petal with hat | rfl
      · change cycle i ≠ field (collapse .wheel side v)
        rw [wheel_rigid side v (Or.inr hat)]
        exact (avoid i).1
      · exact (avoid i).2
  obtain ⟨full,fixed⟩ := InducedCoreReconstruction.reconstruct wheelRim outside cycle ports
    (fun u v hu hv edge => field.valid (wheel_retained side u v hu hv edge))
  exact ⟨full,fun v hv => fixed v (fun h => hv ((wheel_active v).mp h))⟩

/-- The finite cap implementations all consume shared reconstruction
arguments; their colouring input is unrestricted. -/
theorem repairs (k : Kind) : Repairs (projection k) (active k) := by
  cases k
  · intro side field
    exact ⟨field,fun _ _ => rfl⟩
  · exact wheel_repairs
  · apply repair_of_rim .coupled (RimPatchOccurrence.ofTheta ThetaCappedBand.capOccurrence)
    · rfl
    · ext v
      revert v
      change ∀ v : Fin 28, (∃ i : ThetaWheelListRepair.Vertex 2 4,
        ThetaCappedBand.capPetal i = v) ↔ v.val < 12 ∧ v.val ≠ 2 ∧ v.val ≠ 3
      decide +kernel
  · apply repair_of_rim .exchanged exchangedOccurrence
    · rfl
    · ext v
      revert v
      change ∀ v : Fin 28, (∃ i : ThetaWheelListRepair.Vertex 2 4,
        ThetaCappedBand.capPetal i = v) ↔ v.val < 12 ∧ v.val ≠ 2 ∧ v.val ≠ 3
      decide +kernel

end
end FourColor.MixedCapFamily
