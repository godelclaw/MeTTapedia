import Mettapedia.GraphTheory.FourColor.OpenTangleCutDartSum
import Mettapedia.GraphTheory.FourColor.GoertzelV24TwoEdgeCut
import Mettapedia.GraphTheory.FourColor.FullereneL0Geometry
import Mettapedia.GraphTheory.FourColor.L0ClosedCycleSourceLift
import Mettapedia.GraphTheory.FourColor.KempeJunctionCutParity

/-! # Exterior vertex cuts survive arbitrary open-patch replacement

A vertex shore contained in the unchanged exterior crosses exactly its old
interior edges and the seam edges whose exterior endpoints belong to that
shore. The replacement's internal graph and facial lengths do not enter this
count. Edges retain their identifiers, so parallel edges are counted separately.
-/

namespace Mettapedia.GraphTheory.FourColor.OpenTangleExteriorCutTransfer

open GoertzelV24BoundaryEssentialGluing GoertzelV24MultigraphTransport
open GoertzelV24RotationMultigraphAdapter GoertzelV24CompositeSeamMultigraph
open GoertzelV24OpenTangleComposition BoundarySmallCutProfile

noncomputable section
attribute [local instance] Classical.propDecidable

section Multigraph

variable {V E W F : Type*} [Fintype E] [Fintype F]

/-- A cut count depends on the unordered endpoints and edge identities. -/
theorem cutSize_iso {G : Multigraph V E} {H : Multigraph W F}
    (iso : Iso G H) (s : W → Bool) :
    cutSize G (s ∘ iso.vert) = cutSize H s := by
  unfold cutSize
  apply Fintype.sum_equiv iso.edge
  intro e
  rcases iso.ends e with ⟨first, second⟩ | ⟨first, second⟩
  · simp only [Function.comp_apply, first, second]
  · simp only [Function.comp_apply, first, second]
    simp only [eq_comm]

end Multigraph

section Rotation

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The multigraph and rotation-system definitions count the same crossing
edge identifiers. -/
theorem boundary_card_eq_cutSize (RS : RotationSystem V E) (A : Finset V) :
    (RS.vertexSideEdgeBoundary A).card =
      cutSize (toMultigraph RS) (fun v => decide (v ∈ A)) := by
  classical
  unfold RotationSystem.vertexSideEdgeBoundary cutSize
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  rw [RS.endpoints_eq_pair_of_mem
    (RS.mem_dartsOn.mpr (edgeOf_someDart RS e))]
  have different := RS.no_self_loops (someDart RS e)
  by_cases first : RS.vertOf (someDart RS e) ∈ A <;>
    by_cases second : RS.vertOf (RS.alpha (someDart RS e)) ∈ A <;>
    simp [first, second, different, toMultigraph]

end Rotation

section Sewing

variable {V W I J B R : Type*}
  [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]

/-- The exact boundary formula for a shore lying entirely outside the patch.
No connectedness, planarity, or facial-length hypothesis is required. -/
theorem exterior_boundary_card (O : OpenTangleData V I B)
    (P : OpenTangleData W J R) (seam : B ≃ R) (A : Finset V) :
    ((O.composeRotationSystem P seam).vertexSideEdgeBoundary
      (A.image (Sum.inl : V → V ⊕ W))).card =
    cutSize (sideMultigraph O) (fun v => decide (v ∈ A)) +
      (Finset.univ.filter (fun b : B => O.boundaryVert b ∈ A)).card := by
  classical
  rw [boundary_card_eq_cutSize]
  have side : (fun v : V ⊕ W => decide (v ∈ A.image Sum.inl)) =
      Sum.elim (fun v => decide (v ∈ A)) (fun _ => false) := by
    funext v
    cases v <;> simp
  rw [side, ← compositeRS_eq]
  have transfer := cutSize_iso (compositeIso O P seam)
    (Sum.elim (fun v => decide (v ∈ A)) (fun _ => false))
  change cutSize (toMultigraph (compositeRS O P seam))
      (Sum.elim (fun v => decide (v ∈ A)) (fun _ => false)) = _ at transfer
  rw [transfer]
  change cutSize (glue (sideMultigraph O) (sideMultigraph P)
    O.boundaryVert (fun b => P.boundaryVert (seam b))) _ = _
  rw [cutSize_glue]
  simp only [cutSize, ↓reduceIte, Finset.sum_const_zero,
    Nat.add_zero]
  congr 1
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b _
  by_cases member : O.boundaryVert b ∈ A <;> simp [member]

variable {W' J' R' : Type*}
  [Fintype W'] [DecidableEq W'] [Fintype J'] [DecidableEq J']
  [Fintype R'] [DecidableEq R']

/-- Replacing the core preserves every exterior-only edge-boundary size,
even when the two cores have different vertex, dart and port carriers. -/
theorem exterior_boundary_card_eq (O : OpenTangleData V I B)
    (P : OpenTangleData W J R) (Q : OpenTangleData W' J' R')
    (pSeam : B ≃ R) (qSeam : B ≃ R') (A : Finset V) :
    ((O.composeRotationSystem P pSeam).vertexSideEdgeBoundary
      (A.image (Sum.inl : V → V ⊕ W))).card =
    ((O.composeRotationSystem Q qSeam).vertexSideEdgeBoundary
      (A.image (Sum.inl : V → V ⊕ W'))).card := by
  rw [exterior_boundary_card, exterior_boundary_card]

end Sewing

section SupportedShore

variable {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]

/-- Retain the actual exterior vertices of a shore in a sewn map. -/
def exteriorShore (A : Finset (V ⊕ W)) : Finset V :=
  Finset.univ.filter (fun v => Sum.inl v ∈ A)

theorem image_exteriorShore (A : Finset (V ⊕ W))
    (supported : ∀ w, Sum.inr w ∉ A) :
    (exteriorShore A).image (Sum.inl : V → V ⊕ W) = A := by
  ext x
  cases x <;> simp [exteriorShore, supported]

end SupportedShore

section L0

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- The literal four-vertex path and eight-vertex adjacent-pentagon patch have
identical cuts around each unchanged exterior vertex shore. In particular this
does not assume the smaller map has only pentagonal or hexagonal faces. -/
theorem l0_exterior_boundary_card_eq (O : OpenTangleData V I (Fin 6))
    (A : Finset V) :
    ((O.composeRotationSystem FullereneL0Geometry.tree (Equiv.refl (Fin 6))).vertexSideEdgeBoundary
      (A.image (Sum.inl : V → V ⊕ Fin 4))).card =
    ((O.composeRotationSystem FullereneL0Geometry.pentagons (Equiv.refl (Fin 6))).vertexSideEdgeBoundary
      (A.image (Sum.inl : V → V ⊕ Fin 8))).card :=
  exterior_boundary_card_eq O _ _ _ _ A

end L0

section ClosedComponent

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24HexagonPairingTargetAwareBoundary L0PhysicalCircuitCount
open L0JointCycleSwitch
open FullereneL0ColourContract
open L0SewnCircuitCount (source outside pathColors)
open KempeJunctionCutParity (vertices)

set_option backward.isDefEq.respectTransparency false

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  (O : OpenTangleData V I (Fin 6))

/-- The actual support of a boundary-free exterior switch contains no core
vertex. The complete source readings, including unchanged seam colours, are
retained; an arbitrary source component need not satisfy this conclusion. -/
theorem closed_component_supported (c : Coloring (outside O)) (after : Bool)
    (C D : (source O).EdgeColoring Color)
    (readC : ∀ x, C ((source O).edgeOf (composeDartEquiv x)) =
      Sum.elim c.color (oldField (fieldWord after) pathColors).color x)
    (pair : TaitColorPair) (root : I ⊕ Fin 6)
    (active : pairActiveDart c pair root)
    (noPort : ∀ p, ¬ KempeConnected (outside O) c pair root (.inr p))
    (readD : ∀ x, D ((source O).edgeOf (composeDartEquiv x)) =
      Sum.elim (componentSwitch (outside O) c pair root active).color
        (oldField (fieldWord after) pathColors).color x)
    (K : (C.bicoloredSubgraph pair.colors.1 pair.colors.2).ConnectedComponent)
    (changed : ∀ e, e ∈ C.kempeComponentSet pair.colors.1 pair.colors.2 K ↔ D e ≠ C e) :
    ∀ w : Fin 4, Sum.inr w ∉ vertices (source O) C pair.colors.1 pair.colors.2 K := by
  classical
  intro w hw
  obtain ⟨e, member, endpoint⟩ := (KempeJunctionCutParity.mem_vertices _ _ _ _ _ _).mp hw
  have differs := (changed e).mp member
  obtain ⟨x, rfl⟩ := L0ClosedComponentSupply.source_edge_surjective O e
  rcases x with (i | p) | y
  · rw [(source O).endpoints_eq_pair_of_mem ((source O).mem_dartsOn.mpr rfl)] at endpoint
    change Sum.inr w ∈
      ({Sum.inl (O.interiorVert i), Sum.inl (O.interiorVert (O.interiorAlpha i))} :
        Finset (V ⊕ Fin 4)) at endpoint
    simp at endpoint
  · rw [readC, readD] at differs
    exact differs (switchRegion_color_of_not_mem _ c pair _ _ (noPort p))
  · rw [readC, readD] at differs
    exact differs rfl

/-- The genuine closed exterior component supplied by the source-lift theorem
has the same junction-cut size after the literal L₀ expansion. The second
component can be any component of that same complete source colouring. -/
theorem closed_component_junction_cut_transfer (c : Coloring (outside O)) (after : Bool)
    (C D : (source O).EdgeColoring Color)
    (readC : ∀ x, C ((source O).edgeOf (composeDartEquiv x)) =
      Sum.elim c.color (oldField (fieldWord after) pathColors).color x)
    (pair : TaitColorPair) (root : I ⊕ Fin 6)
    (active : pairActiveDart c pair root)
    (noPort : ∀ p, ¬ KempeConnected (outside O) c pair root (.inr p))
    (readD : ∀ x, D ((source O).edgeOf (composeDartEquiv x)) =
      Sum.elim (componentSwitch (outside O) c pair root active).color
        (oldField (fieldWord after) pathColors).color x) :
    ∃ K : (C.bicoloredSubgraph pair.colors.1 pair.colors.2).ConnectedComponent,
      D = C.swapOnKempeComponent pair.colors.1 pair.colors.2 K ∧
      ∀ a b (L : (C.bicoloredSubgraph a b).ConnectedComponent),
        ((source O).vertexSideEdgeBoundary
          (vertices (source O) C pair.colors.1 pair.colors.2 K ∩
            vertices (source O) C a b L)).card =
        ((O.composeRotationSystem FullereneL0Geometry.pentagons
          (Equiv.refl (Fin 6))).vertexSideEdgeBoundary
            ((exteriorShore (vertices (source O) C pair.colors.1 pair.colors.2 K ∩
              vertices (source O) C a b L)).image (Sum.inl : V → V ⊕ Fin 8))).card := by
  obtain ⟨K, changed, switch⟩ :=
    L0ClosedCycleSourceLift.closed_component_is_single_source_switch
      O c after C readC pair root active noPort D readD
  refine ⟨K, switch, ?_⟩
  intro a b L
  let A := vertices (source O) C pair.colors.1 pair.colors.2 K ∩
    vertices (source O) C a b L
  have supported : ∀ w : Fin 4, Sum.inr w ∉ A := by
    intro w hw
    exact closed_component_supported O c after C D readC pair root active noPort readD K
      changed w (Finset.mem_inter.mp hw).1
  have image := image_exteriorShore A supported
  change ((source O).vertexSideEdgeBoundary A).card = _
  calc
    ((source O).vertexSideEdgeBoundary A).card =
        ((source O).vertexSideEdgeBoundary
          ((exteriorShore A).image (Sum.inl : V → V ⊕ Fin 4))).card := by rw [image]
    _ = _ := l0_exterior_boundary_card_eq O (exteriorShore A)

end ClosedComponent
end
end Mettapedia.GraphTheory.FourColor.OpenTangleExteriorCutTransfer
