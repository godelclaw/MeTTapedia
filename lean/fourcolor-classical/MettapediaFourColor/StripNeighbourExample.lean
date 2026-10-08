import MettapediaFourColor.StripNeighbourReconstruction
import MettapediaFourColor.StripFoldRepairInvariant
import MettapediaFourColor.StripFoldColouring
import MettapediaFourColor.StripHighPortExample

/-!
# Two planar consumers of neighbour-controlled strip reconstruction

The high-port sphere is changed by the flip 18--28 to 17--20. The second
sphere also flips 3--14 to 29--24. Both retain the complete source stars.
A proper quotient input supplies the exterior, the exact five-neighbour
reading supplies the release guards, and the same two-switch law colours
both whole spheres. The intermediate exterior is proper but cannot extend
to the auxiliary folded map. These are two contextual consumers of a fixed
patch; universal selection, an internal family parameter and supply remain
open.
-/

namespace FourColor.StripNeighbourExample

open Color SimpleGraph TriangleStripAnchors StripResponseSummary
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate
set_option maxRecDepth 10000

def commonStar (v : Fin 39) : List (Fin 39) :=
  match v.val with
  | 17 => [10,16,27,28,20,18]
  | 18 => [0,10,17,20,13,25,15]
  | 20 => [13,18,17,28,24,14,19]
  | 28 => [17,27,30,21,24,20]
  | _ => StripHighPortExample.star v

def star (s : Bool) (v : Fin 39) : List (Fin 39) :=
  if s then match v.val with
    | 3 => [2,29,24,4,33,36]
    | 14 => [19,20,24,29,22]
    | 24 => [3,29,14,20,28,21,5,4]
    | 29 => [2,12,22,14,24,3]
    | _ => commonStar v
  else commonStar v

theorem row_nodup : ∀ s v, (star s v).Nodup := by decide +kernel
theorem row_symm : ∀ s u v, v ∈ star s u → u ∈ star s v := by decide +kernel
theorem row_loopless : ∀ s v, v ∉ star s v := by decide +kernel

def ambient (s : Bool) : SimpleGraph (Fin 39) where
  Adj u v := v ∈ star s u
  symm := ⟨row_symm s⟩
  loopless := ⟨row_loopless s⟩
instance (s : Bool) : DecidableRel (ambient s).Adj := by unfold ambient; infer_instance

def rows (s : Bool) : GraphRotationRows.Rows (ambient s) :=
  ⟨star s,row_nodup s,fun _ _ => Iff.rfl⟩
def rotation (s : Bool) := (rows s).rotation (⟨(0,1),by cases s <;> decide +kernel⟩ : (ambient s).Dart)
theorem cyclic (s : Bool) : (rotation s).IsVertexwiseCyclic := (rows s).cyclic _
def faceStep (s : Bool) (p : Fin 39 × Fin 39) := (p.2,(rows s).next p.2 p.1)
theorem face_check : ∀ s u, (star s u).all (fun v => decide
    (faceStep s (faceStep s (faceStep s (u,v))) = (u,v))) = true := by decide +kernel

theorem triangular (s : Bool) : ExceptionalOverlap.Triangular (rotation s) := by
  intro d
  apply Dart.ext
  change faceStep s (faceStep s (faceStep s d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (face_check s d.fst) d.snd d.adj)

def tour : List (Fin 39) := [0,1,2,3,4,5,6,7,8,9,10,16,11,23,11,27,17,18,13,19,14,20,24,21,28,30,28,21,24,20,14,22,12,15,25,26,25,15,12,29,12,22,14,19,13,18,17,27,11,16,10,37,33,32,31,34,31,32,35,32,33,36,38,36,33,37,10,9,8,7,6,5,4,3,2,1,0]
theorem tour_chain : ∀ s, tour.IsChain (ambient s).Adj := by decide +kernel
theorem tour_covers : ∀ v : Fin 39, v ∈ tour := by decide +kernel
theorem connected (s : Bool) : (ambient s).Connected := by
  let p := Walk.ofSupport tour (by decide +kernel) (tour_chain s)
  have reach (v : Fin 39) : (ambient s).Reachable (tour.head (by decide +kernel)) v := by
    refine ⟨p.takeUntil v ?_⟩
    simpa only [p,Walk.support_ofSupport] using tour_covers v
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩
theorem dart_count (s : Bool) : Nat.card (ambient s).Dart = 222 := by
  rw [(rows s).dart_count]
  cases s <;> decide +kernel
theorem planar (s : Bool) : (SimpleGraphBridge.rotationHypermap (rotation s)).Planar :=
  (GraphTriangulationEuler.planar_iff_balance (rotation s) (cyclic s) (connected s)
    (GraphTriangulationEuler.covered (connected s)) (triangular s)).mpr
      (by rw [Nat.card_fin,dart_count])
theorem minimum_degree (s : Bool) (v : Fin 39) : 5 ≤ (ambient s).degree v := by
  have same : (ambient s).degree v =
      @SimpleGraph.degree (Fin 39) (ambient s) v (Subtype.fintype _) :=
    congrArg (@SimpleGraph.degree (Fin 39) (ambient s) v) (Subsingleton.elim _ _)
  rw [same,(rows s).degree]
  exact (by decide +kernel : ∀ s (v : Fin 39), 5 ≤ (star s v).length) s v

abbrev sourceVertex := StripHighPortExample.sourceVertex
abbrev source_injective := StripHighPortExample.source_injective
theorem source_edges : ∀ s u v, input0099.graph.Adj u v →
    (ambient s).Adj (sourceVertex u) (sourceVertex v) := by decide +kernel
def sourceHom (s : Bool) : input0099.graph →g ambient s where
  toFun := sourceVertex
  map_rel' := fun h => source_edges s _ _ h

theorem core_stars : ∀ s i, i ∈ StripSpinePreparation.core → ∀ v,
    (ambient s).Adj (sourceHom s i) v →
      ∃ j, input0099.graph.Adj i j ∧ sourceHom s j = v := by decide +kernel
theorem source_faces : ∀ s a b c, (a,b,c) ∈ StripSixBarrierGeometry.triangles →
    faceStep s (sourceVertex a,sourceVertex b) = (sourceVertex b,sourceVertex c) ∧
    faceStep s (sourceVertex b,sourceVertex c) = (sourceVertex c,sourceVertex a) ∧
    faceStep s (sourceVertex c,sourceVertex a) = (sourceVertex a,sourceVertex b) := by
  intro s a b c h
  simp only [StripSixBarrierGeometry.triangles,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> cases s <;> decide +kernel

def exteriorSet (s : Bool) := StripSpinePreparation.exterior (ambient s) (sourceHom s)
abbrev exterior (s : Bool) := StripNeighbourReconstruction.Exterior (ambient s) (sourceHom s)
abbrev joint (s : Bool) := StripNeighbourReconstruction.Joint (ambient s) (sourceHom s)
abbrev ports (s : Bool) := StripNeighbourReconstruction.ports (ambient s) (sourceHom s)
theorem exterior_live : ∀ s v, v ∈ exteriorSet s ↔ v.val < 31 := by decide +kernel

def initialValues (v : Fin 39) : Color :=
  if h : v.val < 31 then (![c0,c1,c3,c1,c3,c2,c1,c2,c1,c0,c3,c3,c1,c0,c3,c2,c1,c0,c1,c1,c2,c3,c0,c2,c0,c3,c2,c2,c1,c2,c0]) (⟨v.val,h⟩ : Fin 31) else c0
theorem proper : ∀ s u v, (exterior s).Adj u v → initialValues u ≠ initialValues v := by
  decide +kernel
def state (s : Bool) : (exterior s).Coloring Color := .mk initialValues (fun h => proper s _ _ h)
theorem initial : ∀ s i, state s (ports s i) ∈ StripNeighbourRepair.before i := by decide +kernel

def firstChain : List (Fin 39) := [1,0,18,13,19,22,12,22,19,13,18,17,16,17,28,24,3,24,28,30,6,30,28,17,18,0,1]
theorem first_checked : ∀ s, (1 : Fin 39) ∈ firstChain ∧
    firstChain.IsChain (exterior s).Adj ∧
    (∀ x ∈ firstChain, state s x = c1 ∨ state s x = c0) ∧
    (∀ x ∈ firstChain, ∀ y, (exterior s).Adj x y →
      (state s y = c1 ∨ state s y = c0) → y ∈ firstChain) := by decide +kernel
def first (s : Bool) : KempeSeparatedChains.Certificate (state s) c1 c0 where
  vertices := firstChain
  root := 1
  root_mem := (first_checked s).1
  connected := (first_checked s).2.1
  active := (first_checked s).2.2.1
  closed := (first_checked s).2.2.2

theorem first_members (s : Bool) (v : Fin 39) :
    v ∈ (state s).kempeComponentSet c1 c0 (first s).component ↔ v ∈ firstChain :=
  (first s).component_mem v

theorem guard_check : ∀ s, ports s 1 ∈ firstChain ∧ ports s 3 ∈ firstChain ∧
    ports s 6 ∈ firstChain ∧ ports s 8 ∉ firstChain ∧ (12 : Fin 39) ∈ firstChain := by decide +kernel
theorem first_guards (s : Bool) :
    ports s 1 ∈ (state s).kempeComponentSet c1 c0 (first s).component ∧
    ports s 3 ∈ (state s).kempeComponentSet c1 c0 (first s).component ∧
    ports s 6 ∈ (state s).kempeComponentSet c1 c0 (first s).component ∧
    ports s 8 ∉ (state s).kempeComponentSet c1 c0 (first s).component ∧
    (12 : Fin 39) ∈ (state s).kempeComponentSet c1 c0 (first s).component := by
  simpa only [first_members] using guard_check s

theorem five_neighbours : ∀ s y, (exterior s).Adj (ports s 2) y →
    y = ports s 1 ∨ y = ports s 3 ∨ y = 12 ∨ y = 15 ∨ y = 29 := by decide +kernel
theorem neighbour_colours : ∀ s, state s 12 = c1 ∧ state s 15 = c2 ∧ state s 29 = c2 := by
  decide +kernel

theorem release_guards (s : Bool) :
    (∀ y, (exterior s).Adj (ports s 2) y → state s y = c1 →
      y ∈ (state s).kempeComponentSet c1 c0 (first s).component) ∧
    (∀ y ∈ (state s).kempeComponentSet c1 c0 (first s).component,
      (exterior s).Adj (ports s 2) y → state s y ≠ c0) :=
  StripNeighbourRepair.guards_of_five_neighbours (state s) (ports s) (initial s)
    (first s).component (first_guards s).1 (first_guards s).2.1 12 15 29
    (five_neighbours s) (neighbour_colours s).1 (neighbour_colours s).2.1
    (neighbour_colours s).2.2 (first_guards s).2.2.2.2

noncomputable def finalState (s : Bool) : (exterior s).Coloring Color :=
  StripNeighbourRepair.released (state s) (ports s) (initial s) (first s).component
    (release_guards s).1 (release_guards s).2
noncomputable def repair (s : Bool) : History (state s) (finalState s) :=
  StripNeighbourRepair.history (state s) (ports s) (initial s) (first s).component
    (release_guards s).1 (release_guards s).2
theorem repair_length (s : Bool) : (repair s).length = 2 := rfl

theorem first_values (s : Bool) (i : Fin 11) :
    (first s).swap (ports s i) = StripFoldRepairInvariant.middle i := by
  rw [KempeSeparatedChains.Certificate.swap_apply]
  exact (by decide +kernel : ∀ s (i : Fin 11),
    (if ports s i ∈ firstChain then Equiv.swap c1 c0 (state s (ports s i))
      else state s (ports s i)) = StripFoldRepairInvariant.middle i) s i

theorem reconstructed (s : Bool) :
    ∃ D : (exterior s).Coloring Color, ∃ h : History (state s) D, h.length = 2 ∧
      ∃ whole : (ambient s).Coloring Color,
        (∀ x ∈ exteriorSet s, whole x = D x) ∧
        ∀ old : (joint s).Coloring Color, (∀ x ∈ exteriorSet s, old x = state s x) →
          ∃ final : (joint s).Coloring Color, Nonempty (History old final) ∧
            ∀ x ∈ exteriorSet s ∪ StripSpinePreparation.restored (ambient s) (sourceHom s),
              final x = whole x :=
  StripNeighbourReconstruction.whole_repair (ambient s) (sourceHom s) source_injective
    (core_stars s) (state s) (initial s) (first s).component (first_guards s).1
    (first_guards s).2.1 (first_guards s).2.2.1 (first_guards s).2.2.2.1
    12 15 29 (five_neighbours s) (neighbour_colours s).1 (neighbour_colours s).2.1
    (neighbour_colours s).2.2 (first_guards s).2.2.2.2

/-- The intermediate state is an actual proper exterior colouring. Its
boundary cannot be the exterior of any colouring of the auxiliary fold. -/
theorem intermediate_not_fold (s : Bool) :
    ¬ ∃ C : (StripFoldAmbient.reduced (ambient s) (sourceHom s) source_injective).Coloring Color,
      ∀ i, C (StripFoldAmbient.fold (ambient s) (sourceHom s) source_injective
        (sourceHom s (port i))) = (first s).swap (ports s i) := by
  rintro ⟨C,agree⟩
  apply StripFoldRepairInvariant.no_middle_quotient (ambient s) (sourceHom s)
    source_injective (core_stars s) C
  intro i
  exact (agree i).trans (first_values s i)

def quotientValue : Fin 37 → Color := ![c0,c1,c3,c1,c3,c2,c1,c2,c1,c0,c3,c3,c1,c0,c3,c2,c1,c0,c1,c1,c2,c3,c0,c2,c0,c3,c2,c2,c1,c2,c0,c3,c2,c0,c0,c1,c2]
def quotientVertex : Fin 39 → Fin 37 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,31,32,33,31,34,35,36]

theorem quotient_proper : ∀ s u v, (ambient s).Adj u v → quotientVertex u ≠ quotientVertex v →
    quotientValue (quotientVertex u) ≠ quotientValue (quotientVertex v) := by decide +kernel

theorem same_landing : ∀ s u v, quotientVertex u = quotientVertex v →
    StripFoldAmbient.landing (ambient s) (sourceHom s) u =
      StripFoldAmbient.landing (ambient s) (sourceHom s) v := by decide +kernel

theorem quotient_square : ∀ s v,
    quotientVertex (StripFoldAmbient.landing (ambient s) (sourceHom s) v) = quotientVertex v := by
  decide +kernel

def inductionInput (s : Bool) :
    (StripFoldAmbient.reduced (ambient s) (sourceHom s) source_injective).Coloring Color :=
  .mk (fun v => quotientValue (quotientVertex v.val)) (by
    rintro u v ⟨ne,a,b,edge,rfl,rfl⟩
    change quotientValue (quotientVertex (StripFoldAmbient.landing (ambient s) (sourceHom s) a)) ≠
      quotientValue (quotientVertex (StripFoldAmbient.landing (ambient s) (sourceHom s) b))
    rw [quotient_square,quotient_square]
    exact quotient_proper s a b edge (fun eq => ne (Subtype.ext (same_landing s a b eq))))

/-- The initial exterior is the exact readback of a genuine smaller-map
colouring, not a favourable boundary assignment supplied as an axiom. -/
theorem supplied_input (s : Bool) (v : Fin 39) (hv : v ∈ exteriorSet s) :
    StripFoldSurgery.exteriorColour (ambient s) (sourceHom s) source_injective
      (core_stars s) (inductionInput s) v = state s v := by
  have bound := (exterior_live s v).mp hv
  change quotientValue (quotientVertex (StripFoldAmbient.landing (ambient s) (sourceHom s) v)) = _
  rw [quotient_square]
  exact (by decide +kernel : ∀ s (v : Fin 39), v.val < 31 →
    quotientValue (quotientVertex v) = state s v) s v bound

theorem smaller_geometry (s : Bool) :
    (StripFoldSurgery.folded (ambient s) (rotation s) (sourceHom s) source_injective).dual.PlanarBridgelessPlainPrecubic :=
  StripFoldSurgery.induction_geometry (ambient s) (rotation s) (sourceHom s) source_injective
    (core_stars s) (triangular s) (planar s)
theorem strict_darts (s : Bool) :
    Nat.card (StripFoldSurgery.FoldedD (ambient s) (rotation s) (sourceHom s) source_injective) = 218 := by
  have drop := StripFoldSurgery.strict_darts (ambient s) (rotation s) (sourceHom s) source_injective
  rw [dart_count] at drop
  omega

end FourColor.StripNeighbourExample
