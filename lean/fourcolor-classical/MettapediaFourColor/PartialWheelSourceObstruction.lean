import MettapediaFourColor.GraphTriangulationEuler
import FourColor.Color

/-!
# A partial-wheel source can force an incompatible boundary

A hub of degree seven with four consecutive degree-five petals occurs in a spherical
triangulation. Collapse its core and four independent exterior hats. The
connected quotient extends to a smaller spherical triangulation. Every
colouring of either source forces two retained ports equal, whereas the
original fan with those hats equal requires the ports different.

The obstruction quantifies over every source colouring. It cannot be
removed by choosing another source colouring or by Kempe moves confined
to that source. It does not refute fan reducibility with exterior changes
which split the imposed hat equality, or a different reduction operation.
-/
namespace FourColor.PartialWheelSourceObstruction
open Color SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
set_option maxRecDepth 16384

private theorem connected_of_tour {V : Type} {G : SimpleGraph V}
    (walk : List V) (ne : walk ≠ []) (chain : walk.IsChain G.Adj)
    (covers : ∀ v, v ∈ walk) : G.Connected := by
  classical
  let : Nonempty V := ⟨walk.head ne⟩
  let p := Walk.ofSupport walk ne chain
  have reach (v : V) : G.Reachable (walk.head ne) v := by
    refine ⟨p.takeUntil v ?_⟩
    simpa only [p,Walk.support_ofSupport] using covers v
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

def targetStars : Fin 16 → List (Fin 16) :=
  ![[1, 8, 12, 7, 15],
    [0, 15, 7, 6, 14, 13, 2, 8],
    [1, 13, 5, 3, 9, 8],
    [2, 5, 4, 9],
    [3, 5, 10, 9],
    [2, 13, 14, 6, 11, 10, 4, 3],
    [1, 7, 12, 11, 5, 14],
    [0, 12, 6, 1, 15],
    [0, 1, 2, 9, 10, 11, 12],
    [2, 3, 4, 10, 8],
    [4, 5, 11, 8, 9],
    [5, 6, 12, 8, 10],
    [0, 8, 11, 6, 7],
    [1, 14, 5, 2],
    [1, 6, 5, 13],
    [0, 7, 1]]
private theorem target_symmetric : ∀ u v, v ∈ targetStars u → u ∈ targetStars v := by
  decide +kernel
private theorem target_loopless : ∀ v, v ∉ targetStars v := by decide +kernel
def target : SimpleGraph (Fin 16) where
  Adj u v := v ∈ targetStars u
  symm := ⟨target_symmetric⟩
  loopless := ⟨target_loopless⟩
instance : DecidableRel target.Adj := by unfold target; infer_instance
def targetRows : GraphRotationRows.Rows target :=
  ⟨targetStars,by decide +kernel,fun _ _ => Iff.rfl⟩
def targetRotation := targetRows.rotation
  (⟨(0,1),by decide +kernel⟩ : target.Dart)
theorem target_cyclic : targetRotation.IsVertexwiseCyclic := targetRows.cyclic _
def targetFaceStep (p : Fin 16 × Fin 16) := (p.2,targetRows.next p.2 p.1)
theorem target_triangular : ExceptionalOverlap.Triangular targetRotation := by
  have checked : ∀ u, (targetStars u).all (fun v => decide
      (targetFaceStep (targetFaceStep (targetFaceStep (u,v))) = (u,v))) = true := by
    decide +kernel
  intro d
  apply Dart.ext
  change targetFaceStep (targetFaceStep (targetFaceStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)
def targetTour : List (Fin 16) :=
  [0,1,2,3,9,4,10,5,6,7,12,8,11,8,12,7,15,7,6,14,13,14,6,5,10,4,9,3,2,1,0]
theorem target_connected : target.Connected :=
  connected_of_tour targetTour (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem target_darts : Nat.card target.Dart = 84 := by
  rw [targetRows.dart_count]
  decide +kernel
theorem target_planar : (SimpleGraphBridge.rotationHypermap targetRotation).Planar :=
  (GraphTriangulationEuler.planar_iff_balance targetRotation target_cyclic
    target_connected (GraphTriangulationEuler.covered target_connected)
    target_triangular).mpr (by rw [Nat.card_fin,target_darts])

def sourceStars : Fin 8 → List (Fin 8) :=
  ![[1, 6, 3, 2, 5, 4, 7],
    [0, 7, 4, 5, 6],
    [5, 0, 3],
    [2, 0, 6, 5],
    [1, 7, 0, 5],
    [4, 0, 2, 3, 6, 1],
    [3, 0, 1, 5],
    [4, 1, 0]]
private theorem source_symmetric : ∀ u v, v ∈ sourceStars u → u ∈ sourceStars v := by
  decide +kernel
private theorem source_loopless : ∀ v, v ∉ sourceStars v := by decide +kernel
def source : SimpleGraph (Fin 8) where
  Adj u v := v ∈ sourceStars u
  symm := ⟨source_symmetric⟩
  loopless := ⟨source_loopless⟩
instance : DecidableRel source.Adj := by unfold source; infer_instance
def sourceRows : GraphRotationRows.Rows source :=
  ⟨sourceStars,by decide +kernel,fun _ _ => Iff.rfl⟩
def sourceRotation := sourceRows.rotation
  (⟨(0,1),by decide +kernel⟩ : source.Dart)
theorem source_cyclic : sourceRotation.IsVertexwiseCyclic := sourceRows.cyclic _
def sourceFaceStep (p : Fin 8 × Fin 8) := (p.2,sourceRows.next p.2 p.1)
theorem source_triangular : ExceptionalOverlap.Triangular sourceRotation := by
  have checked : ∀ u, (sourceStars u).all (fun v => decide
      (sourceFaceStep (sourceFaceStep (sourceFaceStep (u,v))) = (u,v))) = true := by
    decide +kernel
  intro d
  apply Dart.ext
  change sourceFaceStep (sourceFaceStep (sourceFaceStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)
def sourceTour : List (Fin 8) :=
  [0, 1, 4, 5, 2, 3, 6, 3, 2, 5, 4, 7, 4, 1, 0]
theorem source_connected : source.Connected :=
  connected_of_tour sourceTour (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem source_darts : Nat.card source.Dart = 36 := by
  rw [sourceRows.dart_count]
  decide +kernel
theorem source_planar : (SimpleGraphBridge.rotationHypermap sourceRotation).Planar :=
  (GraphTriangulationEuler.planar_iff_balance sourceRotation source_cyclic
    source_connected (GraphTriangulationEuler.covered source_connected)
    source_triangular).mpr (by rw [Nat.card_fin,source_darts])

def core : Finset (Fin 16) := {8,9,10,11,12}
def image : Fin 16 → Fin 8 := ![0,1,0,2,0,3,0,4,0,0,0,0,0,5,6,7]
def quotientStars : Fin 8 → List (Fin 8) :=
  ![[1, 2, 3, 4, 5, 6, 7],
    [0, 4, 5, 6, 7],
    [0, 3],
    [0, 2, 5, 6],
    [0, 1, 7],
    [0, 1, 3, 6],
    [0, 1, 3, 5],
    [0, 1, 4]]
private theorem quotient_symmetric : ∀ u v, v ∈ quotientStars u → u ∈ quotientStars v := by
  decide +kernel
private theorem quotient_loopless : ∀ v, v ∉ quotientStars v := by decide +kernel
def quotient : SimpleGraph (Fin 8) where
  Adj u v := v ∈ quotientStars u
  symm := ⟨quotient_symmetric⟩
  loopless := ⟨quotient_loopless⟩
instance : DecidableRel quotient.Adj := by unfold quotient; infer_instance
instance : DecidableRel (target.map image).Adj := by
  intro u v
  change Decidable (u ≠ v ∧ ∃ a b : Fin 16,
    target.Adj a b ∧ image a = u ∧ image b = v)
  infer_instance

theorem exact_quotient : target.map image = quotient := by
  ext u v
  exact (by decide +kernel : ∀ u v, (target.map image).Adj u v ↔ quotient.Adj u v) u v

theorem quotient_subgraph : quotient ≤ source := by
  exact (by decide +kernel : ∀ u v, quotient.Adj u v → source.Adj u v)


theorem image_surjective : Function.Surjective image := by decide +kernel

theorem quotient_edges : ∀ u v, target.Adj u v → image u ≠ image v →
    source.Adj (image u) (image v) := by decide +kernel

theorem singleton_fibres : ∀ u v, image u = image v → image u = 0 ∨ u = v := by
  decide +kernel

def hats : Finset (Fin 16) := {0,2,4,6}
theorem hats_independent : ∀ u ∈ hats, ∀ v ∈ hats, ¬ target.Adj u v := by
  decide +kernel

theorem collapsed_cluster : ∀ v, image v = 0 ↔ v ∈ core ∨ v ∈ hats := by
  decide +kernel

theorem core_profile : ∀ v ∈ core, (targetStars v).length = if v=8 then 7 else 5 := by
  decide +kernel

theorem consecutive_petals : targetStars 8 = [0,1,2,9,10,11,12] := rfl

def clusterTour : List {v : Fin 16 // image v = 0} :=
  [⟨0,by decide +kernel⟩,
    ⟨8,by decide +kernel⟩,
    ⟨2,by decide +kernel⟩,
    ⟨9,by decide +kernel⟩,
    ⟨4,by decide +kernel⟩,
    ⟨10,by decide +kernel⟩,
    ⟨11,by decide +kernel⟩,
    ⟨6,by decide +kernel⟩,
    ⟨12,by decide +kernel⟩,
    ⟨6,by decide +kernel⟩,
    ⟨11,by decide +kernel⟩,
    ⟨10,by decide +kernel⟩,
    ⟨4,by decide +kernel⟩,
    ⟨9,by decide +kernel⟩,
    ⟨2,by decide +kernel⟩,
    ⟨8,by decide +kernel⟩,
    ⟨0,by decide +kernel⟩]
theorem cluster_connected : (target.induce {v | image v = 0}).Connected :=
  connected_of_tour clusterTour (by decide +kernel) (by decide +kernel) (by
    intro v
    have member : v.val ∈ clusterTour.map Subtype.val :=
      (by decide +kernel : ∀ x : Fin 16, image x = 0 → x ∈ clusterTour.map Subtype.val)
        v.val v.property
    obtain ⟨u,mem,same⟩ := List.mem_map.mp member
    exact (Subtype.ext same) ▸ mem)

theorem strict_dart_descent : Nat.card source.Dart < Nat.card target.Dart := by
  rw [source_darts,target_darts]
  decide +kernel

private theorem native_degree (v : Fin 16) : target.degree v = (targetStars v).length := by
  classical
  have same : target.degree v =
      @SimpleGraph.degree (Fin 16) target v (Subtype.fintype _) :=
    congrArg (@SimpleGraph.degree (Fin 16) target v) (Subsingleton.elim _ _)
  rw [same]
  exact targetRows.degree v

theorem actual_core_degrees (v : Fin 16) (inside : v ∈ core) :
    target.degree v = if v=8 then 7 else 5 :=
  (native_degree v).trans (core_profile v inside)

theorem other_rim_degrees (v : Fin 16) (edge : target.Adj 8 v) (outside : v ∉ core) :
    5 ≤ target.degree v := by
  rw [native_degree]
  exact (by decide +kernel : ∀ v, target.Adj 8 v → v ∉ core →
    5 ≤ (targetStars v).length) v edge outside

/-- Every fibre of the geometric quotient is connected; singleton fibres
are retained vertices. The larger source only adds two planar constraints. -/
theorem fibres_connected (i : Fin 8) : (target.induce {v | image v = i}).Connected := by
  by_cases zero : i = 0
  · subst i; exact cluster_connected
  · obtain ⟨v,hit⟩ := image_surjective i
    let : Nonempty {v | image v = i} := ⟨⟨v,hit⟩⟩
    constructor
    intro x y
    have same : x = y := by
      rcases singleton_fibres x.val y.val (x.property.trans y.property.symm) with bad | equal
      · exact False.elim (zero (x.property.symm.trans bad))
      · exact Subtype.ext equal
    subst y
    exact .refl x

def sourceValues : Fin 8 → Color := ![c0,c1,c3,c1,c3,c2,c3,c2]
def sourceColouring : source.Coloring Color :=
  .mk sourceValues (fun {u v} edge =>
    (by decide +kernel : ∀ u v, source.Adj u v → sourceValues u ≠ sourceValues v) u v edge)
def targetValues : Fin 16 → Color := ![c2,c1,c2,c0,c3,c1,c2,c0,c0,c1,c2,c3,c1,c0,c3,c3]
def targetColouring : target.Coloring Color :=
  .mk targetValues (fun {u v} edge =>
    (by decide +kernel : ∀ u v, target.Adj u v → targetValues u ≠ targetValues v) u v edge)

/-- The three rim vertices outside the prescribed run satisfy the lower
bound five; their degrees need not be six. -/
theorem residual_rim_profile :
    (targetStars 0).length = 5 ∧ (targetStars 1).length = 8 ∧
    (targetStars 2).length = 6 := by decide +kernel

def quotientColouring : quotient.Coloring Color :=
  .mk sourceValues (fun edge => sourceColouring.valid (quotient_subgraph edge))

private theorem fourth_unique : ∀ a b c d e : Color,
    a ≠ b → a ≠ c → b ≠ c → d ≠ a → d ≠ b → d ≠ c →
    e ≠ a → e ≠ b → e ≠ c → d = e := by
  intro a b c d e hab hac hbc hda hdb hdc hea heb hec
  cases a <;> cases b <;> cases c <;> simp_all <;>
    cases d <;> simp_all <;> cases e <;> simp_all

/-- The two ports share a triangle in the smaller graph. -/
theorem source_forces_ports (C : source.Coloring Color) : C 1 = C 3 :=
  fourth_unique (C 0) (C 5) (C 6) (C 1) (C 3)
    (C.valid (by decide +kernel)) (C.valid (by decide +kernel))
    (C.valid (by decide +kernel)) (C.valid (by decide +kernel))
    (C.valid (by decide +kernel)) (C.valid (by decide +kernel))
    (C.valid (by decide +kernel)) (C.valid (by decide +kernel))
    (C.valid (by decide +kernel))

/-- The fan imposes the opposite condition if the retained hats stay equal. -/
theorem target_separates_ports (D : target.Coloring Color)
    (h04 : D 0 = D 4) (h46 : D 4 = D 6) : D 1 ≠ D 5 := by
  have force : D 8 = D 5 := by
    apply fourth_unique (D 10) (D 11) (D 4) (D 8) (D 5)
    · exact D.valid (by decide +kernel)
    · exact D.valid (by decide +kernel)
    · rw [h46]; exact D.valid (by decide +kernel)
    · exact D.valid (by decide +kernel)
    · exact D.valid (by decide +kernel)
    · rw [← h04]; exact D.valid (by decide +kernel)
    · exact D.valid (by decide +kernel)
    · exact D.valid (by decide +kernel)
    · exact D.valid (by decide +kernel)
  intro equal
  exact D.valid (by decide +kernel : target.Adj 8 1) (force.trans equal.symm)

/-- Every complete colouring must split the retained hats. The outer
triangle forces the same two ports equal which the inner fan separates. -/
theorem hats_cannot_be_monochromatic (D : target.Coloring Color) :
    ¬ (D 0 = D 2 ∧ D 2 = D 4 ∧ D 4 = D 6) := by
  rintro ⟨h02,h24,h46⟩
  apply target_separates_ports D (h02.trans h24) h46
  apply fourth_unique (D 2) (D 13) (D 14) (D 1) (D 5)
  · exact D.valid (by decide +kernel)
  · rw [h24,h46]; exact D.valid (by decide +kernel)
  · exact D.valid (by decide +kernel)
  · exact D.valid (by decide +kernel)
  · exact D.valid (by decide +kernel)
  · exact D.valid (by decide +kernel)
  · rw [h24]; exact D.valid (by decide +kernel)
  · exact D.valid (by decide +kernel)
  · exact D.valid (by decide +kernel)

def Retains (C : Fin 8 → Color) (D : target.Coloring Color) : Prop :=
  ∀ v, v ∉ core → D v = C (image v)

/-- Quantifies over all source colourings, without an assumed good choice. -/
theorem no_reconstruction_of_equal_ports (C : Fin 8 → Color) (equal : C 1 = C 3) :
    ¬ ∃ D : target.Coloring Color, Retains C D := by
  rintro ⟨D,keep⟩
  have agree (v : Fin 16) (outside : v ∉ core) : D v = C (image v) := keep v outside
  have h04 : D 0 = D 4 := (agree 0 (by decide +kernel)).trans
    (agree 4 (by decide +kernel)).symm
  have h46 : D 4 = D 6 := (agree 4 (by decide +kernel)).trans
    (agree 6 (by decide +kernel)).symm
  apply target_separates_ports D h04 h46
  calc
    D 1 = C 1 := agree 1 (by decide +kernel)
    _ = C 3 := equal
    _ = D 5 := (agree 5 (by decide +kernel)).symm

theorem no_exterior_preserving_reconstruction (C : source.Coloring Color) :
    ¬ ∃ D : target.Coloring Color, Retains C D :=
  no_reconstruction_of_equal_ports C (source_forces_ports C)

theorem quotient_forces_ports (C : quotient.Coloring Color) : C 1 = C 3 :=
  fourth_unique (C 0) (C 5) (C 6) (C 1) (C 3)
    (C.valid (by decide +kernel)) (C.valid (by decide +kernel))
    (C.valid (by decide +kernel)) (C.valid (by decide +kernel))
    (C.valid (by decide +kernel)) (C.valid (by decide +kernel))
    (C.valid (by decide +kernel)) (C.valid (by decide +kernel))
    (C.valid (by decide +kernel))

/-- Even unrestricted choice of a colouring of the exact quotient cannot
supply the proposed fixed-exterior reconstruction. -/
theorem no_quotient_reconstruction (C : quotient.Coloring Color) :
    ¬ ∃ D : target.Coloring Color, Retains C D :=
  no_reconstruction_of_equal_ports C (quotient_forces_ports C)

/-- Both graphs are actually colourable. What fails is the claimed
reconstruction which retains the quotient's imposed exterior equality. -/
theorem physical_obstruction :
    (SimpleGraphBridge.rotationHypermap targetRotation).Planar ∧
    (SimpleGraphBridge.rotationHypermap sourceRotation).Planar ∧
    (target.induce {v | image v = 0}).Connected ∧
    Nat.card source.Dart < Nat.card target.Dart ∧
    Nonempty (source.Coloring Color) ∧ Nonempty (target.Coloring Color) ∧
    (∀ C : source.Coloring Color, ¬ ∃ D : target.Coloring Color, Retains C D) :=
  ⟨target_planar,source_planar,cluster_connected,strict_dart_descent,
    ⟨sourceColouring⟩,⟨targetColouring⟩,no_exterior_preserving_reconstruction⟩
/-- Native geometry and all source-choice quantifiers belong to the same
witness. In particular, the three unspecified rim degrees are at least five. -/
theorem physical_quotient_obstruction :
    (SimpleGraphBridge.rotationHypermap targetRotation).Planar ∧
    (SimpleGraphBridge.rotationHypermap sourceRotation).Planar ∧
    target.map image = quotient ∧ quotient ≤ source ∧
    (∀ i : Fin 8, (target.induce {v | image v = i}).Connected) ∧
    (∀ v ∈ core, target.degree v = if v=8 then 7 else 5) ∧
    (∀ v, target.Adj 8 v → v ∉ core → 5 ≤ target.degree v) ∧
    Nat.card source.Dart < Nat.card target.Dart ∧
    Nonempty (quotient.Coloring Color) ∧
    (∀ C : quotient.Coloring Color, ¬ ∃ D : target.Coloring Color, Retains C D) :=
  ⟨target_planar,source_planar,exact_quotient,quotient_subgraph,fibres_connected,
    actual_core_degrees,other_rim_degrees,strict_dart_descent,⟨quotientColouring⟩,
    no_quotient_reconstruction⟩

end FourColor.PartialWheelSourceObstruction
