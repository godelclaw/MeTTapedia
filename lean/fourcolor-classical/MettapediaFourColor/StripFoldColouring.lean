import MettapediaFourColor.StripFoldCycles
import MettapediaFourColor.StripCyclicReading

/-!
# The actual induction colouring of the path-fold quotient

Every noncollapsed original edge lifts to the contracted map. Exact node
cycles then transport a supplied dart colouring to the simple quotient,
preserving the colour of every surviving dart. Conversely a quotient
colouring pulls back along all darts, including parallel ones.

The induction consumer uses only the colourability of strictly smaller
maps in the explicit planar, bridgeless, plain, precubic class. It does not
use the complete Four Colour theorem. Useful preparation for the omitted
middle vertex and independent geometric occurrence supply remain open.
-/

namespace FourColor.StripFoldSurgery

open SimpleGraph Color TriangleStripAnchors Hypermap
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (data : Data G) (read : input0099.graph →g G) (injective : Function.Injective read)

/-- A genuine quotient edge retains an actual original dart. The two
contracted tree edges are exactly the exclusions needed for lifting. -/
def lift (d : G.Dart)
    (different : StripFoldAmbient.fold G read injective d.fst ≠
      StripFoldAmbient.fold G read injective d.snd) : FoldedD G data read injective := by
  have ab := (fold_read G read injective 12 (Or.inr (Or.inl rfl))).symm
  have bc := (fold_read G read injective 12 (Or.inr (Or.inl rfl))).trans
    (fold_read G read injective 15 (Or.inr (Or.inr rfl))).symm
  have awayA : d ≠ first G read := by
    rintro rfl
    exact different ab
  have awayAr : d ≠ (first G read).symm := by
    rintro rfl
    exact different ab.symm
  have awayB : d ≠ nextOriginal G read := by
    rintro rfl
    exact different bc
  have awayBr : d ≠ (nextOriginal G read).symm := by
    rintro rfl
    exact different bc.symm
  let a : FirstD G data read := contractLift (hez := first_ne G data read) awayA awayAr
  have aProject : contractProj a = d := rfl
  have nextProject := next_projection G data read injective
  have reverseProject := contractProj_edge ((plain_original G data).edge_edge _)
    (next G data read injective)
  rw [next_projection] at reverseProject
  have away : a ≠ next G data read injective := by
    intro same
    exact awayB (aProject.symm.trans ((congrArg contractProj same).trans nextProject))
  have awayReverse : a ≠ (firstMap G data read).edge (next G data read injective) := by
    intro same
    exact awayBr (aProject.symm.trans ((congrArg contractProj same).trans reverseProject))
  exact contractLift (hez := next_ne G data read injective) away awayReverse

theorem project_lift (d : G.Dart)
    (different : StripFoldAmbient.fold G read injective d.fst ≠
      StripFoldAmbient.fold G read injective d.snd) :
    project G data read injective (lift G data read injective d different) = d := rfl

/-- Every remaining vertex has a surviving dart in a connected ambient
graph. The root uses an explicit retained source edge. -/
theorem label_surjective (connected : G.Connected) :
    Function.Surjective (label G data read injective) := by
  have apart : read 11 ≠ read 12 :=
    fun h => (by decide : (11 : Fin 19) ≠ 12) (injective h)
  let _ : Nontrivial V := ⟨⟨read 11,read 12,apart⟩⟩
  intro v
  have live : v.val ≠ read 12 ∧ v.val ≠ read 15 := by
    simpa only [StripFoldAmbient.deleted,Finset.mem_insert,Finset.mem_singleton,not_or] using v.property
  have retained : StripFoldAmbient.fold G read injective v.val = v := by
    apply Subtype.ext
    simp [StripFoldAmbient.fold,StripFoldAmbient.landing,live]
  by_cases root : v.val = read 11
  · let old : G.Dart := ⟨(read 11,read 6),read.map_rel' (by decide +kernel)⟩
    have different : StripFoldAmbient.fold G read injective old.fst ≠
        StripFoldAmbient.fold G read injective old.snd := by
      intro same
      rcases (fold_eq_iff G read injective (read 11) (read 6)).mp same with hit | ⟨_,hit⟩
      · exact (by decide : (11 : Fin 19) ≠ 6) (injective hit)
      · rcases hit with hit | hit | hit
        · exact (by decide : (6 : Fin 19) ≠ 11) (injective hit)
        · exact (by decide : (6 : Fin 19) ≠ 12) (injective hit)
        · exact (by decide : (6 : Fin 19) ≠ 15) (injective hit)
    refine ⟨lift G data read injective old different,?_⟩
    unfold label
    rw [project_lift]
    exact (congrArg (StripFoldAmbient.fold G read injective) root).symm.trans retained
  · obtain ⟨w,edge⟩ := connected.preconnected.exists_adj_of_nontrivial v.val
    let old : G.Dart := ⟨(v.val,w),edge⟩
    have different : StripFoldAmbient.fold G read injective old.fst ≠
        StripFoldAmbient.fold G read injective old.snd := by
      intro same
      rcases (fold_eq_iff G read injective v.val w).mp same with hit | ⟨hit,_⟩
      · exact edge.ne hit
      · rcases hit with hit | hit | hit
        · exact root hit
        · exact live.1 hit
        · exact live.2 hit
    refine ⟨lift G data read injective old different,?_⟩
    unfold label
    rw [project_lift]
    exact retained

/-- Read from a retained vertex cycle; an isolated vertex receives zero. -/
def quotientValue (k : FoldedD G data read injective → Color)
    (v : StripFoldAmbient.Remaining G read) : Color := by
  classical
  exact if h : ∃ d, label G data read injective d = v then k h.choose else 0

variable (cyclic : data.IsVertexwiseCyclic) (tri : ExceptionalOverlap.Triangular data)
include cyclic tri

/-- No supplied colour is changed on a surviving dart. -/
theorem quotientValue_dart (k : FoldedD G data read injective → Color)
    (hk : (folded G data read injective).GraphColoring k)
    (d : FoldedD G data read injective) :
    quotientValue G data read injective k (label G data read injective d) = k d := by
  classical
  unfold quotientValue
  have live : ∃ a, label G data read injective a = label G data read injective d := ⟨d,rfl⟩
  rw [dite_eq_left live]
  exact congr_of_sameCycle hk.node
    ((cnode_iff_label G data read injective cyclic tri _ _).mpr live.choose_spec)

/-- A supplied proper dart colouring reconstructs the actual simple-graph
quotient colouring, with its whole joint witness retained. -/
def quotientOfDarts (k : FoldedD G data read injective → Color)
    (hk : (folded G data read injective).GraphColoring k) :
    (StripFoldAmbient.reduced G read injective).Coloring Color :=
  .mk (quotientValue G data read injective k) (by
    rintro u v ⟨ne,a,b,edge,ha,hb⟩
    let old : G.Dart := ⟨(a,b),edge⟩
    have different : StripFoldAmbient.fold G read injective old.fst ≠
        StripFoldAmbient.fold G read injective old.snd := by
      change StripFoldAmbient.fold G read injective a ≠ StripFoldAmbient.fold G read injective b
      rw [ha,hb]
      exact ne
    let d := lift G data read injective old different
    have left : label G data read injective d = u := by
      unfold label
      rw [show project G data read injective d = old from project_lift G data read injective old different]
      exact ha
    have right : label G data read injective ((folded G data read injective).edge d) = v := by
      unfold label
      rw [project_edge,show project G data read injective d = old from
        project_lift G data read injective old different]
      exact hb
    change quotientValue G data read injective k u ≠ quotientValue G data read injective k v
    rw [← left,← right,quotientValue_dart G data read injective cyclic tri k hk,
      quotientValue_dart G data read injective cyclic tri k hk]
    exact (hk.edge d).symm)

theorem quotientOfDarts_dart (k : FoldedD G data read injective → Color)
    (hk : (folded G data read injective).GraphColoring k)
    (d : FoldedD G data read injective) :
    quotientOfDarts G data read injective cyclic tri k hk (label G data read injective d) = k d :=
  quotientValue_dart G data read injective cyclic tri k hk d

variable (covers : ∀ i ∈ StripSpinePreparation.core, ∀ v, G.Adj (read i) v →
  ∃ j, input0099.graph.Adj i j ∧ read j = v)

include covers in
omit cyclic in
/-- Quotient colours satisfy every actual edge and vertex-cycle constraint,
including the parallel darts retained by the contractions. -/
theorem graphColoring_of_quotient
    (C : (StripFoldAmbient.reduced G read injective).Coloring Color) :
    (folded G data read injective).GraphColoring (fun d => C (label G data read injective d)) where
  edge d := (C.valid (edge_label_adj G data read injective covers d)).symm
  node d := congrArg C (node_label G data read injective tri d)

theorem quotient_dart_roundtrip (k : FoldedD G data read injective → Color)
    (hk : (folded G data read injective).GraphColoring k) :
    (fun d => quotientOfDarts G data read injective cyclic tri k hk
      (label G data read injective d)) = k :=
  funext (quotientOfDarts_dart G data read injective cyclic tri k hk)

include covers in
/-- Connected surrounding maps retain the entire quotient colouring,
not merely its separately observed port colours. -/
theorem quotient_colour_roundtrip (connected : G.Connected)
    (C : (StripFoldAmbient.reduced G read injective).Coloring Color) :
    quotientOfDarts G data read injective cyclic tri
      (fun d => C (label G data read injective d))
      (graphColoring_of_quotient G data read injective tri covers C) = C := by
  ext v
  obtain ⟨d,rfl⟩ := label_surjective G data read injective connected v
  exact quotientOfDarts_dart G data read injective cyclic tri _ _ d

include covers in
/-- Smaller-map induction supplies a literal quotient colouring. This
closes the geometric induction input, independently of the remaining
useful recolouring and occurrence-supply obligations. -/
theorem colour_of_induction (ambient : (original G data).Planar)
    (ih : ∀ {D : Type} [Finite D] (H : Hypermap D), H.PlanarBridgelessPlainPrecubic →
      Nat.card D < Nat.card G.Dart → H.FourColorable) :
    Nonempty ((StripFoldAmbient.reduced G read injective).Coloring Color) := by
  have smaller : Nat.card (FoldedD G data read injective) < Nat.card G.Dart := by
    have decrease := strict_darts G data read injective
    omega
  have colour := ih (folded G data read injective).dual
    (induction_geometry G data read injective covers tri ambient) smaller
  obtain ⟨k,hk⟩ := (Hypermap.fourColorable_dual_iff (G := folded G data read injective)).mp colour
  exact ⟨quotientOfDarts G data read injective cyclic tri k hk⟩

omit cyclic tri [DecidableRel G.Adj] in
theorem exterior_live {v : V} (outside : v ∈ StripSpinePreparation.exterior G read) :
    v ≠ read 12 := by
  intro same
  have absent := (Finset.mem_sdiff.mp outside).2
  apply absent
  exact Finset.mem_image.mpr ⟨12,by decide +kernel,same.symm⟩

/-- Forget the retained core choices while preserving the whole exterior
colouring jointly. The inactive identifiers have no incident edges. -/
def exteriorColour (C : (StripFoldAmbient.reduced G read injective).Coloring Color) :
    (StripSpinePreparation.restricted G (StripSpinePreparation.exterior G read)).Coloring Color :=
  .mk (fun v => C (StripFoldAmbient.fold G read injective v)) (fun {_ _} edge =>
    C.valid (SimpleGraph.map_adj_apply' edge.2.2
      (StripFoldAmbient.uncollapsed G read injective covers
        (exterior_live G read edge.1) (exterior_live G read edge.2.1) edge.2.2)))

include covers in
omit cyclic tri in
/-- Every literal quotient input supplies a compatible five-vertex
preparation. No old core colours or favourable hidden choices are assumed. -/
theorem preparation_of_quotient
    (C : (StripFoldAmbient.reduced G read injective).Coloring Color) :
    ∃ old : (StripSpinePreparation.restricted G
      (StripSpinePreparation.exterior G read ∪ StripSpinePreparation.restored G read)).Coloring Color,
      ∀ x ∈ StripSpinePreparation.exterior G read,
        old x = C (StripFoldAmbient.fold G read injective x) :=
  StripSpinePreparation.initial G read injective covers (exteriorColour G read injective covers C)

include covers in
theorem preparation_of_induction (ambient : (original G data).Planar)
    (ih : ∀ {D : Type} [Finite D] (H : Hypermap D), H.PlanarBridgelessPlainPrecubic →
      Nat.card D < Nat.card G.Dart → H.FourColorable) :
    ∃ C : (StripFoldAmbient.reduced G read injective).Coloring Color,
      ∃ old : (StripSpinePreparation.restricted G
        (StripSpinePreparation.exterior G read ∪ StripSpinePreparation.restored G read)).Coloring Color,
        ∀ x ∈ StripSpinePreparation.exterior G read,
          old x = C (StripFoldAmbient.fold G read injective x) := by
  obtain ⟨C⟩ := colour_of_induction G data read injective cyclic tri covers ambient ih
  exact ⟨C,preparation_of_quotient G read injective covers C⟩

end

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (r : StripCyclicReading.Reading data)
  (cyclic : data.IsVertexwiseCyclic)

include cyclic

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Literal cyclic readings derive the complete stars consumed by the
fold; a separate favourable-colouring guard is not part of recognition. -/
theorem stars_of_reading : ∀ i ∈ StripSpinePreparation.core, ∀ v, G.Adj (r.hom i) v →
    ∃ j, input0099.graph.Adj i j ∧ r.hom j = v := by
  intro i hi v edge
  have index := (by decide +kernel : ∀ i : Fin 19, i ∈ StripSpinePreparation.core → 11 ≤ i.val) i hi
  exact r.core_stars cyclic i index v edge

/-- The geometric reading, smaller-map induction and compatible path
preparation meet in one actual-map consumer. Finding such a reading in a
coverage branch and restoring the three remaining holes are still needed. -/
theorem preparation_of_reading (injective : Function.Injective r.hom)
    (tri : ExceptionalOverlap.Triangular data)
    (ambient : (original G data).Planar)
    (ih : ∀ {D : Type} [Finite D] (H : Hypermap D), H.PlanarBridgelessPlainPrecubic →
      Nat.card D < Nat.card G.Dart → H.FourColorable) :
    ∃ C : (StripFoldAmbient.reduced G r.hom injective).Coloring Color,
      ∃ old : (StripSpinePreparation.restricted G
        (StripSpinePreparation.exterior G r.hom ∪ StripSpinePreparation.restored G r.hom)).Coloring Color,
        ∀ x ∈ StripSpinePreparation.exterior G r.hom,
          old x = C (StripFoldAmbient.fold G r.hom injective x) :=
  preparation_of_induction G data r.hom injective cyclic tri
    (stars_of_reading data r cyclic) ambient ih

end
end FourColor.StripFoldSurgery
