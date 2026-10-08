import MettapediaFourColor.StripFoldAmbient
import MettapediaFourColor.GraphColoringBridge
import MettapediaFourColor.PlanarGraphBoundaryClosure
import MettapediaFourColor.ExceptionalOverlap
import FourColor.Kempe

/-!
# The strip path fold as two actual planar contractions

The reference contraction removes both darts of a selected edge. Two such
operations fold the core path 0--1--4. The intermediate map retains parallel
edges, rather than silently identifying their darts. Its planar, plain and
loopless geometry follows in arbitrary surrounding graphs. Every surviving
dart retains its exact endpoint labels under the already defined vertex fold.

This supplies a smaller planar map. Removing the parallel edges, identifying
its node orbits with the simple quotient vertices, and selecting a useful
colouring remain separate obligations.
-/

namespace FourColor.Hypermap

open Equiv Equiv.Perm

variable {D W : Type*} [DecidableEq D] {H : Hypermap D} {z : D}
  {hne : H.edge z ≠ z}

/-- A contraction preserves a joint vertex label when the two contracted
ends have that same label. -/
theorem contract_preserves_label (plain : H.Plain)
    (nofixed : ∀ d, H.node d ≠ d) (label : D → W)
    (step : ∀ d, label (H.node d) = label d)
    (ends : label z = label (H.edge z))
    (d : Walkup (H.walkupN z) (contractDart H z hne)) :
    label (contractProj ((H.contract z hne).node d)) = label (contractProj d) := by
  rw [contractProj_node plain nofixed]
  split
  · rename_i hit
    calc label (H.node (H.edge z)) = label (H.edge z) := step _
      _ = label z := ends.symm
      _ = label (H.node (contractProj d)) := (congrArg label hit).symm
      _ = label (contractProj d) := step _
  · split
    · rename_i hit
      calc label (H.node z) = label z := step _
        _ = label (H.edge z) := ends
        _ = label (H.node (contractProj d)) := (congrArg label hit).symm
        _ = label (contractProj d) := step _
    · exact step _

/-- Joining two different vertex labels cannot create a fixed node dart.
No injectivity between all labels is assumed. -/
theorem contract_node_ne_of_labels (plain : H.Plain)
    (nofixed : ∀ d, H.node d ≠ d) (label : D → W)
    (step : ∀ d, label (H.node d) = label d)
    (ends : label z ≠ label (H.edge z)) :
    ∀ d : Walkup (H.walkupN z) (contractDart H z hne),
      (H.contract z hne).node d ≠ d := by
  intro d fixed
  have eq := contractProj_node (hez := hne) plain nofixed d
  rw [fixed] at eq
  by_cases first : H.node (contractProj d) = z
  · rw [ite_eq_left first] at eq
    apply ends
    calc label z = label (contractProj d) := by simpa only [first] using step (contractProj d)
      _ = label (H.node (H.edge z)) := congrArg label eq
      _ = label (H.edge z) := step _
  · rw [ite_eq_right first] at eq
    by_cases second : H.node (contractProj d) = H.edge z
    · rw [ite_eq_left second] at eq
      apply ends
      calc label z = label (H.node z) := (step _).symm
        _ = label (contractProj d) := congrArg label eq.symm
        _ = label (H.edge z) := by simpa only [second] using (step (contractProj d)).symm
    · rw [ite_eq_right second] at eq
      exact nofixed _ eq.symm

/-- Contracting an edge only skips darts in the old facial cycles. -/
theorem contract_cface [Finite D]
    (u v : Walkup (H.walkupN z) (contractDart H z hne)) :
    (H.contract z hne).CFace u v ↔ H.CFace (contractProj u) (contractProj v) :=
  (sameCycle_skip (skip H.face z) (contractDart H z hne) u v).trans
    (sameCycle_skip H.face z u.val v.val)

/-- The dual of a contraction remains precubic when the original dual is.
This follows from inclusion of the actual facial orbits. -/
theorem contract_dual_precubic [Finite D] (bound : H.dual.Precubic) :
    (H.contract z hne).dual.Precubic := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  intro d
  have sub : (orbitList (H.contract z hne).face d).map contractProj ⊆
      orbitList H.face (contractProj d) := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    exact mem_orbitList.mpr ((contract_cface d v).mp (mem_orbitList.mp hv))
  have nodup : ((orbitList (H.contract z hne).face d).map contractProj).Nodup :=
    List.Nodup.map_on (fun _ _ _ _ same => contractProj_injective same)
      (nodup_orbitList _ _)
  have size := (List.subperm_of_subset nodup sub).length_le
  simp only [List.length_map,length_orbitList] at size
  have old := bound (contractProj d)
  simpa only [dual_node,minimalPeriod_inv] using size.trans
    (show Function.minimalPeriod H.face (contractProj d) ≤ 3 by
      simpa only [dual_node,minimalPeriod_inv] using old)

end FourColor.Hypermap

namespace FourColor.StripFoldSurgery

open SimpleGraph Color TriangleStripAnchors
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open SimpleGraphBridge Hypermap PlanarGraphBoundaryClosure

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (data : Data G) (read : input0099.graph →g G) (injective : Function.Injective read)

abbrev original := rotationHypermap data

def first : G.Dart := ⟨(read 11,read 12),read.map_rel' (by decide +kernel)⟩
def nextOriginal : G.Dart := ⟨(read 12,read 15),read.map_rel' (by decide +kernel)⟩

theorem plain_original : (original G data).Plain :=
  ⟨fun d => d.symm_symm,fun d => d.symm_ne⟩

theorem first_ne : (original G data).edge (first G read) ≠ first G read :=
  (first G read).symm_ne

abbrev firstMap := (original G data).contract (first G read) (first_ne G data read)
abbrev FirstD := Walkup ((original G data).walkupN (first G read))
  (contractDart (original G data) (first G read) (first_ne G data read))

include injective

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem next_ne_first : nextOriginal G read ≠ first G read := by
  intro same
  have h := injective (congrArg (fun d : G.Dart => d.fst) same)
  exact (by decide +kernel : (12 : Fin 19) ≠ 11) h

theorem next_ne_reverse : nextOriginal G read ≠ (original G data).edge (first G read) := by
  intro same
  have h := injective (congrArg (fun d : G.Dart => d.snd) same)
  exact (by decide +kernel : (15 : Fin 19) ≠ 11) h

def next : FirstD G data read :=
  contractLift (G := original G data) (z := first G read)
    (hez := first_ne G data read) (next_ne_first G read injective)
    (next_ne_reverse G data read injective)

theorem next_projection : contractProj (next G data read injective) = nextOriginal G read := rfl

omit injective in
theorem first_plain : (firstMap G data read).Plain := contract_plain (plain_original G data)

theorem next_ne : (firstMap G data read).edge (next G data read injective) ≠
    next G data read injective := (first_plain G data read).edge_ne _

abbrev folded := (firstMap G data read).contract (next G data read injective)
  (next_ne G data read injective)
abbrev FoldedD := Walkup ((firstMap G data read).walkupN (next G data read injective))
  (contractDart (firstMap G data read) (next G data read injective)
    (next_ne G data read injective))

def project (d : FoldedD G data read injective) : G.Dart :=
  contractProj (contractProj d)

def label (d : FoldedD G data read injective) : StripFoldAmbient.Remaining G read :=
  StripFoldAmbient.fold G read injective (project G data read injective d).fst

/-- All surviving oriented edges keep their two original endpoint readings. -/
theorem project_edge (d : FoldedD G data read injective) :
    project G data read injective ((folded G data read injective).edge d) =
      (project G data read injective d).symm := by
  unfold project
  rw [contractProj_edge ((first_plain G data read).edge_edge _),
    contractProj_edge ((plain_original G data).edge_edge _)]
  rfl

theorem planar (ambient : (original G data).Planar) :
    (folded G data read injective).Planar :=
  contract_planar (contract_planar ambient)

theorem plain : (folded G data read injective).Plain :=
  contract_plain (first_plain G data read)

theorem strict_darts : Nat.card G.Dart = Nat.card (FoldedD G data read injective) + 4 := by
  have a := card_contract (G := original G data) (z := first G read)
    (hez := first_ne G data read)
  have b := card_contract (G := firstMap G data read) (z := next G data read injective)
    (hez := next_ne G data read injective)
  change Nat.card G.Dart = Nat.card (FirstD G data read) + 2 at a
  change Nat.card (FirstD G data read) = Nat.card (FoldedD G data read injective) + 2 at b
  omega

omit injective read in
/-- Triangular face closure forbids a one-dart vertex rotation. -/
theorem original_node_ne (tri : ExceptionalOverlap.Triangular data) :
    ∀ d : G.Dart, (original G data).node d ≠ d := by
  intro d fixed
  have rot : data.vertexRotation d = d := by
    change data.vertexRotation.symm d = d at fixed
    have h := congrArg data.vertexRotation fixed
    simpa only [Equiv.apply_symm_apply] using h.symm
  have bad := ExceptionalOverlap.consecutive_adjacent data tri d
  rw [rot] at bad
  exact bad.ne rfl

theorem first_node_ne (tri : ExceptionalOverlap.Triangular data) :
    ∀ d : FirstD G data read, (firstMap G data read).node d ≠ d := by
  apply contract_node_ne_of_labels (plain_original G data) (original_node_ne G data tri)
    (fun d : G.Dart => d.fst) (rotationHypermap_node_fst data)
  intro same
  exact (by decide +kernel : (11 : Fin 19) ≠ 12) (injective same)

omit [Fintype V] [DecidableRel G.Adj] in
theorem fold_read (i : Fin 19) (hi : i = 11 ∨ i = 12 ∨ i = 15) :
    StripFoldAmbient.fold G read injective (read i) =
      StripFoldAmbient.fold G read injective (read 11) := by
  apply Subtype.ext
  rcases hi with rfl | rfl | rfl
  · rfl
  · have h11 : read 11 ≠ read 12 ∧ read 11 ≠ read 15 :=
      ⟨fun h => (by decide : (11 : Fin 19) ≠ 12) (injective h),
       fun h => (by decide : (11 : Fin 19) ≠ 15) (injective h)⟩
    simp [StripFoldAmbient.fold,StripFoldAmbient.landing,h11]
  · have h11 : read 11 ≠ read 12 ∧ read 11 ≠ read 15 :=
      ⟨fun h => (by decide : (11 : Fin 19) ≠ 12) (injective h),
       fun h => (by decide : (11 : Fin 19) ≠ 15) (injective h)⟩
    simp [StripFoldAmbient.fold,StripFoldAmbient.landing,h11]

/-- The whole vertex-fold observation is preserved, including joint labels
of darts that began at different contracted core vertices. -/
theorem node_label (tri : ExceptionalOverlap.Triangular data)
    (d : FoldedD G data read injective) :
    label G data read injective ((folded G data read injective).node d) =
      label G data read injective d := by
  let L := fun d : G.Dart => StripFoldAmbient.fold G read injective d.fst
  have oldStep : ∀ d, L ((original G data).node d) = L d := by
    intro d; exact congrArg (StripFoldAmbient.fold G read injective)
      (rotationHypermap_node_fst data d)
  have firstEnds : L (first G read) = L ((original G data).edge (first G read)) :=
    (fold_read G read injective 12 (Or.inr (Or.inl rfl))).symm
  have firstStep := contract_preserves_label (hne := first_ne G data read)
    (plain_original G data) (original_node_ne G data tri) L oldStep firstEnds
  change L (contractProj (contractProj ((folded G data read injective).node d))) =
    L (contractProj (contractProj d))
  apply contract_preserves_label (plain := first_plain G data read)
    (nofixed := first_node_ne G data read injective tri)
    (label := fun a => L (contractProj a)) firstStep
  rw [contractProj_edge ((plain_original G data).edge_edge _),next_projection]
  exact (fold_read G read injective 12 (Or.inr (Or.inl rfl))).trans
    (fold_read G read injective 15 (Or.inr (Or.inr rfl))).symm

omit [Fintype V] [DecidableRel G.Adj] in
theorem landing_read_same (j : Fin 19)
    (same : StripFoldAmbient.landing G read (read j) = read 11) :
    j = 11 ∨ j = 12 ∨ j = 15 := by
  unfold StripFoldAmbient.landing at same
  split at same
  · rename_i hit
    rcases hit with hit | hit
    · exact Or.inr (Or.inl (injective hit))
    · exact Or.inr (Or.inr (injective hit))
  · exact Or.inl (injective same)

variable (covers : ∀ i ∈ StripSpinePreparation.core, ∀ v, G.Adj (read i) v →
  ∃ j, input0099.graph.Adj i j ∧ read j = v)

include covers in
omit [Fintype V] [DecidableRel G.Adj] in
theorem collapsed_middle {v : V} (edge : G.Adj (read 12) v)
    (same : StripFoldAmbient.fold G read injective (read 12) =
      StripFoldAmbient.fold G read injective v) : v = read 11 ∨ v = read 15 := by
  obtain ⟨j,adj,rfl⟩ := covers 12 (by decide +kernel) v edge
  have land := congrArg Subtype.val same.symm
  change StripFoldAmbient.landing G read (read j) =
    StripFoldAmbient.landing G read (read 12) at land
  rw [show StripFoldAmbient.landing G read (read 12) = read 11 by
    simp [StripFoldAmbient.landing]] at land
  rcases landing_read_same G read injective j land with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact False.elim (adj.ne rfl)
  · exact Or.inr rfl

include covers in
/-- The only edges whose endpoint labels coincide are the two contracted
tree edges. Complete core stars rule out a hidden third edge. -/
theorem collapsed_tree {u v : V} (edge : G.Adj u v)
    (same : StripFoldAmbient.fold G read injective u =
      StripFoldAmbient.fold G read injective v) :
    (u = read 11 ∧ v = read 12) ∨ (u = read 12 ∧ v = read 11) ∨
    (u = read 12 ∧ v = read 15) ∨ (u = read 15 ∧ v = read 12) := by
  by_cases um : u = read 12
  · subst u
    rcases collapsed_middle G read injective covers edge same with h | h
    · exact Or.inr (Or.inl ⟨rfl,h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))
  · by_cases vm : v = read 12
    · subst v
      rcases collapsed_middle G read injective covers edge.symm same.symm with h | h
      · exact Or.inl ⟨h,rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨h,rfl⟩))
    · exact False.elim (StripFoldAmbient.uncollapsed G read injective covers um vm edge same)

theorem project_ne_first (d : FoldedD G data read injective) :
    project G data read injective d ≠ first G read := contractProj_ne_z (contractProj d)

theorem project_ne_first_reverse (d : FoldedD G data read injective) :
    project G data read injective d ≠ (first G read).symm :=
  contractProj_ne_ez (contractProj d)

theorem project_ne_next (d : FoldedD G data read injective) :
    project G data read injective d ≠ nextOriginal G read := by
  intro same
  have hit : contractProj d = next G data read injective :=
    contractProj_injective (same.trans (next_projection G data read injective).symm)
  exact contractProj_ne_z d hit

theorem project_ne_next_reverse (d : FoldedD G data read injective) :
    project G data read injective d ≠ (nextOriginal G read).symm := by
  intro same
  have edge : contractProj ((firstMap G data read).edge (next G data read injective)) =
      (nextOriginal G read).symm := by
    rw [contractProj_edge ((plain_original G data).edge_edge _),next_projection]
    rfl
  have hit : contractProj d = (firstMap G data read).edge (next G data read injective) :=
    contractProj_injective (same.trans edge.symm)
  exact contractProj_ne_ez d hit

include covers in
/-- Every surviving edge has distinct literal quotient endpoints. -/
theorem endpoint_labels_ne (d : FoldedD G data read injective) :
    StripFoldAmbient.fold G read injective (project G data read injective d).fst ≠
      StripFoldAmbient.fold G read injective (project G data read injective d).snd := by
  intro same
  rcases collapsed_tree G read injective covers (project G data read injective d).adj same
    with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · exact project_ne_first G data read injective d (Dart.ext _ _ (Prod.ext a b))
  · exact project_ne_first_reverse G data read injective d (Dart.ext _ _ (Prod.ext a b))
  · exact project_ne_next G data read injective d (Dart.ext _ _ (Prod.ext a b))
  · exact project_ne_next_reverse G data read injective d (Dart.ext _ _ (Prod.ext a b))

include covers in
/-- Parallel darts observe genuine edges of the same simple quotient. -/
theorem edge_label_adj (d : FoldedD G data read injective) :
    (StripFoldAmbient.reduced G read injective).Adj
      (label G data read injective d)
      (label G data read injective ((folded G data read injective).edge d)) := by
  change (G.map (StripFoldAmbient.fold G read injective)).Adj
    (StripFoldAmbient.fold G read injective (project G data read injective d).fst)
    (StripFoldAmbient.fold G read injective
      (project G data read injective ((folded G data read injective).edge d)).fst)
  rw [project_edge]
  exact SimpleGraph.map_adj_apply' (project G data read injective d).adj
    (endpoint_labels_ne G data read injective covers d)

include covers in
/-- Both contractions are loopless in the actual surrounding map.
Parallel edges remain distinct and do not count as loops. -/
theorem loopless (tri : ExceptionalOverlap.Triangular data) :
    (folded G data read injective).Loopless := by
  intro d cycle
  have same := congr_of_sameCycle (F := label G data read injective)
    (node_label G data read injective tri) cycle
  change StripFoldAmbient.fold G read injective (project G data read injective d).fst =
    StripFoldAmbient.fold G read injective
      (project G data read injective ((folded G data read injective).edge d)).fst at same
  rw [project_edge] at same
  exact endpoint_labels_ne G data read injective covers d same

theorem dual_precubic (tri : ExceptionalOverlap.Triangular data) :
    (folded G data read injective).dual.Precubic := by
  have cubic : (view (original G data)).Cubic := by
    constructor
    · intro d _
      exact tri d
    · intro d _
      exact face_ne (original G data) (rotationHypermap_edge data)
        (rotationHypermap_node_fst data) d
  have base : (original G data).dual.Precubic :=
    (precubic_mirror _).mp cubic.precubic
  exact contract_dual_precubic (contract_dual_precubic base)

include covers in
/-- The actual smaller dual belongs to the reference induction class.
No complete colouring theorem or catalogue certificate is used here. -/
theorem induction_geometry (tri : ExceptionalOverlap.Triangular data)
    (ambient : (original G data).Planar) :
    (folded G data read injective).dual.PlanarBridgelessPlainPrecubic :=
  ⟨⟨⟨(planar_dual _).mpr (planar G data read injective ambient),
      (bridgeless_dual _).mpr (loopless G data read injective covers tri)⟩,
    (plain_dual _).mpr (plain G data read injective)⟩,
    dual_precubic G data read injective tri⟩

end
end FourColor.StripFoldSurgery
