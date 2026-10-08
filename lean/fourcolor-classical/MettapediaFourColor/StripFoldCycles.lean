import MettapediaFourColor.StripFoldSurgery

/-!
# Vertex cycles of the strip path fold

The contraction formulas from Gonthier's development and Emery's Lean port
identify the two joined vertex cycles. Applying this law twice identifies
the folded map's vertex cycles with the literal quotient labels, while
retaining every surviving dart and every parallel edge.
-/

namespace FourColor

open Equiv Equiv.Perm

variable {D : Type*} [DecidableEq D] [Finite D]

/-- The orbit relation after joining two different cycles. The proof uses
the reference permutation's exact adjoined relation. -/
theorem sameCycle_swap_merge (g : Perm D) {a b : D} (apart : a ≠ b)
    (different : ¬ g.SameCycle a b) (u v : D) :
    (swap a b * g).SameCycle u v ↔
      g.SameCycle u v ∨ (g.SameCycle u a ∧ g.SameCycle v b) ∨
        (g.SameCycle u b ∧ g.SameCycle v a) := by
  let _ : Fintype D := Fintype.ofFinite D
  have joined := (sameCycle_swap_mul_iff g apart).mpr different
  have relation : SameCycle.setoid (swap a b * g) = Setoid.adjoin (SameCycle.setoid g) a b := by
    rw [← Setoid.adjoin_eq_self_of (r := SameCycle.setoid (swap a b * g)) joined]
    exact adjoin_sameCycle_swap_mul g a b
  exact Iff.of_eq (congrArg (fun s : Setoid D => s.r u v) relation)

namespace Hypermap

variable {H : Hypermap D} {z : D} {hne : H.edge z ≠ z}

/-- Contracting a non-loop joins its two vertex cycles and leaves every
other vertex cycle intact. -/
theorem contract_cnode (plain : H.Plain) (nofixed : ∀ d, H.node d ≠ d)
    (loopless : H.Loopless)
    (u v : Walkup (H.walkupN z) (contractDart H z hne)) :
    (H.contract z hne).CNode u v ↔
      H.CNode (contractProj u) (contractProj v) ∨
        (H.CNode (contractProj u) z ∧ H.CNode (contractProj v) (H.edge z)) ∨
        (H.CNode (contractProj u) (H.edge z) ∧ H.CNode (contractProj v) z) := by
  classical
  have normal : ¬ H.GLink z z := by
    rintro (edge | node | face)
    · exact plain.edge_ne z edge.symm
    · exact nofixed z node.symm
    · apply loopless z
      have hit : H.node z = H.edge z :=
        (congrArg H.node face).trans (plain.node_face z)
      simpa only [hit] using H.cnode_node z
  have permNormal : ¬ H.permN.GLink z z := by
    simp only [GLink,permN_edge,permN_node,permN_face] at *
    tauto
  have different : ¬ (skip H.permN.edge z).SameCycle
      (⟨H.permN.edge z,edge_ne_of_not_glink H.permN z permNormal⟩ : Walkup H.permN z)
      ⟨H.permN.edge (H.permN.node z),edge_node_ne_of_not_glink H.permN z permNormal⟩ := by
    intro same
    have old := (sameCycle_skip_edge_swap_iff H.permN z permNormal).mp same
    apply loopless z
    have next := old.trans (H.cnode_node (H.face z))
    simpa only [plain.node_face,CEdge,permN_edge] using next
  have endCycle (w : D) : H.node.SameCycle w (H.face z) ↔ H.node.SameCycle w (H.edge z) := by
    rw [← plain.node_face z,sameCycle_apply_right]
  change (skip (H.walkupN z).node (contractDart H z hne)).SameCycle u v ↔ _
  rw [sameCycle_skip]
  change (H.permN.walkupE z).edge.SameCycle u.val v.val ↔ _
  rw [walkupE_edge_eq_swap_mul H.permN z permNormal,
    sameCycle_swap_merge _ (edge_ne_edge_node_of_not_glink H.permN z permNormal)
      different]
  simp only [sameCycle_skip,permN_edge,permN_node,sameCycle_apply_right,endCycle,CNode,contractProj]

end Hypermap
end FourColor

namespace FourColor.StripFoldSurgery

open SimpleGraph TriangleStripAnchors SimpleGraphBridge Hypermap
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (data : Data G) (read : input0099.graph →g G) (injective : Function.Injective read)
  (cyclic : data.IsVertexwiseCyclic) (tri : ExceptionalOverlap.Triangular data)

include cyclic tri

theorem first_cycle (u v : FirstD G data read) :
    (firstMap G data read).CNode u v ↔
      (contractProj u).fst = (contractProj v).fst ∨
        ((contractProj u).fst = read 11 ∧ (contractProj v).fst = read 12) ∨
        ((contractProj u).fst = read 12 ∧ (contractProj v).fst = read 11) := by
  have eq := contract_cnode (hne := first_ne G data read)
    (plain_original G data) (original_node_ne G data tri)
    (loopless_of_dartGraph (original G data) (rotationHypermap_edge data)
      (rotationHypermap_node_fst data)) u v
  simpa only [firstMap,original,rotationHypermap_cnode_iff data cyclic,
    rotationHypermap_edge,first,Dart.symm,Prod.swap] using eq

theorem first_loopless : (firstMap G data read).Loopless := by
  intro d same
  have eq := (first_cycle G data read cyclic tri d ((firstMap G data read).edge d)).mp same
  rw [contractProj_edge ((plain_original G data).edge_edge _)] at eq
  rcases eq with self | ⟨a,b⟩ | ⟨a,b⟩
  · exact (contractProj d).fst_ne_snd self
  · exact contractProj_ne_z d (Dart.ext _ _ (Prod.ext a b))
  · exact contractProj_ne_ez d (Dart.ext _ _ (Prod.ext a b))

include injective

omit cyclic tri [Fintype V] [DecidableRel G.Adj] in
/-- Equality of folded vertices retains the whole three-point fiber. -/
theorem fold_eq_iff (u v : V) :
    StripFoldAmbient.fold G read injective u = StripFoldAmbient.fold G read injective v ↔
      u = v ∨ ((u = read 11 ∨ u = read 12 ∨ u = read 15) ∧
        (v = read 11 ∨ v = read 12 ∨ v = read 15)) := by
  have ab : read 11 ≠ read 12 := fun h => (by decide : (11 : Fin 19) ≠ 12) (injective h)
  have ac : read 11 ≠ read 15 := fun h => (by decide : (11 : Fin 19) ≠ 15) (injective h)
  have bc : read 12 ≠ read 15 := fun h => (by decide : (12 : Fin 19) ≠ 15) (injective h)
  by_cases ub : u = read 12 <;> by_cases uc : u = read 15 <;>
    by_cases vb : v = read 12 <;> by_cases vc : v = read 15 <;>
    simp_all [StripFoldAmbient.fold,StripFoldAmbient.landing,Subtype.ext_iff] <;> aesop

/-- Node cycles are exactly the vertices of the literal quotient. In
particular, all three core vertices become one cycle, not three merely
equal labels on unrelated cycles. -/
theorem cnode_iff_label (u v : FoldedD G data read injective) :
    (folded G data read injective).CNode u v ↔
      label G data read injective u = label G data read injective v := by
  rw [contract_cnode (first_plain G data read)
    (first_node_ne G data read injective tri) (first_loopless G data read cyclic tri)]
  simp only [first_cycle G data read cyclic tri,
    contractProj_edge ((plain_original G data).edge_edge _),next_projection]
  have ab : read 11 ≠ read 12 := fun h => (by decide : (11 : Fin 19) ≠ 12) (injective h)
  have ac : read 11 ≠ read 15 := fun h => (by decide : (11 : Fin 19) ≠ 15) (injective h)
  have bc : read 12 ≠ read 15 := fun h => (by decide : (12 : Fin 19) ≠ 15) (injective h)
  simp only [label,project,fold_eq_iff G read injective,first,nextOriginal,
    original,rotationHypermap_edge]
  aesop

end
end FourColor.StripFoldSurgery
