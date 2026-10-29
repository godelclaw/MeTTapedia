import MettapediaFourColor.FanSevenNativeRepair
import MettapediaFourColor.FanMixedPairNative

/-!
# Native repair uses the original sphere rather than its cone

The three existing complete native rotations are transported by their
exact graph isomorphisms. Their original hub turns supply all eight-port
separation, and the complete source relation repairs in that geometry.
No cone rotation or cone planarity theorem is used by these consumers.
-/

namespace FourColor.FanSevenOriginalConsumers

open SimpleGraph PairedFanReconstruction FanMixedPairRepair FanSevenNativeSeparation
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

set_option maxRecDepth 16384

abbrev Model (j : Fin 3) := Full (H := FanMixedPairNative.exterior j) (FanMixedPairNative.port j)

def rows (j : Fin 3) : GraphRotationRows.Rows (Model j) where
  star v := (FanMixedPairNative.nativeStars j ((FanMixedPairNative.iso j) v)).map
    (FanMixedPairNative.iso j).symm
  nodup v := ((FanMixedPairNative.nativeRows j).nodup _).map
    (FanMixedPairNative.iso j).symm.injective
  adjacent u v := by
    simp only [List.mem_map]
    constructor
    · rintro ⟨w,hw,same⟩
      have edge := ((FanMixedPairNative.nativeRows j).adjacent _ _).mp hw
      have mapped := (FanMixedPairNative.iso j).symm.map_rel_iff.mpr edge
      simpa only [same,(FanMixedPairNative.iso j).symm_apply_apply] using mapped
    · intro edge
      refine ⟨(FanMixedPairNative.iso j) v,?_,(FanMixedPairNative.iso j).symm_apply_apply v⟩
      exact ((FanMixedPairNative.nativeRows j).adjacent _ _).mpr
        ((FanMixedPairNative.iso j).map_rel_iff.mpr edge)

def rotation (j : Fin 3) := (rows j).rotation
  (⟨(.inr none,.inl (FanMixedPairNative.port j 0)),by exact Or.inl rfl⟩ : (Model j).Dart)

theorem cyclic (j) : (rotation j).IsVertexwiseCyclic := (rows j).cyclic _

theorem connected (j) : (Model j).Connected :=
  (FanMixedPairNative.native_connected j).map (FanMixedPairNative.iso j).symm.toHom
    (FanMixedPairNative.iso j).symm.surjective

def faceStep (j : Fin 3) (p : Vertex (Fin (FanMixedPairNative.count j)) 2 ×
    Vertex (Fin (FanMixedPairNative.count j)) 2) := (p.2,(rows j).next p.2 p.1)

theorem triangular (j) : ExceptionalOverlap.Triangular (rotation j) := by
  have checked : ∀ j u, ((rows j).star u).all (fun v => decide
      (faceStep j (faceStep j (faceStep j (u,v))) = (u,v))) = true := by decide +kernel
  intro d
  apply Dart.ext
  change faceStep j (faceStep j (faceStep j d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked j d.fst) d.snd
    ((rows j).adjacent _ _ |>.mpr d.adj))

theorem planar (j) : (SimpleGraphBridge.rotationHypermap (rotation j)).Planar := by
  let : Nontrivial (Vertex (Fin (FanMixedPairNative.count j)) 2) :=
    ⟨⟨.inr none,.inr (some (0,false)),by intro same; cases same⟩⟩
  apply (GraphTriangulationEuler.planar_iff_balance _ (cyclic j) (connected j)
    (GraphTriangulationEuler.covered (connected j)) (triangular j)).mpr
  rw [(rows j).dart_count,Nat.card_eq_fintype_card]
  exact (by decide +kernel : ∀ j, 6 * Fintype.card (Vertex (Fin (FanMixedPairNative.count j)) 2) =
    (∑ v, ((rows j).star v).length) + 12) j

theorem hub_turns : ∀ (j : Fin 3) (i k : Fin 7), i.val + 1 = k.val →
    (rotation j).toRotationSystem.phi
      ⟨(rim (FanMixedPairNative.port j) i,.inr none),
        (hub_adjacent (H := FanMixedPairNative.exterior j) (FanMixedPairNative.port j) i).symm⟩ =
      ⟨(.inr none,rim (FanMixedPairNative.port j) k),
        hub_adjacent (H := FanMixedPairNative.exterior j) (FanMixedPairNative.port j) k⟩ := by
  intro j i k next
  apply Dart.ext
  change faceStep j (rim (FanMixedPairNative.port j) i,.inr none) =
    (.inr none,rim (FanMixedPairNative.port j) k)
  exact (by decide +kernel : ∀ (j : Fin 3) (i k : Fin 7), i.val + 1 = k.val →
    faceStep j (rim (FanMixedPairNative.port j) i,.inr none) =
      (.inr none,rim (FanMixedPairNative.port j) k)) j i k next

/-- Full source coverage on the original sphere, with no cone premise. -/
theorem consumer (j : Fin 3) (C : (FanMixedPairNative.exterior j).Coloring Color) (hub : Color)
    (ha : C (FanMixedPairNative.port j 0) ≠ hub)
    (hb : C (FanMixedPairNative.port j 1) ≠ hub)
    (hc : C (FanMixedPairNative.port j 2) ≠ hub)
    (hh : ∀ i, C (FanMixedPairNative.port j (hats i)) = hub)
    (hq : ∀ i, C (FanMixedPairNative.port j (frees i)) ≠ hub) :
    ∃ D : (FanMixedPairNative.exterior j).Coloring Color, ∃ h : History C D,
      h.length ≤ 6 ∧ ∃ F : (FanMixedPairNative.native j).Coloring Color,
        ∀ v, F (FanMixedPairNative.encode j (.inl v)) = D v := by
  obtain ⟨D,h,len,F,same⟩ := FanSevenNativeRepair.repair (FanMixedPairNative.port j) (rotation j)
    (fun _ _ eq => Fin.ext (congrArg (fun v : Fin (FanMixedPairNative.count j) => v.val) eq))
    (cyclic j) (connected j) (planar j)
    (hub_turns j) ((by decide +kernel : ∀ j i, (FanMixedPairNative.exterior j).Adj
      (FanMixedPairNative.port j i) (FanMixedPairNative.port j (i+1))) j) C hub ha hb hc hh hq
  let e := FanMixedPairNative.iso j
  refine ⟨D,h,len,.mk (fun v => F (e.symm v))
    (fun edge => F.valid (e.symm.map_rel_iff.mpr edge)),?_⟩
  intro v
  change F (e.symm (e (.inl v))) = D v
  rw [e.symm_apply_apply]
  exact same v

end FourColor.FanSevenOriginalConsumers
