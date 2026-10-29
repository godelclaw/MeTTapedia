import MettapediaFourColor.FanConstantFourthRepair
import MettapediaFourColor.FanReconstructionNative

/-!
# Physical constant-fourth repair on two native spheres

The existing degree-nine and degree-eleven paired fans consume the same
arbitrary-width theorem. Their entire exterior fields are retained after
one actual switch. New cone rotations supply ordered collars directly;
no earlier existence or hand-selected repair theorem is used.
-/

namespace FourColor.FanConstantFourthNative

open Color SimpleGraph PairedFanReconstruction
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

set_option maxRecDepth 16384

private theorem connected_of_tour {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (walk : List (Fin n)) (ne : walk ≠ []) (chain : walk.IsChain G.Adj)
    (covers : ∀ v, v ∈ walk) : G.Connected := by
  let p := Walk.ofSupport walk ne chain
  have reach (v : Fin n) : G.Reachable (walk.head ne) v := by
    refine ⟨p.takeUntil v ?_⟩
    simpa only [p,Walk.support_ofSupport] using covers v
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

namespace Nine

def coneStars : Fin 11 → List (Fin 11) :=
  ![[1,10,9],
    [0,9,8,7,6,5,4,3,2,10],
    [1,3,10],
    [1,4,10,2],
    [1,5,10,3],
    [1,6,10,4],
    [1,7,10,5],
    [1,8,10,6],
    [1,9,10,7],
    [0,10,8,1],
    [0,1,2,3,4,5,6,7,8,9]]
def cone : SimpleGraph (Fin 11) where
  Adj u v := v ∈ coneStars u
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel cone.Adj := by unfold cone; infer_instance
def rows : GraphRotationRows.Rows cone := ⟨coneStars,by decide +kernel,fun _ _ => Iff.rfl⟩
def rotation := rows.rotation (⟨(0,1),by decide +kernel⟩ : cone.Dart)
theorem cyclic : rotation.IsVertexwiseCyclic := rows.cyclic _
def faceStep (p : Fin 11 × Fin 11) := (p.2,rows.next p.2 p.1)
theorem triangular : ExceptionalOverlap.Triangular rotation := by
  have checked : ∀ u, (coneStars u).all (fun v => decide
      (faceStep (faceStep (faceStep (u,v))) = (u,v))) = true := by decide +kernel
  intro d
  apply Dart.ext
  change faceStep (faceStep (faceStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)
def tour : List (Fin 11) := [0,1,9,8,7,6,5,4,3,2,10,2,3,4,5,6,7,8,9,1,0]
theorem connected : cone.Connected :=
  connected_of_tour _ tour (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem planar : (SimpleGraphBridge.rotationHypermap rotation).Planar := by
  apply (GraphTriangulationEuler.planar_iff_balance _ cyclic connected
    (GraphTriangulationEuler.covered connected) triangular).mpr
  rw [Nat.card_fin,rows.dart_count]
  decide +kernel

def read : FanReconstructionNative.Nine.exterior →g cone where
  toFun v := ⟨v.val,Nat.lt_succ_of_lt v.isLt⟩
  map_rel' := by decide +kernel

def collar : FacialComponentBoundary.Collar FanReconstructionNative.Nine.exterior rotation 10 where
  centre := 10
  read := read
  read_injective := by
    intro u v eq
    apply Fin.ext
    exact congrArg (fun x : Fin 11 => x.val) eq
  outside := by intro v eq; have := congrArg Fin.val eq; change v.val = 10 at this; omega
  port := FanReconstructionNative.Nine.port
  port_injective := by
    intro u v eq
    exact Fin.ext (congrArg (fun x : Fin 10 => x.val) eq)
  edge := by decide +kernel
  turn := by
    intro i j next
    apply Dart.ext
    change faceStep (read (FanReconstructionNative.Nine.port i),10) =
        (10,read (FanReconstructionNative.Nine.port j))
    exact (by decide +kernel : ∀ i j : Fin 10, i.val + 1 = j.val →
      faceStep (read (FanReconstructionNative.Nine.port i),10) =
          (10,read (FanReconstructionNative.Nine.port j))) i j next

theorem source : ∀ i, FanReconstructionNative.Nine.initial (FanReconstructionNative.Nine.port i) =
    FanMajorityBranch.boundary (m := 3) i := by decide +kernel

theorem consumer :
    ∃ D : FanReconstructionNative.Nine.exterior.Coloring Color,
      ∃ h : History FanReconstructionNative.Nine.initial D,
      h.length = 1 ∧ ∃ F : FanReconstructionNative.Nine.graph.Coloring Color,
        ∀ v, F (FanReconstructionNative.Nine.encode (.inl v)) = D v := by
  obtain ⟨D,h,len,F,same⟩ := FanConstantFourthRepair.repair (k := 2) collar
    cyclic connected planar FanReconstructionNative.Nine.initial source
  let e := FanReconstructionNative.Nine.iso
  refine ⟨D,h,len,.mk (fun v => F (e.symm v))
    (fun edge => F.valid (e.symm.map_rel_iff.mpr edge)),?_⟩
  intro v
  change F (e.symm (e (.inl v))) = D v
  rw [e.symm_apply_apply]
  exact same v

end Nine

namespace Eleven

def coneStars : Fin 14 → List (Fin 14) :=
  ![[1,13,11],
    [0,11,10,9,8,12,6,5,4,3,2,13],
    [1,3,13],
    [1,4,13,2],
    [1,5,13,3],
    [1,6,13,4],
    [1,12,7,13,5],
    [6,12,8,13],
    [1,9,13,7,12],
    [1,10,13,8],
    [1,11,13,9],
    [0,13,10,1],
    [1,8,7,6],
    [0,1,2,3,4,5,6,7,8,9,10,11]]
def cone : SimpleGraph (Fin 14) where
  Adj u v := v ∈ coneStars u
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel cone.Adj := by unfold cone; infer_instance
def rows : GraphRotationRows.Rows cone := ⟨coneStars,by decide +kernel,fun _ _ => Iff.rfl⟩
def rotation := rows.rotation (⟨(0,1),by decide +kernel⟩ : cone.Dart)
theorem cyclic : rotation.IsVertexwiseCyclic := rows.cyclic _
def faceStep (p : Fin 14 × Fin 14) := (p.2,rows.next p.2 p.1)
theorem triangular : ExceptionalOverlap.Triangular rotation := by
  have checked : ∀ u, (coneStars u).all (fun v => decide
      (faceStep (faceStep (faceStep (u,v))) = (u,v))) = true := by decide +kernel
  intro d
  apply Dart.ext
  change faceStep (faceStep (faceStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)
def tour : List (Fin 14) := [0,1,11,10,9,8,7,6,5,4,3,2,13,2,3,4,5,6,12,6,7,8,9,10,11,1,0]
theorem connected : cone.Connected :=
  connected_of_tour _ tour (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem planar : (SimpleGraphBridge.rotationHypermap rotation).Planar := by
  apply (GraphTriangulationEuler.planar_iff_balance _ cyclic connected
    (GraphTriangulationEuler.covered connected) triangular).mpr
  rw [Nat.card_fin,rows.dart_count]
  decide +kernel

def read : FanReconstructionNative.Eleven.exterior →g cone where
  toFun v := ⟨v.val,Nat.lt_succ_of_lt v.isLt⟩
  map_rel' := by decide +kernel

def collar :
    FacialComponentBoundary.Collar FanReconstructionNative.Eleven.exterior rotation 12 where
  centre := 13
  read := read
  read_injective := by
    intro u v eq
    apply Fin.ext
    exact congrArg (fun x : Fin 14 => x.val) eq
  outside := by intro v eq; have := congrArg Fin.val eq; change v.val = 13 at this; omega
  port := FanReconstructionNative.Eleven.port
  port_injective := by
    intro u v eq
    exact Fin.ext (congrArg (fun x : Fin 13 => x.val) eq)
  edge := by decide +kernel
  turn := by
    intro i j next
    apply Dart.ext
    change faceStep (read (FanReconstructionNative.Eleven.port i),13) =
        (13,read (FanReconstructionNative.Eleven.port j))
    exact (by decide +kernel : ∀ i j : Fin 12, i.val + 1 = j.val →
      faceStep (read (FanReconstructionNative.Eleven.port i),13) =
          (13,read (FanReconstructionNative.Eleven.port j))) i j next

theorem source : ∀ i,
    FanReconstructionNative.Eleven.initial (FanReconstructionNative.Eleven.port i) =
    FanMajorityBranch.boundary (m := 4) i := by decide +kernel

theorem consumer :
    ∃ D : FanReconstructionNative.Eleven.exterior.Coloring Color,
      ∃ h : History FanReconstructionNative.Eleven.initial D,
      h.length = 1 ∧ ∃ F : FanReconstructionNative.Eleven.graph.Coloring Color,
        ∀ v, F (FanReconstructionNative.Eleven.encode (.inl v)) = D v := by
  obtain ⟨D,h,len,F,same⟩ := FanConstantFourthRepair.repair (k := 3) collar
    cyclic connected planar FanReconstructionNative.Eleven.initial source
  let e := FanReconstructionNative.Eleven.iso
  refine ⟨D,h,len,.mk (fun v => F (e.symm v))
    (fun edge => F.valid (e.symm.map_rel_iff.mpr edge)),?_⟩
  intro v
  change F (e.symm (e (.inl v))) = D v
  rw [e.symm_apply_apply]
  exact same v

end Eleven

end FourColor.FanConstantFourthNative
