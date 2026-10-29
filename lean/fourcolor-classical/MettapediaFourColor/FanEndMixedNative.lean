import MettapediaFourColor.FanEndMixedRepair
import MettapediaFourColor.FanMixedPairNative

/-! # Native consumers of the arbitrary-width end-mixed repair

A degree-seven consumer reuses a checked minimum-degree-five sphere.
A degree-nine consumer has a different ring and a six-petal core.
Both use the same arbitrary-width adaptive theorem and retain its complete
final exterior. The degree-nine example does not have minimum degree five.
-/

namespace FourColor.FanEndMixedNative

open Color SimpleGraph PairedFanReconstruction
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

set_option maxRecDepth 16384

namespace Nine

def nativeStars : Fin 17 → List (Fin 17) :=
  ![[1,10,16,9],
    [0,9,8,7,6,5,2,10],
    [1,5,4,3,11,10],
    [2,4,11],
    [2,5,12,11,3],
    [1,6,13,12,4,2],
    [1,7,14,13,5],
    [1,8,15,14,6],
    [1,9,16,15,7],
    [0,16,8,1],
    [0,1,2,11,12,13,14,15,16],
    [2,3,4,12,10],
    [4,5,13,10,11],
    [5,6,14,10,12],
    [6,7,15,10,13],
    [7,8,16,10,14],
    [0,10,15,8,9]]
def native : SimpleGraph (Fin 17) where
  Adj u v := v ∈ nativeStars u
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel native.Adj := by unfold native; infer_instance

def exteriorStars : Fin 10 → List (Fin 10) :=
  ![[1,9],
    [0,9,8,7,6,5,2],
    [1,5,4,3],
    [2,4],
    [2,5,3],
    [1,6,4,2],
    [1,7,5],
    [1,8,6],
    [1,9,7],
    [0,8,1]]
def exterior : SimpleGraph (Fin 10) where
  Adj u v := v ∈ exteriorStars u
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel exterior.Adj := by unfold exterior; infer_instance

def coneStars : Fin 11 → List (Fin 11) :=
  ![[1,10,9],
    [0,9,8,7,6,5,2,10],
    [1,5,4,3,10],
    [2,4,10],
    [2,5,10,3],
    [1,6,10,4,2],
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

private theorem connected_of_tour {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (walk : List (Fin n)) (ne : walk ≠ []) (chain : walk.IsChain G.Adj)
    (covers : ∀ v, v ∈ walk) : G.Connected := by
  let p := Walk.ofSupport walk ne chain
  have reach (v : Fin n) : G.Reachable (walk.head ne) v := by
    refine ⟨p.takeUntil v ?_⟩
    simpa only [p,Walk.support_ofSupport] using covers v
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

def nativeRows : GraphRotationRows.Rows native :=
  ⟨nativeStars,by decide +kernel,fun _ _ => Iff.rfl⟩
def nativeRotation := nativeRows.rotation (⟨(0,1),by decide +kernel⟩ : native.Dart)
theorem native_cyclic : nativeRotation.IsVertexwiseCyclic := nativeRows.cyclic _
def nativeStep (p : Fin 17 × Fin 17) := (p.2,nativeRows.next p.2 p.1)
theorem native_triangular : ExceptionalOverlap.Triangular nativeRotation := by
  have checked : ∀ u, (nativeStars u).all (fun v => decide
      (nativeStep (nativeStep (nativeStep (u,v))) = (u,v))) = true := by decide +kernel
  intro d
  apply Dart.ext
  change nativeStep (nativeStep (nativeStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)
def nativeTour : List (Fin 17) :=
  [0,1,9,8,7,6,5,2,4,3,11,10,12,13,14,15,16,15,14,13,12,10,
    11,3,4,2,5,6,7,8,9,1,0]
theorem native_connected : native.Connected :=
  connected_of_tour _ nativeTour (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem native_planar : (SimpleGraphBridge.rotationHypermap nativeRotation).Planar := by
  apply (GraphTriangulationEuler.planar_iff_balance _ native_cyclic native_connected
    (GraphTriangulationEuler.covered native_connected) native_triangular).mpr
  rw [Nat.card_fin,nativeRows.dart_count]
  decide +kernel

def coneRows : GraphRotationRows.Rows cone :=
  ⟨coneStars,by decide +kernel,fun _ _ => Iff.rfl⟩
def coneRotation := coneRows.rotation (⟨(0,1),by decide +kernel⟩ : cone.Dart)
theorem cone_cyclic : coneRotation.IsVertexwiseCyclic := coneRows.cyclic _
def coneStep (p : Fin 11 × Fin 11) := (p.2,coneRows.next p.2 p.1)
theorem cone_triangular : ExceptionalOverlap.Triangular coneRotation := by
  have checked : ∀ u, (coneStars u).all (fun v => decide
      (coneStep (coneStep (coneStep (u,v))) = (u,v))) = true := by decide +kernel
  intro d
  apply Dart.ext
  change coneStep (coneStep (coneStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)
def coneTour : List (Fin 11) := [0,1,9,8,7,6,5,2,4,3,10,3,4,2,5,6,7,8,9,1,0]
theorem cone_connected : cone.Connected :=
  connected_of_tour _ coneTour (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem cone_planar : (SimpleGraphBridge.rotationHypermap coneRotation).Planar := by
  apply (GraphTriangulationEuler.planar_iff_balance _ cone_cyclic cone_connected
    (GraphTriangulationEuler.covered cone_connected) cone_triangular).mpr
  rw [Nat.card_fin,coneRows.dart_count]
  decide +kernel

def read : exterior →g cone where
  toFun v := ⟨v.val,Nat.lt_succ_of_lt v.isLt⟩
  map_rel' := by decide +kernel

def collar : FacialComponentBoundary.Collar exterior coneRotation 10 where
  centre := 10
  read := read
  read_injective := by
    intro u v eq
    apply Fin.ext
    exact congrArg (fun x : Fin 11 => x.val) eq
  outside := by intro v eq; have := congrArg Fin.val eq; change v.val = 10 at this; omega
  port := id
  port_injective := Function.injective_id
  edge := by decide +kernel
  turn := by
    intro i j next
    apply Dart.ext
    change coneStep (read i,10) = (10,read j)
    exact (by decide +kernel : ∀ i j : Fin 10, i.val + 1 = j.val →
      coneStep (read i,10) = (10,read j)) i j next

def initialValue : Fin 10 → Color := ![c2,c1,c2,c0,c1,c0,c3,c0,c3,c0]
def initial : exterior.Coloring Color := .mk initialValue (by decide +kernel)
theorem initial_boundary : ∀ i, initial i = FanEndMixedRepair.frame (k := 1) 0 i := by
  decide +kernel

def encode : Vertex (Fin 10) 3 → Fin 17
  | .inl v => ⟨v.val,by have := v.isLt; omega⟩
  | .inr none => 10
  | .inr (some (i,false)) => ⟨11+2*i.val,by have := i.isLt; omega⟩
  | .inr (some (i,true)) => ⟨12+2*i.val,by have := i.isLt; omega⟩
def decode (v : Fin 17) : Vertex (Fin 10) 3 :=
  if h : v.val < 10 then .inl ⟨v.val,h⟩
  else if v.val = 10 then .inr none
  else .inr (some (⟨(v.val-11)/2,by have := v.isLt; omega⟩,decide (v.val % 2 = 0)))
def iso : FanEndMixedRepair.graph (k := 1) (H := exterior) id ≃g native where
  toFun := encode
  invFun := decode
  left_inv := by decide +kernel
  right_inv := by decide +kernel
  map_rel_iff' := by decide +kernel

theorem core_degrees : (nativeStars 10).length = 9 ∧
    ∀ v ∈ ([11,12,13,14,15,16] : List (Fin 17)), (nativeStars v).length = 5 := by
  decide +kernel

theorem consumer :
    ∃ D : exterior.Coloring Color, ∃ h : History initial D,
      h.length ≤ 3 ∧ ∃ F : native.Coloring Color,
        ∀ v, F (encode (.inl v)) = D v := by
  obtain ⟨D,h,len,F,same⟩ := FanEndMixedRepair.repair (k := 1) collar cone_cyclic
    cone_connected cone_planar (by decide +kernel) initial initial_boundary
  refine ⟨D,h,len,.mk (fun v => F (iso.symm v))
    (fun edge => F.valid (iso.symm.map_rel_iff.mpr edge)),?_⟩
  intro v
  change F (iso.symm (iso (.inl v))) = D v
  rw [iso.symm_apply_apply]
  exact same v

end Nine

/-- The same width-parametric theorem is consumed on the prior degree-seven
minimum-degree-five native sphere. -/
theorem seven_consumer :
    ∃ D : (FanMixedPairNative.exterior 2).Coloring Color,
      ∃ h : History (FanMixedPairNative.initial 2) D,
        h.length ≤ 3 ∧ ∃ F : (FanMixedPairNative.native 2).Coloring Color,
          ∀ v, F (FanMixedPairNative.encode 2 (.inl v)) = D v := by
  have hh : FanEndMixedRepair.hats (k := 0) = FanMixedPairRepair.hats := by
    funext i; fin_cases i <;> rfl
  have hq : FanEndMixedRepair.frees (k := 0) = FanMixedPairRepair.frees := by
    funext i; fin_cases i <;> rfl
  have hp : FanEndMixedRepair.pre (k := 0) = id := by funext i; exact Fin.ext rfl
  have geq : FanEndMixedRepair.graph (k := 0)
      (H := FanMixedPairNative.exterior 2) (FanMixedPairNative.port 2) =
      FanMixedPairRepair.graph (H := FanMixedPairNative.exterior 2) (FanMixedPairNative.port 2) := by
    simp only [FanEndMixedRepair.graph,FanMixedPairRepair.graph,hh,hq,hp,id_eq]
  obtain ⟨D,h,len,F,same⟩ := FanEndMixedRepair.repair (k := 0) (FanMixedPairNative.collar 2)
    (FanMixedPairNative.cone_cyclic 2) (FanMixedPairNative.cone_connected 2)
    (FanMixedPairNative.cone_planar 2) (by decide +kernel)
    (FanMixedPairNative.initial 2) (by
      intro i
      have eq : FanEndMixedRepair.pre (k := 0) i = i := Fin.ext rfl
      rw [←eq,FanEndMixedRepair.frame_pre]
      exact FanMixedPairNative.initial_boundary 2 i)
  let F' : (FanMixedPairRepair.graph (H := FanMixedPairNative.exterior 2)
      (FanMixedPairNative.port 2)).Coloring Color :=
    .mk (fun v => F v) (fun edge => F.valid (by
      change (FanEndMixedRepair.graph (k := 0) (H := FanMixedPairNative.exterior 2)
        (FanMixedPairNative.port 2)).Adj _ _
      rw [geq]
      exact edge))
  let e := FanMixedPairNative.iso 2
  refine ⟨D,h,len,.mk (fun v => F' (e.symm v))
    (fun edge => F'.valid (e.symm.map_rel_iff.mpr edge)),?_⟩
  intro v
  change F' (e.symm (e (.inl v))) = D v
  rw [e.symm_apply_apply]
  exact same v

end FourColor.FanEndMixedNative
