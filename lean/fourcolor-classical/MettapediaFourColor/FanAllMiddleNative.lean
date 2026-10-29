import MettapediaFourColor.FanAllMiddleRepair
import MettapediaFourColor.FanMixedPairNative

/-! # Native consumers of the all-middle fan repair

A fourteen-vertex pole cap and the existing twenty-six-vertex sphere
supply different whole exteriors for the same degree-seven source.
The larger sphere has minimum degree five. The smaller has minimum degree
four and is used as a geometric consumer, not a minimal counterexample.
Both consume the universal actual-history repair theorem.
-/

namespace FourColor.FanAllMiddleNative

open Color SimpleGraph PairedFanReconstruction FanMixedPairRepair
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

set_option maxRecDepth 16384

namespace Pole

def nativeStars : Fin 14 → List (Fin 14) :=
  ![[1,8,12,7,13],
    [0,13,2,8],
    [1,13,3,9,8],
    [2,13,4,9],
    [3,13,5,10,9],
    [4,13,6,11,10],
    [5,13,7,12,11],
    [0,12,6,13],
    [0,1,2,9,10,11,12],
    [2,3,4,10,8],
    [4,5,11,8,9],
    [5,6,12,8,10],
    [0,8,11,6,7],
    [0,7,6,5,4,3,2,1]]
def native : SimpleGraph (Fin 14) where
  Adj u v := v ∈ nativeStars u
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel native.Adj := by unfold native; infer_instance

def exteriorStars : Fin 9 → List (Fin 9) :=
  ![[1,7,8],
    [0,8,2],
    [1,8,3],
    [2,8,4],
    [3,8,5],
    [4,8,6],
    [5,8,7],
    [0,6,8],
    [0,7,6,5,4,3,2,1]]
def exterior : SimpleGraph (Fin 9) where
  Adj u v := v ∈ exteriorStars u
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel exterior.Adj := by unfold exterior; infer_instance

def coneStars : Fin 10 → List (Fin 10) :=
  ![[1,9,7,8],
    [0,8,2,9],
    [1,8,3,9],
    [2,8,4,9],
    [3,8,5,9],
    [4,8,6,9],
    [5,8,7,9],
    [0,9,6,8],
    [0,7,6,5,4,3,2,1],
    [0,1,2,3,4,5,6,7]]
def cone : SimpleGraph (Fin 10) where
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
def nativeStep (p : Fin 14 × Fin 14) := (p.2,nativeRows.next p.2 p.1)
theorem native_triangular : ExceptionalOverlap.Triangular nativeRotation := by
  have checked : ∀ u, (nativeStars u).all (fun v => decide
      (nativeStep (nativeStep (nativeStep (u,v))) = (u,v))) = true := by decide +kernel
  intro d
  apply Dart.ext
  change nativeStep (nativeStep (nativeStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)
def nativeTour : List (Fin 14) := [0,1,13,2,3,4,5,6,7,12,8,9,10,11,10,9,8,12,7,6,5,4,3,2,13,1,0]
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
def coneStep (p : Fin 10 × Fin 10) := (p.2,coneRows.next p.2 p.1)
theorem cone_triangular : ExceptionalOverlap.Triangular coneRotation := by
  have checked : ∀ u, (coneStars u).all (fun v => decide
      (coneStep (coneStep (coneStep (u,v))) = (u,v))) = true := by decide +kernel
  intro d
  apply Dart.ext
  change coneStep (coneStep (coneStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)
def coneTour : List (Fin 10) := [0,1,8,2,3,4,5,6,7,9,7,6,5,4,3,2,8,1,0]
theorem cone_connected : cone.Connected :=
  connected_of_tour _ coneTour (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem cone_planar : (SimpleGraphBridge.rotationHypermap coneRotation).Planar := by
  apply (GraphTriangulationEuler.planar_iff_balance _ cone_cyclic cone_connected
    (GraphTriangulationEuler.covered cone_connected) cone_triangular).mpr
  rw [Nat.card_fin,coneRows.dart_count]
  decide +kernel

def port (i : Fin 8) : Fin 9 := ⟨i.val,by have := i.isLt; omega⟩
def read : exterior →g cone where
  toFun v := ⟨v.val,Nat.lt_succ_of_lt v.isLt⟩
  map_rel' := by decide +kernel

def collar : FacialComponentBoundary.Collar exterior coneRotation 8 where
  centre := 9
  read := read
  read_injective := by
    intro u v eq
    apply Fin.ext
    exact congrArg (fun x : Fin 10 => x.val) eq
  outside := by intro v eq; have := congrArg Fin.val eq; change v.val = 9 at this; omega
  port := port
  port_injective := by intro u v eq; exact Fin.ext (congrArg (fun x : Fin 9 => x.val) eq)
  edge := by decide +kernel
  turn := by
    intro i j next
    apply Dart.ext
    change coneStep (read (port i),9) = (9,read (port j))
    exact (by decide +kernel : ∀ i j : Fin 8, i.val + 1 = j.val →
      coneStep (read (port i),9) = (9,read (port j))) i j next

def initialValue : Fin 9 → Color := ![c2,c1,c2,c0,c1,c0,c1,c0,c3]
def initial : exterior.Coloring Color := .mk initialValue (by decide +kernel)
theorem initial_boundary : ∀ i, initial (port i) = FanAllMiddleRepair.source i := by
  decide +kernel

def encode : Vertex (Fin 9) 2 → Fin 14
  | .inl v => ⟨if v.val < 8 then v.val else v.val + 5,by have := v.isLt; split_ifs <;> omega⟩
  | .inr none => 8
  | .inr (some (i,false)) => ⟨9+2*i.val,by have := i.isLt; omega⟩
  | .inr (some (i,true)) => ⟨10+2*i.val,by have := i.isLt; omega⟩
def decode (v : Fin 14) : Vertex (Fin 9) 2 :=
  if h : v.val < 8 then .inl ⟨v.val,by omega⟩
  else if h' : v.val < 13 then
    if v.val = 8 then .inr none else
    .inr (some (⟨(v.val-9)/2,by omega⟩,decide (v.val % 2 = 0)))
  else .inl ⟨v.val-5,by have := v.isLt; omega⟩
def iso : FanMixedPairRepair.graph (H := exterior) port ≃g native where
  toFun := encode
  invFun := decode
  left_inv := by decide +kernel
  right_inv := by decide +kernel
  map_rel_iff' := by decide +kernel

theorem core_degrees : (nativeStars 8).length = 7 ∧
    ∀ v ∈ ([9,10,11,12] : List (Fin 14)), (nativeStars v).length = 5 := by
  decide +kernel

theorem consumer :
    ∃ D : exterior.Coloring Color, ∃ h : History initial D,
      h.length ≤ 6 ∧ ∃ F : native.Coloring Color,
        ∀ v, F (encode (.inl v)) = D v := by
  obtain ⟨D,h,len,F,same⟩ := FanAllMiddleRepair.repair collar cone_cyclic
    cone_connected cone_planar (by decide +kernel) initial initial_boundary
  refine ⟨D,h,len,.mk (fun v => F (iso.symm v))
    (fun edge => F.valid (iso.symm.map_rel_iff.mpr edge)),?_⟩
  intro v
  change F (iso.symm (iso (.inl v))) = D v
  rw [iso.symm_apply_apply]
  exact same v

end Pole

def largeInitialValue : Fin (FanMixedPairNative.count 2) → Color :=
  ![c2,c1,c2,c0,c1,c0,c1,c0,c0,c3,c1,c3,c2,c3,c2,c1,c2,c0,c1,c0,c3]
def largeInitial : (FanMixedPairNative.exterior 2).Coloring Color := by
  have checked : ∀ u v : Fin (FanMixedPairNative.count 2),
      (FanMixedPairNative.exterior 2).Adj u v →
      largeInitialValue u ≠ largeInitialValue v := by decide +kernel
  exact .mk largeInitialValue (fun {u v} edge => checked u v edge)
theorem large_initial_boundary : ∀ i,
    largeInitial (FanMixedPairNative.port 2 i) = FanAllMiddleRepair.source i := by
  decide +kernel

theorem large_consumer :
    ∃ D : (FanMixedPairNative.exterior 2).Coloring Color, ∃ h : History largeInitial D,
      h.length ≤ 6 ∧ ∃ F : (FanMixedPairNative.native 2).Coloring Color,
        ∀ v, F (FanMixedPairNative.encode 2 (.inl v)) = D v := by
  obtain ⟨D,h,len,F,same⟩ := FanAllMiddleRepair.repair (FanMixedPairNative.collar 2)
    (FanMixedPairNative.cone_cyclic 2) (FanMixedPairNative.cone_connected 2)
    (FanMixedPairNative.cone_planar 2) (by decide +kernel) largeInitial large_initial_boundary
  let e := FanMixedPairNative.iso 2
  refine ⟨D,h,len,.mk (fun v => F (e.symm v))
    (fun edge => F.valid (e.symm.map_rel_iff.mpr edge)),?_⟩
  intro v
  change F (e.symm (e (.inl v))) = D v
  rw [e.symm_apply_apply]
  exact same v

end FourColor.FanAllMiddleNative
