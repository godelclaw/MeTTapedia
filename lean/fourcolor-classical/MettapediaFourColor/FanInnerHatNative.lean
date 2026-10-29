import MettapediaFourColor.FanInnerHatRepair
import MettapediaFourColor.GraphRotationRows
import MettapediaFourColor.GraphTriangulationEuler

/-!
# Two native consumers of the shared inner-hat phase

The degree-nine and degree-eleven spherical fans have six and eight
prescribed degree-five petals and three remaining rim degrees at least
five. Their same-colour free ports belong to one actual exterior
component. The shared hat phase reconstructs the whole native graph.
These are ordinary spherical occurrences, not minimal counterexamples
or a proof that every fan source reaches the displayed branch.
-/

namespace FourColor.FanInnerHatNative

open Color SimpleGraph PairedFanReconstruction
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

noncomputable section

private theorem connected_of_tour {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (walk : List (Fin n)) (ne : walk ≠ []) (chain : walk.IsChain G.Adj)
    (covers : ∀ v, v ∈ walk) : G.Connected := by
  let p := Walk.ofSupport walk ne chain
  have reach (v : Fin n) : G.Reachable (walk.head ne) v := by
    refine ⟨p.takeUntil v ?_⟩
    simpa only [p,Walk.support_ofSupport] using covers v
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

namespace Nine

def nativeStars : Fin 19 → List (Fin 19) :=
  ![[1, 10, 16, 9, 17],
    [0, 17, 18, 2, 10],
    [1, 18, 17, 5, 3, 11, 10],
    [2, 5, 4, 11],
    [3, 5, 12, 11],
    [2, 17, 6, 13, 12, 4, 3],
    [5, 17, 7, 14, 13],
    [6, 17, 8, 15, 14],
    [7, 17, 9, 16, 15],
    [0, 16, 8, 17],
    [0, 1, 2, 11, 12, 13, 14, 15, 16],
    [2, 3, 4, 12, 10],
    [4, 5, 13, 10, 11],
    [5, 6, 14, 10, 12],
    [6, 7, 15, 10, 13],
    [7, 8, 16, 10, 14],
    [0, 10, 15, 8, 9],
    [0, 9, 8, 7, 6, 5, 2, 18, 1],
    [1, 17, 2]]
def native : SimpleGraph (Fin 19) where
  Adj u v := v ∈ nativeStars u
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel native.Adj := by unfold native; infer_instance
def nativeRows : GraphRotationRows.Rows native :=
  ⟨nativeStars,by decide +kernel,fun _ _ => Iff.rfl⟩
def nativeRotation := nativeRows.rotation (⟨(0,1),by decide +kernel⟩ : native.Dart)
theorem native_cyclic : nativeRotation.IsVertexwiseCyclic := nativeRows.cyclic _
def nativeStep (p : Fin 19 × Fin 19) := (p.2,nativeRows.next p.2 p.1)
theorem native_triangular : ExceptionalOverlap.Triangular nativeRotation := by
  have checked : ∀ u, (nativeStars u).all (fun v => decide
      (nativeStep (nativeStep (nativeStep (u,v))) = (u,v))) = true := by decide +kernel
  intro d
  apply Dart.ext
  change nativeStep (nativeStep (nativeStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)
def nativeTour : List (Fin 19) :=
  [0, 1, 17, 9, 16, 10, 2, 18, 2, 5, 6, 7, 8, 15, 14, 13, 12, 4, 3, 11, 3, 4, 12, 13, 14, 15, 8,
    7, 6, 5, 2, 10, 16, 9, 17, 1, 0]
theorem native_connected : native.Connected :=
  connected_of_tour _ nativeTour (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem native_planar : (SimpleGraphBridge.rotationHypermap nativeRotation).Planar := by
  apply (GraphTriangulationEuler.planar_iff_balance _ native_cyclic native_connected
    (GraphTriangulationEuler.covered native_connected) native_triangular).mpr
  rw [Nat.card_fin,nativeRows.dart_count]
  decide +kernel

def coneStars : Fin 13 → List (Fin 13) :=
  ![[1, 12, 9, 10],
    [0, 10, 11, 2, 12],
    [1, 11, 10, 5, 3, 12],
    [2, 5, 4, 12],
    [3, 5, 12],
    [2, 10, 6, 12, 4, 3],
    [5, 10, 7, 12],
    [6, 10, 8, 12],
    [7, 10, 9, 12],
    [0, 12, 8, 10],
    [0, 9, 8, 7, 6, 5, 2, 11, 1],
    [1, 10, 2],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]]
def cone : SimpleGraph (Fin 13) where
  Adj u v := v ∈ coneStars u
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel cone.Adj := by unfold cone; infer_instance
def coneRows : GraphRotationRows.Rows cone :=
  ⟨coneStars,by decide +kernel,fun _ _ => Iff.rfl⟩
def coneRotation := coneRows.rotation (⟨(0,1),by decide +kernel⟩ : cone.Dart)
theorem cone_cyclic : coneRotation.IsVertexwiseCyclic := coneRows.cyclic _
def coneStep (p : Fin 13 × Fin 13) := (p.2,coneRows.next p.2 p.1)
theorem cone_triangular : ExceptionalOverlap.Triangular coneRotation := by
  have checked : ∀ u, (coneStars u).all (fun v => decide
      (coneStep (coneStep (coneStep (u,v))) = (u,v))) = true := by decide +kernel
  intro d
  apply Dart.ext
  change coneStep (coneStep (coneStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)
def coneTour : List (Fin 13) :=
  [0, 1, 10, 9, 12, 2, 11, 2, 5, 6, 7, 8, 7, 6, 5, 4, 3, 4, 5, 2, 12, 9, 10, 1, 0]
theorem cone_connected : cone.Connected :=
  connected_of_tour _ coneTour (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem cone_planar : (SimpleGraphBridge.rotationHypermap coneRotation).Planar := by
  apply (GraphTriangulationEuler.planar_iff_balance _ cone_cyclic cone_connected
    (GraphTriangulationEuler.covered cone_connected) cone_triangular).mpr
  rw [Nat.card_fin,coneRows.dart_count]
  decide +kernel

def exteriorStars : Fin 12 → List (Fin 12) :=
  ![[1, 9, 10],
    [0, 2, 10, 11],
    [1, 3, 5, 10, 11],
    [2, 4, 5],
    [3, 5],
    [2, 3, 4, 6, 10],
    [5, 7, 10],
    [6, 8, 10],
    [7, 9, 10],
    [0, 8, 10],
    [0, 1, 2, 5, 6, 7, 8, 9, 11],
    [1, 2, 10]]
def exterior : SimpleGraph (Fin 12) where
  Adj u v := v ∈ exteriorStars u
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel exterior.Adj := by unfold exterior; infer_instance
def port (i : FanTailResetRepair.Port 1) : Fin 12 := ⟨i.val,by have := i.isLt; omega⟩
def read : exterior →g cone where
  toFun v := ⟨v.val,by have := v.isLt; omega⟩
  map_rel' := by decide +kernel
def collar : FacialComponentBoundary.Collar exterior coneRotation 10 where
  centre := 12
  read := read
  read_injective := by intro u v eq; exact Fin.ext (congrArg (fun v : Fin 13 => v.val) eq)
  outside := by
    intro v eq
    have actual := congrArg Fin.val eq
    have bound := v.isLt
    change v.val = 12 at actual
    omega
  port := port
  port_injective := by intro u v eq; exact Fin.ext (congrArg (fun v : Fin 12 => v.val) eq)
  edge := by decide +kernel
  turn := by
    intro i j next
    apply Dart.ext
    change coneStep (read (port i),12) = (12,read (port j))
    exact (by decide +kernel : ∀ i j : Fin 10, i.val + 1 = j.val →
      coneStep (read (port i),12) = (12,read (port j))) i j next

abbrev model := FanTailResetRepair.graph (H := exterior) port
def encode : Vertex (Fin 12) 3 → Fin 19
  | .inl v => (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 18] : Fin 12 → Fin 19) v
  | .inr none => 10
  | .inr (some (i,false)) => ⟨11 + 2*i.val,by have := i.isLt; omega⟩
  | .inr (some (i,true)) => ⟨12 + 2*i.val,by have := i.isLt; omega⟩
def decode : Fin 19 → Vertex (Fin 12) 3 :=
  ![.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr none,
    .inr (some (0,false)), .inr (some (0,true)), .inr (some (1,false)), .inr (some (1,true)),
    .inr (some (2,false)), .inr (some (2,true)), .inl 10, .inl 11]
def iso : model ≃g native where
  toFun := encode
  invFun := decode
  left_inv := by decide +kernel
  right_inv := by decide +kernel
  map_rel_iff' := by decide +kernel
theorem prescribed_degrees : (nativeStars 10).length = 9 ∧
    ∀ i : Fin 6, (nativeStars ⟨11 + i.val,by have := i.isLt; omega⟩).length = 5 := by
  decide +kernel
theorem residual_degrees : ∀ i : Fin 3,
    5 ≤ (nativeStars ⟨i.val,by have := i.isLt; omega⟩).length := by decide +kernel

def value : Fin 12 → Color := ![c2,c1,c2,c0,c2,c3,c1,c2,c1,c3,c0,c3]
def incoming : exterior.Coloring Color := .mk value (by decide +kernel)
theorem fixed : ∀ i : Fin 7, incoming (port (FanTailResetRepair.pre i)) =
    FanInnerHatRepair.frame i := by decide +kernel
theorem free_values : ∀ i : Fin 3, incoming (port (FanTailResetRepair.frees i)) =
    if i.val = 0 then c2 else c1 := by decide +kernel
theorem binary : ∀ i : Fin 2, incoming (port (FanTailResetRepair.hats
    (FanTailResetReconstruction.later i))) = c2 ∨
    incoming (port (FanTailResetRepair.hats (FanTailResetReconstruction.later i))) = c3 := by
  decide +kernel
theorem last_hat : incoming (port (FanTailResetRepair.lastHat 1)) = c3 := by decide +kernel
theorem first_two : incoming (port (FanTailResetRepair.hats
    (FanTailResetReconstruction.later (0 : Fin 2)))) = c2 := by decide +kernel
def shared := (incoming.bicoloredSubgraph c0 c1).connectedComponentMk
  ⟨(6 : Fin 12),by change incoming (6 : Fin 12) = c0 ∨ incoming 6 = c1; decide +kernel⟩
theorem at_gate : (10 : Fin 12) ∈ incoming.kempeComponentSet c0 c1 shared :=
  incoming.mem_kempeComponentSet_of_adj (incoming.mem_kempeComponentSet_self _)
    (by decide +kernel) (by change incoming (10 : Fin 12) = c0 ∨ incoming 10 = c1; decide +kernel)
theorem joined : ∀ i : Fin 2, port (FanTailResetRepair.frees i.succ) ∈
    incoming.kempeComponentSet c0 c1 shared := by
  have checked : ∀ i : Fin 2, exterior.Adj 10 (port (FanTailResetRepair.frees i.succ)) ∧
      (incoming (port (FanTailResetRepair.frees i.succ)) = c0 ∨
        incoming (port (FanTailResetRepair.frees i.succ)) = c1) := by decide +kernel
  intro i
  exact incoming.mem_kempeComponentSet_of_adj at_gate (checked i).1 (checked i).2

theorem no_direct : ¬ ∃ F : model.Coloring Color, ∀ v, F (.inl v) = incoming v :=
  FanInnerHatRepair.not_direct port incoming free_values fixed (by decide) first_two

theorem native_repair :
    ∃ D : exterior.Coloring Color, ∃ _h : History incoming D,
      ∃ F : native.Coloring Color, ∀ v, F (encode (.inl v)) = D v := by
  obtain ⟨D,history,F,same⟩ := FanInnerHatRepair.repair port incoming
    (KempeBoundaryOrder.of_collar collar cone_cyclic cone_connected cone_planar)
    shared joined free_values fixed binary last_hat
  refine ⟨D,history,F.comp iso.symm.toHom,?_⟩
  intro v
  change F (iso.symm (iso (.inl v))) = D v
  rw [iso.symm_apply_apply]
  exact same v

end Nine

namespace Eleven

def nativeStars : Fin 23 → List (Fin 23) :=
  ![[1, 12, 20, 11, 21],
    [0, 21, 22, 2, 12],
    [1, 22, 21, 5, 3, 13, 12],
    [2, 5, 4, 13],
    [3, 5, 14, 13],
    [2, 21, 6, 15, 14, 4, 3],
    [5, 21, 7, 16, 15],
    [6, 21, 8, 17, 16],
    [7, 21, 9, 18, 17],
    [8, 21, 10, 19, 18],
    [9, 21, 11, 20, 19],
    [0, 20, 10, 21],
    [0, 1, 2, 13, 14, 15, 16, 17, 18, 19, 20],
    [2, 3, 4, 14, 12],
    [4, 5, 15, 12, 13],
    [5, 6, 16, 12, 14],
    [6, 7, 17, 12, 15],
    [7, 8, 18, 12, 16],
    [8, 9, 19, 12, 17],
    [9, 10, 20, 12, 18],
    [0, 12, 19, 10, 11],
    [0, 11, 10, 9, 8, 7, 6, 5, 2, 22, 1],
    [1, 21, 2]]
def native : SimpleGraph (Fin 23) where
  Adj u v := v ∈ nativeStars u
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel native.Adj := by unfold native; infer_instance
def nativeRows : GraphRotationRows.Rows native :=
  ⟨nativeStars,by decide +kernel,fun _ _ => Iff.rfl⟩
def nativeRotation := nativeRows.rotation (⟨(0,1),by decide +kernel⟩ : native.Dart)
theorem native_cyclic : nativeRotation.IsVertexwiseCyclic := nativeRows.cyclic _
def nativeStep (p : Fin 23 × Fin 23) := (p.2,nativeRows.next p.2 p.1)
theorem native_triangular : ExceptionalOverlap.Triangular nativeRotation := by
  have checked : ∀ u, (nativeStars u).all (fun v => decide
      (nativeStep (nativeStep (nativeStep (u,v))) = (u,v))) = true := by decide +kernel
  intro d
  apply Dart.ext
  change nativeStep (nativeStep (nativeStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)
def nativeTour : List (Fin 23) :=
  [0, 1, 21, 11, 20, 12, 2, 22, 2, 5, 6, 7, 8, 9, 10, 19, 18, 17, 16, 15, 14, 4, 3, 13, 3, 4,
    14, 15, 16, 17, 18, 19, 10, 9, 8, 7, 6, 5, 2, 12, 20, 11, 21, 1, 0]
theorem native_connected : native.Connected :=
  connected_of_tour _ nativeTour (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem native_planar : (SimpleGraphBridge.rotationHypermap nativeRotation).Planar := by
  apply (GraphTriangulationEuler.planar_iff_balance _ native_cyclic native_connected
    (GraphTriangulationEuler.covered native_connected) native_triangular).mpr
  rw [Nat.card_fin,nativeRows.dart_count]
  decide +kernel

def coneStars : Fin 15 → List (Fin 15) :=
  ![[1, 14, 11, 12],
    [0, 12, 13, 2, 14],
    [1, 13, 12, 5, 3, 14],
    [2, 5, 4, 14],
    [3, 5, 14],
    [2, 12, 6, 14, 4, 3],
    [5, 12, 7, 14],
    [6, 12, 8, 14],
    [7, 12, 9, 14],
    [8, 12, 10, 14],
    [9, 12, 11, 14],
    [0, 14, 10, 12],
    [0, 11, 10, 9, 8, 7, 6, 5, 2, 13, 1],
    [1, 12, 2],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]]
def cone : SimpleGraph (Fin 15) where
  Adj u v := v ∈ coneStars u
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel cone.Adj := by unfold cone; infer_instance
def coneRows : GraphRotationRows.Rows cone :=
  ⟨coneStars,by decide +kernel,fun _ _ => Iff.rfl⟩
def coneRotation := coneRows.rotation (⟨(0,1),by decide +kernel⟩ : cone.Dart)
theorem cone_cyclic : coneRotation.IsVertexwiseCyclic := coneRows.cyclic _
def coneStep (p : Fin 15 × Fin 15) := (p.2,coneRows.next p.2 p.1)
theorem cone_triangular : ExceptionalOverlap.Triangular coneRotation := by
  have checked : ∀ u, (coneStars u).all (fun v => decide
      (coneStep (coneStep (coneStep (u,v))) = (u,v))) = true := by decide +kernel
  intro d
  apply Dart.ext
  change coneStep (coneStep (coneStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)
def coneTour : List (Fin 15) :=
  [0, 1, 12, 11, 14, 2, 13, 2, 5, 6, 7, 8, 9, 10, 9, 8, 7, 6, 5, 4, 3, 4, 5, 2, 14, 11, 12, 1,
    0]
theorem cone_connected : cone.Connected :=
  connected_of_tour _ coneTour (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem cone_planar : (SimpleGraphBridge.rotationHypermap coneRotation).Planar := by
  apply (GraphTriangulationEuler.planar_iff_balance _ cone_cyclic cone_connected
    (GraphTriangulationEuler.covered cone_connected) cone_triangular).mpr
  rw [Nat.card_fin,coneRows.dart_count]
  decide +kernel

def exteriorStars : Fin 14 → List (Fin 14) :=
  ![[1, 11, 12],
    [0, 2, 12, 13],
    [1, 3, 5, 12, 13],
    [2, 4, 5],
    [3, 5],
    [2, 3, 4, 6, 12],
    [5, 7, 12],
    [6, 8, 12],
    [7, 9, 12],
    [8, 10, 12],
    [9, 11, 12],
    [0, 10, 12],
    [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 13],
    [1, 2, 12]]
def exterior : SimpleGraph (Fin 14) where
  Adj u v := v ∈ exteriorStars u
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel exterior.Adj := by unfold exterior; infer_instance
def port (i : FanTailResetRepair.Port 2) : Fin 14 := ⟨i.val,by have := i.isLt; omega⟩
def read : exterior →g cone where
  toFun v := ⟨v.val,by have := v.isLt; omega⟩
  map_rel' := by decide +kernel
def collar : FacialComponentBoundary.Collar exterior coneRotation 12 where
  centre := 14
  read := read
  read_injective := by intro u v eq; exact Fin.ext (congrArg (fun v : Fin 15 => v.val) eq)
  outside := by
    intro v eq
    have actual := congrArg Fin.val eq
    have bound := v.isLt
    change v.val = 14 at actual
    omega
  port := port
  port_injective := by intro u v eq; exact Fin.ext (congrArg (fun v : Fin 14 => v.val) eq)
  edge := by decide +kernel
  turn := by
    intro i j next
    apply Dart.ext
    change coneStep (read (port i),14) = (14,read (port j))
    exact (by decide +kernel : ∀ i j : Fin 12, i.val + 1 = j.val →
      coneStep (read (port i),14) = (14,read (port j))) i j next

abbrev model := FanTailResetRepair.graph (H := exterior) port
def encode : Vertex (Fin 14) 4 → Fin 23
  | .inl v => (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 21, 22] : Fin 14 → Fin 23) v
  | .inr none => 12
  | .inr (some (i,false)) => ⟨13 + 2*i.val,by have := i.isLt; omega⟩
  | .inr (some (i,true)) => ⟨14 + 2*i.val,by have := i.isLt; omega⟩
def decode : Fin 23 → Vertex (Fin 14) 4 :=
  ![.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10,
    .inl 11, .inr none, .inr (some (0,false)), .inr (some (0,true)), .inr (some (1,false)), .inr
    (some (1,true)), .inr (some (2,false)), .inr (some (2,true)), .inr (some (3,false)), .inr
    (some (3,true)), .inl 12, .inl 13]
def iso : model ≃g native where
  toFun := encode
  invFun := decode
  left_inv := by decide +kernel
  right_inv := by decide +kernel
  map_rel_iff' := by decide +kernel
theorem prescribed_degrees : (nativeStars 12).length = 11 ∧
    ∀ i : Fin 8, (nativeStars ⟨13 + i.val,by have := i.isLt; omega⟩).length = 5 := by
  decide +kernel
theorem residual_degrees : ∀ i : Fin 3,
    5 ≤ (nativeStars ⟨i.val,by have := i.isLt; omega⟩).length := by decide +kernel

def value : Fin 14 → Color := ![c2,c1,c2,c0,c2,c3,c1,c2,c1,c2,c1,c3,c0,c3]
def incoming : exterior.Coloring Color := .mk value (by decide +kernel)
theorem fixed : ∀ i : Fin 7, incoming (port (FanTailResetRepair.pre i)) =
    FanInnerHatRepair.frame i := by decide +kernel
theorem free_values : ∀ i : Fin 4, incoming (port (FanTailResetRepair.frees i)) =
    if i.val = 0 then c2 else c1 := by decide +kernel
theorem binary : ∀ i : Fin 3, incoming (port (FanTailResetRepair.hats
    (FanTailResetReconstruction.later i))) = c2 ∨
    incoming (port (FanTailResetRepair.hats (FanTailResetReconstruction.later i))) = c3 := by
  decide +kernel
theorem last_hat : incoming (port (FanTailResetRepair.lastHat 2)) = c3 := by decide +kernel
theorem first_two : incoming (port (FanTailResetRepair.hats
    (FanTailResetReconstruction.later (0 : Fin 3)))) = c2 := by decide +kernel
def shared := (incoming.bicoloredSubgraph c0 c1).connectedComponentMk
  ⟨(6 : Fin 14),by change incoming (6 : Fin 14) = c0 ∨ incoming 6 = c1; decide +kernel⟩
theorem at_gate : (12 : Fin 14) ∈ incoming.kempeComponentSet c0 c1 shared :=
  incoming.mem_kempeComponentSet_of_adj (incoming.mem_kempeComponentSet_self _)
    (by decide +kernel) (by change incoming (12 : Fin 14) = c0 ∨ incoming 12 = c1; decide +kernel)
theorem joined : ∀ i : Fin 3, port (FanTailResetRepair.frees i.succ) ∈
    incoming.kempeComponentSet c0 c1 shared := by
  have checked : ∀ i : Fin 3, exterior.Adj 12 (port (FanTailResetRepair.frees i.succ)) ∧
      (incoming (port (FanTailResetRepair.frees i.succ)) = c0 ∨
        incoming (port (FanTailResetRepair.frees i.succ)) = c1) := by decide +kernel
  intro i
  exact incoming.mem_kempeComponentSet_of_adj at_gate (checked i).1 (checked i).2

theorem no_direct : ¬ ∃ F : model.Coloring Color, ∀ v, F (.inl v) = incoming v :=
  FanInnerHatRepair.not_direct port incoming free_values fixed (by decide) first_two

theorem native_repair :
    ∃ D : exterior.Coloring Color, ∃ _h : History incoming D,
      ∃ F : native.Coloring Color, ∀ v, F (encode (.inl v)) = D v := by
  obtain ⟨D,history,F,same⟩ := FanInnerHatRepair.repair port incoming
    (KempeBoundaryOrder.of_collar collar cone_cyclic cone_connected cone_planar)
    shared joined free_values fixed binary last_hat
  refine ⟨D,history,F.comp iso.symm.toHom,?_⟩
  intro v
  change F (iso.symm (iso (.inl v))) = D v
  rw [iso.symm_apply_apply]
  exact same v

end Eleven

end
end FourColor.FanInnerHatNative
