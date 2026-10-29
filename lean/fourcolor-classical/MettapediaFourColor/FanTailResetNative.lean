import MettapediaFourColor.FanTailResetRepair
import MettapediaFourColor.GraphRotationRows
import MettapediaFourColor.GraphTriangulationEuler

/-!
# Two native consumers of the shared fan-tail repair

Each actual spherical fan has six or eight degree-five petals. Four
certified current-component exchanges reach the tail-reset domain; the
supplied tail path then repairs the entire native graph in one exchange.
All exterior values are retained jointly. These hosts are ordinary planar
examples, not minimal-counterexample geometries or a universal fan source.
-/

namespace FourColor.FanTailResetNative

open Color SimpleGraph PairedFanReconstruction
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate
open Mettapedia.GSLT.Ultrainfinite

noncomputable section

private theorem connected_of_tour {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (walk : List (Fin n)) (ne : walk ≠ []) (chain : walk.IsChain G.Adj)
    (covers : ∀ v, v ∈ walk) : G.Connected := by
  let p := Walk.ofSupport walk ne chain
  have reach (v : Fin n) : G.Reachable (walk.head ne) v := by
    refine ⟨p.takeUntil v ?_⟩
    simpa only [p,Walk.support_ofSupport] using covers v
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

private theorem certified_step {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (C D : G.Coloring Color) (a b : Color) (chain : List (Fin n)) (root : Fin n)
    (atRoot : root ∈ chain) (connected : chain.IsChain G.Adj)
    (active : ∀ v ∈ chain, C v = a ∨ C v = b)
    (closed : ∀ v ∈ chain, ∀ w, G.Adj v w → (C w = a ∨ C w = b) → w ∈ chain)
    (values : ∀ v, D v = if v ∈ chain then Equiv.swap a b (C v) else C v) :
    ∃ h : History C D, h.length = 1 := by
  let K := (C.bicoloredSubgraph a b).connectedComponentMk ⟨root,active root atRoot⟩
  have member : root ∈ C.kempeComponentSet a b K := C.mem_kempeComponentSet_self _
  have same : C.swapOnKempeComponent a b K = D := by
    ext v
    rw [C.swap_apply_of_chain a b K chain connected active closed atRoot member]
    exact (values v).symm
  rw [← same]
  exact ⟨.cons (.switch C a b K) (.refl _),rfl⟩

namespace Nine

def nativeStars : Fin 19 → List (Fin 19) :=
  ![[1, 10, 16, 9, 8, 7, 6, 17, 18],
    [0, 18, 17, 2, 10],
    [1, 17, 4, 3, 11, 10],
    [2, 4, 11],
    [2, 17, 5, 12, 11, 3],
    [4, 17, 6, 13, 12],
    [0, 7, 14, 13, 5, 17],
    [0, 8, 15, 14, 6],
    [0, 9, 16, 15, 7],
    [0, 16, 8],
    [0, 1, 2, 11, 12, 13, 14, 15, 16],
    [2, 3, 4, 12, 10],
    [4, 5, 13, 10, 11],
    [5, 6, 14, 10, 12],
    [6, 7, 15, 10, 13],
    [7, 8, 16, 10, 14],
    [0, 10, 15, 8, 9],
    [0, 6, 5, 4, 2, 1, 18],
    [0, 17, 1]]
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
  [0, 1, 18, 17, 6, 7, 8, 9, 16, 10, 2, 4, 5, 13, 14, 15, 14, 13, 12, 11, 3, 11, 12, 13, 5,
    4, 2, 10, 16, 9, 8, 7, 6, 17, 18, 1, 0]
theorem native_connected : native.Connected :=
  connected_of_tour _ nativeTour (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem native_planar : (SimpleGraphBridge.rotationHypermap nativeRotation).Planar := by
  apply (GraphTriangulationEuler.planar_iff_balance _ native_cyclic native_connected
    (GraphTriangulationEuler.covered native_connected) native_triangular).mpr
  rw [Nat.card_fin,nativeRows.dart_count]
  decide +kernel

def coneStars : Fin 13 → List (Fin 13) :=
  ![[1, 12, 9, 8, 7, 6, 10, 11],
    [0, 11, 10, 2, 12],
    [1, 10, 4, 3, 12],
    [2, 4, 12],
    [2, 10, 5, 12, 3],
    [4, 10, 6, 12],
    [0, 7, 12, 5, 10],
    [0, 8, 12, 6],
    [0, 9, 12, 7],
    [0, 12, 8],
    [0, 6, 5, 4, 2, 1, 11],
    [0, 10, 1],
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
  [0, 1, 11, 10, 6, 7, 8, 9, 12, 2, 4, 5, 4, 3, 4, 2, 12, 9, 8, 7, 6, 10, 11, 1, 0]
theorem cone_connected : cone.Connected :=
  connected_of_tour _ coneTour (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem cone_planar : (SimpleGraphBridge.rotationHypermap coneRotation).Planar := by
  apply (GraphTriangulationEuler.planar_iff_balance _ cone_cyclic cone_connected
    (GraphTriangulationEuler.covered cone_connected) cone_triangular).mpr
  rw [Nat.card_fin,coneRows.dart_count]
  decide +kernel

def exteriorStars : Fin 12 → List (Fin 12) :=
  ![[1, 9, 8, 7, 6, 10, 11],
    [0, 11, 10, 2],
    [1, 10, 4, 3],
    [2, 4],
    [2, 10, 5, 3],
    [4, 10, 6],
    [0, 7, 5, 10],
    [0, 8, 6],
    [0, 9, 7],
    [0, 8],
    [0, 6, 5, 4, 2, 1, 11],
    [0, 10, 1]]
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
    exact (by decide +kernel : ∀ i j : Fin 10, i.val+1 = j.val →
      coneStep (read (port i),12) = (12,read (port j))) i j next

abbrev model := FanTailResetRepair.graph (H := exterior) port
def encode : Vertex (Fin 12) 3 → Fin 19
  | .inl v => (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 18] : Fin 12 → Fin 19) v
  | .inr none => 10
  | .inr (some (i,false)) => ⟨11+2*i.val,by have := i.isLt; omega⟩
  | .inr (some (i,true)) => ⟨12+2*i.val,by have := i.isLt; omega⟩
def decode : Fin 19 → Vertex (Fin 12) 3 :=
  ![.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr
    none, .inr (some (0,false)), .inr (some (0,true)), .inr (some (1,false)), .inr (some
    (1,true)), .inr (some (2,false)), .inr (some (2,true)), .inl 10, .inl 11]
def iso : model ≃g native where
  toFun := encode
  invFun := decode
  left_inv := by decide +kernel
  right_inv := by decide +kernel
  map_rel_iff' := by decide +kernel
theorem prescribed_degrees : (nativeStars 10).length = 9 ∧
    ∀ i : Fin 6, (nativeStars ⟨11+i.val,by have := i.isLt; omega⟩).length = 5 := by
  decide +kernel
theorem residual_degrees : ∀ i : Fin 3,
    5 ≤ (nativeStars ⟨i.val,by have := i.isLt; omega⟩).length := by decide +kernel

def value (s : Fin 5) (v : Fin 12) : Color :=
  if v.val = 11 then (if 2 ≤ s.val then c2 else if 1 ≤ s.val then c3 else c0)
  else if v.val = 10 then (if 1 ≤ s.val then c0 else c3)
  else if v.val = 0 then (if 2 ≤ s.val then c3 else c2)
  else if v.val = 1 then c1
  else if v.val = 2 then c2
  else if v.val = 5 ∧ 1 ≤ s.val then c3
  else if v.val = 6 ∧ 3 ≤ s.val then c2
  else if v.val = 9 ∧ 4 ≤ s.val then c2
  else if v.val % 2 = 1 then c0 else c1
def field (s : Fin 5) : exterior.Coloring Color := .mk (value s) (by
  intro u v edge
  exact (by decide +kernel : ∀ s : Fin 5, ∀ u v, exterior.Adj u v → value s u ≠ value s v)
    s u v edge)
abbrev initial := field 0
abbrev incoming := field 4
theorem source_history : ∃ h : History initial incoming, h.length = 4 := by
  obtain ⟨h0,len0⟩ := certified_step exterior (field 0) (field 1) c0 c3
    [5, 10, 11] 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨h1,len1⟩ := certified_step exterior (field 1) (field 2) c2 c3
    [0, 11] 0 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨h2,len2⟩ := certified_step exterior (field 2) (field 3) c1 c2
    [6] 6 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨h3,len3⟩ := certified_step exterior (field 3) (field 4) c0 c2
    [9] 9 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨h0.append (h1.append (h2.append h3)),?_⟩
  simp only [Route.length_append,len0,len1,len2,len3]

theorem fixed : ∀ i : Fin 7, incoming (port (FanTailResetRepair.pre i)) =
    FanTailResetRepair.frame i := by decide +kernel
theorem tail_hats : ∀ i : Fin 2,
    incoming (port (FanTailResetRepair.hats (FanTailResetReconstruction.later i))) = c0 ∨
    incoming (port (FanTailResetRepair.hats (FanTailResetReconstruction.later i))) = c2 := by
  decide +kernel
theorem first_hat : incoming (port (FanTailResetRepair.hats
    (FanTailResetReconstruction.later (0 : Fin 2)))) = c0 := by decide +kernel
theorem last_hat : incoming (port (FanTailResetRepair.lastHat 1)) = c2 := by decide +kernel
theorem tail_free : ∀ i : Fin 1, incoming (port (FanTailResetRepair.frees
    (FanTailResetReconstruction.later i))) = c1 := by decide +kernel
theorem zero_tail : ∀ i : Fin 1, incoming (port (FanTailResetRepair.hats
    (FanTailResetReconstruction.later i.castSucc))) = c0 := by decide +kernel
theorem consecutive : ∀ i j : FanTailResetRepair.Port 1, i.val+1 = j.val →
    exterior.Adj (port i) (port j) := by decide +kernel
def endComponent := (incoming.bicoloredSubgraph c2 c3).connectedComponentMk
  ⟨port (FanTailResetRepair.lastHat 1),Or.inl last_hat⟩
theorem at_right : port (FanTailResetRepair.lastHat 1) ∈
    incoming.kempeComponentSet c2 c3 endComponent := incoming.mem_kempeComponentSet_self _
theorem at_left : port (FanTailResetRepair.pre 5) ∈
    incoming.kempeComponentSet c2 c3 endComponent := by
  have atA : (0 : Fin 12) ∈ incoming.kempeComponentSet c2 c3 endComponent :=
    incoming.mem_kempeComponentSet_of_adj at_right (by decide +kernel)
      (by change incoming (0 : Fin 12) = c2 ∨ incoming 0 = c3; decide +kernel)
  have atG : (6 : Fin 12) ∈ incoming.kempeComponentSet c2 c3 endComponent :=
    incoming.mem_kempeComponentSet_of_adj atA (by decide +kernel)
      (by change incoming (6 : Fin 12) = c2 ∨ incoming 6 = c3; decide +kernel)
  exact incoming.mem_kempeComponentSet_of_adj atG (by decide +kernel)
    (by change incoming (5 : Fin 12) = c2 ∨ incoming 5 = c3; decide +kernel)
theorem no_direct : ¬ ∃ F : model.Coloring Color, ∀ v, F (.inl v) = incoming v :=
  FanTailResetRepair.not_direct port incoming fixed last_hat tail_free (by decide)

theorem model_repair :
    ∃ D : exterior.Coloring Color, ∃ h : History incoming D, h.length = 1 ∧
      ∃ F : model.Coloring Color, ∀ v, F (.inl v) = D v :=
  FanTailResetRepair.repair_one port incoming fixed tail_hats first_hat last_hat tail_free
    consecutive (KempeBoundaryOrder.of_collar collar cone_cyclic cone_connected cone_planar)
    endComponent at_left at_right (by decide) zero_tail

theorem native_repair :
    ∃ D : exterior.Coloring Color, ∃ h : History initial D, h.length = 5 ∧
      ∃ F : native.Coloring Color, ∀ v, F (encode (.inl v)) = D v := by
  obtain ⟨before,before_length⟩ := source_history
  obtain ⟨D,after,after_length,F,same⟩ := model_repair
  refine ⟨D,before.append after,?_,F.comp iso.symm.toHom,?_⟩
  · simp only [Route.length_append,before_length,after_length]
  · intro v
    change F (iso.symm (iso (.inl v))) = D v
    rw [iso.symm_apply_apply]
    exact same v

end Nine

namespace Eleven

def nativeStars : Fin 23 → List (Fin 23) :=
  ![[1, 12, 20, 11, 10, 9, 8, 7, 6, 21, 22],
    [0, 22, 21, 2, 12],
    [1, 21, 4, 3, 13, 12],
    [2, 4, 13],
    [2, 21, 5, 14, 13, 3],
    [4, 21, 6, 15, 14],
    [0, 7, 16, 15, 5, 21],
    [0, 8, 17, 16, 6],
    [0, 9, 18, 17, 7],
    [0, 10, 19, 18, 8],
    [0, 11, 20, 19, 9],
    [0, 20, 10],
    [0, 1, 2, 13, 14, 15, 16, 17, 18, 19, 20],
    [2, 3, 4, 14, 12],
    [4, 5, 15, 12, 13],
    [5, 6, 16, 12, 14],
    [6, 7, 17, 12, 15],
    [7, 8, 18, 12, 16],
    [8, 9, 19, 12, 17],
    [9, 10, 20, 12, 18],
    [0, 12, 19, 10, 11],
    [0, 6, 5, 4, 2, 1, 22],
    [0, 21, 1]]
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
  [0, 1, 22, 21, 6, 7, 8, 9, 10, 11, 20, 12, 2, 4, 5, 15, 16, 17, 18, 19, 18, 17, 16, 15,
    14, 13, 3, 13, 14, 15, 5, 4, 2, 12, 20, 11, 10, 9, 8, 7, 6, 21, 22, 1, 0]
theorem native_connected : native.Connected :=
  connected_of_tour _ nativeTour (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem native_planar : (SimpleGraphBridge.rotationHypermap nativeRotation).Planar := by
  apply (GraphTriangulationEuler.planar_iff_balance _ native_cyclic native_connected
    (GraphTriangulationEuler.covered native_connected) native_triangular).mpr
  rw [Nat.card_fin,nativeRows.dart_count]
  decide +kernel

def coneStars : Fin 15 → List (Fin 15) :=
  ![[1, 14, 11, 10, 9, 8, 7, 6, 12, 13],
    [0, 13, 12, 2, 14],
    [1, 12, 4, 3, 14],
    [2, 4, 14],
    [2, 12, 5, 14, 3],
    [4, 12, 6, 14],
    [0, 7, 14, 5, 12],
    [0, 8, 14, 6],
    [0, 9, 14, 7],
    [0, 10, 14, 8],
    [0, 11, 14, 9],
    [0, 14, 10],
    [0, 6, 5, 4, 2, 1, 13],
    [0, 12, 1],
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
  [0, 1, 13, 12, 6, 7, 8, 9, 10, 11, 14, 2, 4, 5, 4, 3, 4, 2, 14, 11, 10, 9, 8, 7, 6, 12,
    13, 1, 0]
theorem cone_connected : cone.Connected :=
  connected_of_tour _ coneTour (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem cone_planar : (SimpleGraphBridge.rotationHypermap coneRotation).Planar := by
  apply (GraphTriangulationEuler.planar_iff_balance _ cone_cyclic cone_connected
    (GraphTriangulationEuler.covered cone_connected) cone_triangular).mpr
  rw [Nat.card_fin,coneRows.dart_count]
  decide +kernel

def exteriorStars : Fin 14 → List (Fin 14) :=
  ![[1, 11, 10, 9, 8, 7, 6, 12, 13],
    [0, 13, 12, 2],
    [1, 12, 4, 3],
    [2, 4],
    [2, 12, 5, 3],
    [4, 12, 6],
    [0, 7, 5, 12],
    [0, 8, 6],
    [0, 9, 7],
    [0, 10, 8],
    [0, 11, 9],
    [0, 10],
    [0, 6, 5, 4, 2, 1, 13],
    [0, 12, 1]]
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
    exact (by decide +kernel : ∀ i j : Fin 12, i.val+1 = j.val →
      coneStep (read (port i),14) = (14,read (port j))) i j next

abbrev model := FanTailResetRepair.graph (H := exterior) port
def encode : Vertex (Fin 14) 4 → Fin 23
  | .inl v => (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 21, 22] : Fin 14 → Fin 23) v
  | .inr none => 12
  | .inr (some (i,false)) => ⟨13+2*i.val,by have := i.isLt; omega⟩
  | .inr (some (i,true)) => ⟨14+2*i.val,by have := i.isLt; omega⟩
def decode : Fin 23 → Vertex (Fin 14) 4 :=
  ![.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10,
    .inl 11, .inr none, .inr (some (0,false)), .inr (some (0,true)), .inr (some (1,false)),
    .inr (some (1,true)), .inr (some (2,false)), .inr (some (2,true)), .inr (some
    (3,false)), .inr (some (3,true)), .inl 12, .inl 13]
def iso : model ≃g native where
  toFun := encode
  invFun := decode
  left_inv := by decide +kernel
  right_inv := by decide +kernel
  map_rel_iff' := by decide +kernel
theorem prescribed_degrees : (nativeStars 12).length = 11 ∧
    ∀ i : Fin 8, (nativeStars ⟨13+i.val,by have := i.isLt; omega⟩).length = 5 := by
  decide +kernel
theorem residual_degrees : ∀ i : Fin 3,
    5 ≤ (nativeStars ⟨i.val,by have := i.isLt; omega⟩).length := by decide +kernel

def value (s : Fin 5) (v : Fin 14) : Color :=
  if v.val = 13 then (if 2 ≤ s.val then c2 else if 1 ≤ s.val then c3 else c0)
  else if v.val = 12 then (if 1 ≤ s.val then c0 else c3)
  else if v.val = 0 then (if 2 ≤ s.val then c3 else c2)
  else if v.val = 1 then c1
  else if v.val = 2 then c2
  else if v.val = 5 ∧ 1 ≤ s.val then c3
  else if v.val = 6 ∧ 3 ≤ s.val then c2
  else if v.val = 11 ∧ 4 ≤ s.val then c2
  else if v.val % 2 = 1 then c0 else c1
def field (s : Fin 5) : exterior.Coloring Color := .mk (value s) (by
  intro u v edge
  exact (by decide +kernel : ∀ s : Fin 5, ∀ u v, exterior.Adj u v → value s u ≠ value s v)
    s u v edge)
abbrev initial := field 0
abbrev incoming := field 4
theorem source_history : ∃ h : History initial incoming, h.length = 4 := by
  obtain ⟨h0,len0⟩ := certified_step exterior (field 0) (field 1) c0 c3
    [5, 12, 13] 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨h1,len1⟩ := certified_step exterior (field 1) (field 2) c2 c3
    [0, 13] 0 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨h2,len2⟩ := certified_step exterior (field 2) (field 3) c1 c2
    [6] 6 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨h3,len3⟩ := certified_step exterior (field 3) (field 4) c0 c2
    [11] 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨h0.append (h1.append (h2.append h3)),?_⟩
  simp only [Route.length_append,len0,len1,len2,len3]

theorem fixed : ∀ i : Fin 7, incoming (port (FanTailResetRepair.pre i)) =
    FanTailResetRepair.frame i := by decide +kernel
theorem tail_hats : ∀ i : Fin 3,
    incoming (port (FanTailResetRepair.hats (FanTailResetReconstruction.later i))) = c0 ∨
    incoming (port (FanTailResetRepair.hats (FanTailResetReconstruction.later i))) = c2 := by
  decide +kernel
theorem first_hat : incoming (port (FanTailResetRepair.hats
    (FanTailResetReconstruction.later (0 : Fin 3)))) = c0 := by decide +kernel
theorem last_hat : incoming (port (FanTailResetRepair.lastHat 2)) = c2 := by decide +kernel
theorem tail_free : ∀ i : Fin 2, incoming (port (FanTailResetRepair.frees
    (FanTailResetReconstruction.later i))) = c1 := by decide +kernel
theorem zero_tail : ∀ i : Fin 2, incoming (port (FanTailResetRepair.hats
    (FanTailResetReconstruction.later i.castSucc))) = c0 := by decide +kernel
theorem consecutive : ∀ i j : FanTailResetRepair.Port 2, i.val+1 = j.val →
    exterior.Adj (port i) (port j) := by decide +kernel
def endComponent := (incoming.bicoloredSubgraph c2 c3).connectedComponentMk
  ⟨port (FanTailResetRepair.lastHat 2),Or.inl last_hat⟩
theorem at_right : port (FanTailResetRepair.lastHat 2) ∈
    incoming.kempeComponentSet c2 c3 endComponent := incoming.mem_kempeComponentSet_self _
theorem at_left : port (FanTailResetRepair.pre 5) ∈
    incoming.kempeComponentSet c2 c3 endComponent := by
  have atA : (0 : Fin 14) ∈ incoming.kempeComponentSet c2 c3 endComponent :=
    incoming.mem_kempeComponentSet_of_adj at_right (by decide +kernel)
      (by change incoming (0 : Fin 14) = c2 ∨ incoming 0 = c3; decide +kernel)
  have atG : (6 : Fin 14) ∈ incoming.kempeComponentSet c2 c3 endComponent :=
    incoming.mem_kempeComponentSet_of_adj atA (by decide +kernel)
      (by change incoming (6 : Fin 14) = c2 ∨ incoming 6 = c3; decide +kernel)
  exact incoming.mem_kempeComponentSet_of_adj atG (by decide +kernel)
    (by change incoming (5 : Fin 14) = c2 ∨ incoming 5 = c3; decide +kernel)
theorem no_direct : ¬ ∃ F : model.Coloring Color, ∀ v, F (.inl v) = incoming v :=
  FanTailResetRepair.not_direct port incoming fixed last_hat tail_free (by decide)

theorem model_repair :
    ∃ D : exterior.Coloring Color, ∃ h : History incoming D, h.length = 1 ∧
      ∃ F : model.Coloring Color, ∀ v, F (.inl v) = D v :=
  FanTailResetRepair.repair_one port incoming fixed tail_hats first_hat last_hat tail_free
    consecutive (KempeBoundaryOrder.of_collar collar cone_cyclic cone_connected cone_planar)
    endComponent at_left at_right (by decide) zero_tail

theorem native_repair :
    ∃ D : exterior.Coloring Color, ∃ h : History initial D, h.length = 5 ∧
      ∃ F : native.Coloring Color, ∀ v, F (encode (.inl v)) = D v := by
  obtain ⟨before,before_length⟩ := source_history
  obtain ⟨D,after,after_length,F,same⟩ := model_repair
  refine ⟨D,before.append after,?_,F.comp iso.symm.toHom,?_⟩
  · simp only [Route.length_append,before_length,after_length]
  · intro v
    change F (iso.symm (iso (.inl v))) = D v
    rw [iso.symm_apply_apply]
    exact same v

end Eleven

end
end FourColor.FanTailResetNative
