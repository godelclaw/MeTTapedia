import MettapediaFourColor.FanMixedPairRepair

/-! # Actual consumers of the adaptive mixed fan repair

Two thirteen-vertex spheres realize the two- and three-exchange branches.
A third sphere has twenty-six vertices and minimum degree five. Collapsing
the five-vertex fan core to a centre supplies each ordered spherical collar.
The adaptive theorem supplies actual histories and complete reconstruction.
These are consumers of a mixed branch, not full fan reducibility.
-/

namespace FourColor.FanMixedPairNative

open Color SimpleGraph PairedFanReconstruction FanMixedPairRepair
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

set_option maxRecDepth 16384

def count : Fin 3 → ℕ | 0 => 8 | 1 => 8 | 2 => 21
instance (s : Fin 3) : NeZero (count s) :=
  ⟨by have h : 8 ≤ count s := (by decide : ∀ s, 8 ≤ count s) s; omega⟩
instance (s : Fin 3) : NeZero (count s + 1) := ⟨by omega⟩
instance (s : Fin 3) : NeZero (count s + 5) := ⟨by omega⟩

def nativeStars : (s : Fin 3) → Fin (count s + 5) → List (Fin (count s + 5))
  | 0 => ![[1,8,12,7],
    [0,7,6,5,2,8],
    [1,5,4,3,9,8],
    [2,4,9],
    [2,5,10,9,3],
    [1,6,11,10,4,2],
    [1,7,12,11,5],
    [0,12,6,1],
    [0,1,2,9,10,11,12],
    [2,3,4,10,8],
    [4,5,11,8,9],
    [5,6,12,8,10],
    [0,8,11,6,7]]
  | 1 => ![[1,8,12,7],
    [0,7,6,2,8],
    [1,6,5,4,3,9,8],
    [2,4,9],
    [2,5,10,9,3],
    [2,6,11,10,4],
    [1,7,12,11,5,2],
    [0,12,6,1],
    [0,1,2,9,10,11,12],
    [2,3,4,10,8],
    [4,5,11,8,9],
    [5,6,12,8,10],
    [0,8,11,6,7]]
  | 2 => ![[1,8,12,7,20,13],
    [0,13,14,2,8],
    [1,14,15,3,9,8],
    [2,15,16,4,9],
    [3,16,17,5,10,9],
    [4,17,18,6,11,10],
    [5,18,19,7,12,11],
    [0,12,6,19,20],
    [0,1,2,9,10,11,12],
    [2,3,4,10,8],
    [4,5,11,8,9],
    [5,6,12,8,10],
    [0,8,11,6,7],
    [0,20,25,21,14,1],
    [1,13,21,15,2],
    [2,14,21,22,16,3],
    [3,15,22,17,4],
    [4,16,22,23,18,5],
    [5,17,23,24,19,6],
    [6,18,24,25,20,7],
    [0,7,19,25,13],
    [13,25,24,23,22,15,14],
    [15,21,23,17,16],
    [17,22,21,24,18],
    [18,23,21,25,19],
    [13,20,19,24,21]]
def exteriorStars : (s : Fin 3) → Fin (count s) → List (Fin (count s))
  | 0 => ![[1,7],
    [0,7,6,5,2],
    [1,5,4,3],
    [2,4],
    [2,5,3],
    [1,6,4,2],
    [1,7,5],
    [0,6,1]]
  | 1 => ![[1,7],
    [0,7,6,2],
    [1,6,5,4,3],
    [2,4],
    [2,5,3],
    [2,6,4],
    [1,7,5,2],
    [0,6,1]]
  | 2 => ![[1,7,15,8],
    [0,8,9,2],
    [1,9,10,3],
    [2,10,11,4],
    [3,11,12,5],
    [4,12,13,6],
    [5,13,14,7],
    [0,6,14,15],
    [0,15,20,16,9,1],
    [1,8,16,10,2],
    [2,9,16,17,11,3],
    [3,10,17,12,4],
    [4,11,17,18,13,5],
    [5,12,18,19,14,6],
    [6,13,19,20,15,7],
    [0,7,14,20,8],
    [8,20,19,18,17,10,9],
    [10,16,18,12,11],
    [12,17,16,19,13],
    [13,18,16,20,14],
    [8,15,14,19,16]]
def coneStars : (s : Fin 3) → Fin (count s + 1) → List (Fin (count s + 1))
  | 0 => ![[1,8,7],
    [0,7,6,5,2,8],
    [1,5,4,3,8],
    [2,4,8],
    [2,5,8,3],
    [1,6,8,4,2],
    [1,7,8,5],
    [0,8,6,1],
    [0,1,2,3,4,5,6,7]]
  | 1 => ![[1,8,7],
    [0,7,6,2,8],
    [1,6,5,4,3,8],
    [2,4,8],
    [2,5,8,3],
    [2,6,8,4],
    [1,7,8,5,2],
    [0,8,6,1],
    [0,1,2,3,4,5,6,7]]
  | 2 => ![[1,21,7,15,8],
    [0,8,9,2,21],
    [1,9,10,3,21],
    [2,10,11,4,21],
    [3,11,12,5,21],
    [4,12,13,6,21],
    [5,13,14,7,21],
    [0,21,6,14,15],
    [0,15,20,16,9,1],
    [1,8,16,10,2],
    [2,9,16,17,11,3],
    [3,10,17,12,4],
    [4,11,17,18,13,5],
    [5,12,18,19,14,6],
    [6,13,19,20,15,7],
    [0,7,14,20,8],
    [8,20,19,18,17,10,9],
    [10,16,18,12,11],
    [12,17,16,19,13],
    [13,18,16,20,14],
    [8,15,14,19,16],
    [0,1,2,3,4,5,6,7]]
def initialValue : (s : Fin 3) → Fin (count s) → Color
  | 0 => ![c2,c1,c2,c0,c1,c0,c3,c0]
  | 1 => ![c2,c1,c2,c0,c1,c0,c3,c0]
  | 2 => ![c2,c1,c2,c0,c1,c0,c3,c0,c0,c3,c1,c3,c2,c1,c2,c1,c2,c0,c3,c0,c3]
def nativeTour : (s : Fin 3) → List (Fin (count s + 5))
  | 0 => [0,1,7,6,5,2,4,3,9,8,10,11,12,11,10,8,9,3,4,2,5,6,7,1,0]
  | 1 => [0,1,7,6,2,5,4,3,9,8,10,11,12,11,10,8,9,3,4,5,2,6,7,1,0]
  | 2 => [0,1,13,20,7,6,5,4,3,2,14,21,15,22,16,17,23,18,24,19,25,19,24,18,23,17,16,22,15,21,14,
    2,9,8,10,11,12,11,10,8,9,2,3,4,5,6,7,20,13,1,0]
def coneTour : (s : Fin 3) → List (Fin (count s + 1))
  | 0 => [0,1,7,6,5,2,4,3,8,3,4,2,5,6,7,1,0]
  | 1 => [0,1,7,6,2,5,4,3,8,3,4,5,2,6,7,1,0]
  | 2 => [0,1,8,15,7,6,5,4,3,2,9,16,10,17,11,12,18,13,19,14,20,14,19,13,18,12,11,17,10,16,9,2,
    21,2,3,4,5,6,7,15,8,1,0]

def native (s : Fin 3) : SimpleGraph (Fin (count s + 5)) where
  Adj u v := v ∈ nativeStars s u
  symm := ⟨(by decide +kernel : ∀ s u v, v ∈ nativeStars s u → u ∈ nativeStars s v) s⟩
  loopless := ⟨(by decide +kernel : ∀ s u, u ∉ nativeStars s u) s⟩
def exterior (s : Fin 3) : SimpleGraph (Fin (count s)) where
  Adj u v := v ∈ exteriorStars s u
  symm := ⟨(by decide +kernel : ∀ s u v, v ∈ exteriorStars s u → u ∈ exteriorStars s v) s⟩
  loopless := ⟨(by decide +kernel : ∀ s u, u ∉ exteriorStars s u) s⟩
def cone (s : Fin 3) : SimpleGraph (Fin (count s + 1)) where
  Adj u v := v ∈ coneStars s u
  symm := ⟨(by decide +kernel : ∀ s u v, v ∈ coneStars s u → u ∈ coneStars s v) s⟩
  loopless := ⟨(by decide +kernel : ∀ s u, u ∉ coneStars s u) s⟩
instance (s) : DecidableRel (native s).Adj := by unfold native; infer_instance
instance (s) : DecidableRel (exterior s).Adj := by unfold exterior; infer_instance
instance (s) : DecidableRel (cone s).Adj := by unfold cone; infer_instance

def nativeRows (s) : GraphRotationRows.Rows (native s) :=
  ⟨nativeStars s,(by decide +kernel : ∀ s v, (nativeStars s v).Nodup) s,fun _ _ => Iff.rfl⟩
def coneRows (s) : GraphRotationRows.Rows (cone s) :=
  ⟨coneStars s,(by decide +kernel : ∀ s v, (coneStars s v).Nodup) s,fun _ _ => Iff.rfl⟩
def nativeRotation (s) := (nativeRows s).rotation
  (⟨(0,1),(by decide +kernel : ∀ s, (native s).Adj 0 1) s⟩ : (native s).Dart)
def coneRotation (s) := (coneRows s).rotation
  (⟨(0,1),(by decide +kernel : ∀ s, (cone s).Adj 0 1) s⟩ : (cone s).Dart)
theorem native_cyclic (s) : (nativeRotation s).IsVertexwiseCyclic := (nativeRows s).cyclic _
theorem cone_cyclic (s) : (coneRotation s).IsVertexwiseCyclic := (coneRows s).cyclic _

private theorem connected_of_tour {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (walk : List (Fin n)) (ne : walk ≠ []) (chain : walk.IsChain G.Adj)
    (covers : ∀ v, v ∈ walk) : G.Connected := by
  let p := Walk.ofSupport walk ne chain
  have reach (v : Fin n) : G.Reachable (walk.head ne) v := by
    refine ⟨p.takeUntil v ?_⟩
    simpa only [p,Walk.support_ofSupport] using covers v
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

theorem native_connected (s) : (native s).Connected :=
  connected_of_tour _ (nativeTour s)
    ((by decide +kernel : ∀ s, nativeTour s ≠ []) s)
    ((by decide +kernel : ∀ s, (nativeTour s).IsChain (native s).Adj) s)
    ((by decide +kernel : ∀ s v, v ∈ nativeTour s) s)
theorem cone_connected (s) : (cone s).Connected :=
  connected_of_tour _ (coneTour s)
    ((by decide +kernel : ∀ s, coneTour s ≠ []) s)
    ((by decide +kernel : ∀ s, (coneTour s).IsChain (cone s).Adj) s)
    ((by decide +kernel : ∀ s v, v ∈ coneTour s) s)

def nativeStep (s) (p : Fin (count s + 5) × Fin (count s + 5)) :=
  (p.2,(nativeRows s).next p.2 p.1)
def coneStep (s) (p : Fin (count s + 1) × Fin (count s + 1)) :=
  (p.2,(coneRows s).next p.2 p.1)
theorem native_triangular (s) : ExceptionalOverlap.Triangular (nativeRotation s) := by
  have checked : ∀ s u, (nativeStars s u).all (fun v => decide
      (nativeStep s (nativeStep s (nativeStep s (u,v))) = (u,v))) = true := by decide +kernel
  intro d
  apply Dart.ext
  change nativeStep s (nativeStep s (nativeStep s d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked s d.fst) d.snd d.adj)
theorem cone_triangular (s) : ExceptionalOverlap.Triangular (coneRotation s) := by
  have checked : ∀ s u, (coneStars s u).all (fun v => decide
      (coneStep s (coneStep s (coneStep s (u,v))) = (u,v))) = true := by decide +kernel
  intro d
  apply Dart.ext
  change coneStep s (coneStep s (coneStep s d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked s d.fst) d.snd d.adj)
theorem native_planar (s) : (SimpleGraphBridge.rotationHypermap (nativeRotation s)).Planar := by
  apply (GraphTriangulationEuler.planar_iff_balance _ (native_cyclic s)
    (native_connected s) (GraphTriangulationEuler.covered (native_connected s))
    (native_triangular s)).mpr
  rw [Nat.card_fin,(nativeRows s).dart_count]
  exact (by decide +kernel : ∀ s,
    6 * (count s + 5) = (∑ v : Fin (count s + 5), (nativeStars s v).length) + 12) s

theorem cone_planar (s) : (SimpleGraphBridge.rotationHypermap (coneRotation s)).Planar := by
  apply (GraphTriangulationEuler.planar_iff_balance _ (cone_cyclic s)
    (cone_connected s) (GraphTriangulationEuler.covered (cone_connected s)) (cone_triangular s)).mpr
  rw [Nat.card_fin,(coneRows s).dart_count]
  exact (by decide +kernel : ∀ s,
    6 * (count s + 1) = (∑ v : Fin (count s + 1), (coneStars s v).length) + 12) s

def port (s : Fin 3) (i : Fin 8) : Fin (count s) :=
  ⟨i.val,by have := i.isLt; have : 8 ≤ count s := (by decide : ∀ s, 8 ≤ count s) s; omega⟩
def read (s : Fin 3) : exterior s →g cone s where
  toFun v := ⟨v.val,by omega⟩
  map_rel' := fun {u v} h => (by decide +kernel : ∀ s u v, (exterior s).Adj u v →
    (cone s).Adj ⟨u.val,Nat.lt_succ_of_lt u.isLt⟩ ⟨v.val,Nat.lt_succ_of_lt v.isLt⟩) s u v h

def centre (s : Fin 3) : Fin (count s + 1) := ⟨count s,Nat.lt_succ_self _⟩

def collar (s : Fin 3) : FacialComponentBoundary.Collar (exterior s) (coneRotation s) 8 where
  centre := centre s
  read := read s
  read_injective := by
    intro u v eq
    apply Fin.ext
    exact congrArg (fun x : Fin (count s + 1) => x.val) eq
  outside := by intro v eq; have := congrArg Fin.val eq; change v.val = count s at this; omega
  port := port s
  port_injective := by
    intro u v eq
    apply Fin.ext
    exact congrArg (fun x : Fin (count s) => x.val) eq
  edge := (by decide +kernel : ∀ s i, (cone s).Adj (centre s)
    ((read s) (port s i))) s
  turn := by
    intro i j next
    apply Dart.ext
    change coneStep s ((read s) (port s i),centre s) =
      (centre s,(read s) (port s j))
    exact (by decide +kernel : ∀ s i j, i.val + 1 = j.val →
      coneStep s ((read s) (port s i),centre s) =
        (centre s,(read s) (port s j))) s i j next

def initial (s) : (exterior s).Coloring Color :=
  .mk (initialValue s) (fun {u v} h => (by decide +kernel : ∀ s u v, (exterior s).Adj u v →
    initialValue s u ≠ initialValue s v) s u v h)
theorem initial_boundary (s i) : initial s (port s i) = frame 0 i :=
  (by decide +kernel : ∀ s i, initial s (port s i) = frame 0 i) s i

def encode (s) : Vertex (Fin (count s)) 2 → Fin (count s + 5)
  | .inl v => ⟨if v.val < 8 then v.val else v.val + 5,by have := v.isLt; split_ifs <;> omega⟩
  | .inr none => 8
  | .inr (some (i,false)) => ⟨9+2*i.val,by
      have := i.isLt
      have : 8 ≤ count s := (by decide : ∀ s, 8 ≤ count s) s
      omega⟩
  | .inr (some (i,true)) => ⟨10+2*i.val,by
      have := i.isLt
      have : 8 ≤ count s := (by decide : ∀ s, 8 ≤ count s) s
      omega⟩
def decode (s) (v : Fin (count s + 5)) : Vertex (Fin (count s)) 2 :=
  if h : v.val < 8 then .inl ⟨v.val,by
    have : 8 ≤ count s := (by decide : ∀ s, 8 ≤ count s) s
    omega⟩
  else if h' : v.val < 13 then
    if v.val = 8 then .inr none else
    .inr (some (⟨(v.val-9)/2,by omega⟩,decide (v.val % 2 = 0)))
  else .inl ⟨v.val-5,by omega⟩

def iso (s) : FanMixedPairRepair.graph (H := exterior s) (port s) ≃g native s where
  toFun := encode s
  invFun := decode s
  left_inv := (by decide +kernel : ∀ s v, decode s (encode s v) = v) s
  right_inv := (by decide +kernel : ∀ s v, encode s (decode s v) = v) s
  map_rel_iff' := fun {u v} => (by decide +kernel : ∀ s u v,
    (native s).Adj (encode s u) (encode s v) ↔
      (FanMixedPairRepair.graph (H := exterior s) (port s)).Adj u v) s u v

theorem core_degrees : ∀ s, (nativeStars s 8).length = 7 ∧
    ∀ v ∈ ([9,10,11,12] : List (Fin (count s + 5))), (nativeStars s v).length = 5 := by
  decide +kernel

theorem third_minimum_five : ∀ v, 5 ≤ (nativeStars 2 v).length := by decide +kernel

/-- Each actual collar supplies the adaptive theorem's geometric choices. -/
theorem consumer (s : Fin 3) :
    ∃ D : (exterior s).Coloring Color, ∃ h : History (initial s) D,
      h.length ≤ 3 ∧ ∃ F : (native s).Coloring Color,
        ∀ v, F (encode s (.inl v)) = D v := by
  obtain ⟨D,h,len,F,same⟩ := FanMixedPairRepair.repair (collar s)
    (cone_cyclic s) (cone_connected s) (cone_planar s)
    ((by decide +kernel : ∀ s i, (exterior s).Adj (port s i) (port s (i+1))) s)
    (initial s) (initial_boundary s)
  refine ⟨D,h,len,.mk (fun v => F ((iso s).symm v))
    (fun edge => F.valid ((iso s).symm.map_rel_iff.mpr edge)),?_⟩
  intro v
  change F ((iso s).symm ((iso s) (.inl v))) = D v
  rw [(iso s).symm_apply_apply]
  exact same v

end FourColor.FanMixedPairNative
