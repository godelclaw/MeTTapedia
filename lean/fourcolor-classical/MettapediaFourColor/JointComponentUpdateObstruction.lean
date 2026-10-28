import MettapediaFourColor.FacialHoleExchange
import MettapediaFourColor.GraphRotationRows
import MettapediaFourColor.ConfigurationTable
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Current component partitions do not determine their next update

Two spherical triangulations have the same capped three-triangle strip
and the same complete one-hole field on all old vertices. All six current
exterior pair-connectivity relations agree. Switching the same actual
zero/two component gives identical old-vertex fields, but different next
exterior component relations. One exterior edge was subdivided in its two
facial triangles, adding a hidden vertex of degree four.

This refutes update factorization through these current observations. It
does not refute strip repair or a strategy retaining the exterior graph.
The low-degree exteriors are not minimal-counterexample obstructions.
-/

namespace FourColor.JointComponentUpdateObstruction

open Color SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

set_option maxRecDepth 16384

variable {V : Type*} {G : SimpleGraph V}

def Joined (C : G.Coloring Color) (a b : Color) (u v : V) : Prop :=
  ∃ K : (C.bicoloredSubgraph a b).ConnectedComponent,
    u ∈ C.kempeComponentSet a b K ∧ v ∈ C.kempeComponentSet a b K

private def Certified (C : G.Coloring Color) (a b : Color) (root : V)
    (chain : List V) : Prop :=
  chain.IsChain G.Adj ∧
    (∀ x ∈ chain, C x = a ∨ C x = b) ∧
    (∀ x ∈ chain, ∀ y, G.Adj x y → (C y = a ∨ C y = b) → y ∈ chain) ∧
    ((C root = a ∨ C root = b) ↔ root ∈ chain) ∧
    (chain = [] ∨ root ∈ chain)

private instance [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (C : G.Coloring Color) (a b : Color) (root : V) (chain : List V) :
    Decidable (Certified C a b root chain) := by
  unfold Certified; infer_instance

private theorem joined_iff (C : G.Coloring Color) (a b : Color) (root : V)
    (chain : List V) (cert : Certified C a b root chain) (v : V) :
    Joined C a b root v ↔ v ∈ chain := by
  constructor
  · rintro ⟨K,hr,hv⟩
    have mem := cert.2.2.2.1.mp (C.mem_bicoloredSet_of_mem_kempeComponentSet hr)
    exact (C.kempe_component_iff_mem_chain a b K chain
      cert.1 cert.2.1 cert.2.2.1 mem hr v).mp hv
  · intro mem
    have rootmem : root ∈ chain := by
      rcases cert.2.2.2.2 with empty | hit
      · simp only [empty,List.not_mem_nil] at mem
      · exact hit
    have active := cert.2.1 root rootmem
    let K := (C.bicoloredSubgraph a b).connectedComponentMk ⟨root,active⟩
    have hr := C.mem_kempeComponentSet_self active
    exact ⟨K,hr,(C.kempe_component_iff_mem_chain a b K chain
      cert.1 cert.2.1 cert.2.2.1 rootmem hr v).mpr mem⟩

private def readChain (n width : ℕ) [NeZero n] (lengths values : String) (i : ℕ) :
    List (Fin n) :=
  (List.range (ConfigurationTable.entry lengths i)).map fun j =>
    ⟨ConfigurationTable.entry values (width*i+j) % n,Nat.mod_lt _ (NeZero.pos n)⟩

def pair : Fin 6 → Color × Color :=
  ![(c0,c1),(c0,c2),(c0,c3),(c1,c2),(c1,c3),(c2,c3)]

private theorem connected_of_tour {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (walk : List (Fin n)) (ne : walk ≠ []) (chain : walk.IsChain G.Adj)
    (covers : ∀ v, v ∈ walk) : G.Connected := by
  let p := Walk.ofSupport walk ne chain
  have reach (v : Fin n) : G.Reachable (walk.head ne) v := by
    refine ⟨p.takeUntil v ?_⟩
    simpa only [p,Walk.support_ofSupport] using covers v
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

def starsA : Fin 15 → List (Fin 15) :=
  ![
  [1,9,11,8,6],
  [0,6,14,2,9],
  [1,14,3,10,9],
  [2,14,6,4,13,10],
  [3,6,5,13],
  [4,6,12,13],
  [0,8,7,12,5,4,3,14,1],
  [6,8,11,12],
  [0,11,7,6],
  [0,1,2,10,11],
  [2,3,13,12,11,9],
  [0,9,10,12,7,8],
  [5,6,7,11,10,13],
  [3,4,5,12,10],
  [1,6,3,2]]
private theorem symmetricA : ∀ u v, v ∈ starsA u → u ∈ starsA v := by
  decide +kernel
private theorem looplessA : ∀ v, v ∉ starsA v := by decide +kernel
def graphA : SimpleGraph (Fin 15) where
  Adj u v := v ∈ starsA u
  symm := ⟨symmetricA⟩
  loopless := ⟨looplessA⟩
instance : DecidableRel graphA.Adj := by unfold graphA; infer_instance
def rowsA : GraphRotationRows.Rows graphA :=
  ⟨starsA,by decide +kernel,fun _ _ => Iff.rfl⟩
def rotationA := rowsA.rotation (⟨(0,1),by decide +kernel⟩ : graphA.Dart)
theorem cyclicA : rotationA.IsVertexwiseCyclic := rowsA.cyclic _
def faceStepA (p : Fin 15 × Fin 15) := (p.2,rowsA.next p.2 p.1)
theorem triangularA : ExceptionalOverlap.Triangular rotationA := by
  have checked : ∀ u, (starsA u).all (fun v => decide
      (faceStepA (faceStepA (faceStepA (u,v))) = (u,v))) = true := by
    decide +kernel
  intro d
  apply Dart.ext
  change faceStepA (faceStepA (faceStepA d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)
def tourA : List (Fin 15) :=
  [0,1,2,3,4,5,6,7,8,11,9,10,12,13,12,10,9,11,8,7,6,14,6,5,4,3,2,1,0]
theorem connectedA : graphA.Connected :=
  connected_of_tour graphA tourA (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem dartsA : Nat.card graphA.Dart = 78 := by
  rw [rowsA.dart_count]
  decide +kernel
theorem planarA : (SimpleGraphBridge.rotationHypermap rotationA).Planar :=
  (GraphTriangulationEuler.planar_iff_balance rotationA cyclicA connectedA
    (GraphTriangulationEuler.covered connectedA) triangularA).mpr
      (by rw [Nat.card_fin,dartsA])

def partialA : SimpleGraph (Fin 14) := graphA.comap (9 : Fin 15).succAbove
instance : DecidableRel partialA.Adj := by unfold partialA; infer_instance
/-- The finite coordinates describe exactly the actual deleted graph. -/
def deletionA : partialA ≃g FacialHoleExchange.Deleted graphA 9 where
  toEquiv := finSuccAboveEquiv 9
  map_rel_iff' := by rfl

def valuesA : Bool → Fin 15 → Color
  | false => ![c0,c1,c0,c1,c0,c1,c2,c3,c1,c0,c3,c2,c0,c2,c3]
  | true => ![c2,c1,c0,c1,c2,c1,c0,c3,c1,c0,c3,c0,c2,c0,c3]
def fieldA (after : Bool) : partialA.Coloring Color :=
  .mk (fun v => valuesA after ((9 : Fin 15).succAbove v))
    (fun {u v} edge => (by decide +kernel : ∀ t u v, partialA.Adj u v →
      valuesA t ((9 : Fin 15).succAbove u) ≠
        valuesA t ((9 : Fin 15).succAbove v)) after u v edge)

def switchChainA : List (Fin 14) := [0,6,4,12,11,10,0]
private theorem switchCheckedA :
    0 ∈ switchChainA ∧ switchChainA.IsChain partialA.Adj ∧
      (∀ x ∈ switchChainA, fieldA false x=c0 ∨ fieldA false x=c2) ∧
      (∀ x ∈ switchChainA, ∀ y, partialA.Adj x y →
        (fieldA false y=c0 ∨ fieldA false y=c2) → y ∈ switchChainA) := by
  decide +kernel

noncomputable def physicalStepA : Step (fieldA false) (fieldA true) := by
  let K := ((fieldA false).bicoloredSubgraph c0 c2).connectedComponentMk
    ⟨0,Or.inl (by decide +kernel)⟩
  have same : (fieldA false).swapOnKempeComponent c0 c2 K = fieldA true := by
    apply DFunLike.ext
    intro v
    rw [(fieldA false).swap_apply_of_chain c0 c2 K switchChainA
      switchCheckedA.2.1 switchCheckedA.2.2.1 switchCheckedA.2.2.2
      switchCheckedA.1 ((fieldA false).mem_kempeComponentSet_self
        (Or.inl (by decide +kernel))) v]
    exact (by decide +kernel : ∀ v, (if v ∈ switchChainA then
      Equiv.swap c0 c2 (fieldA false v) else fieldA false v) = fieldA true v) v
  exact cast (congrArg (Step (fieldA false)) same)
    (Step.switch (fieldA false) c0 c2 K)

def exteriorVertexA (v : Fin 10) : Fin 14 :=
  ⟨if v.val<9 then v.val else v.val+4,by have := v.isLt; split_ifs <;> omega⟩
def exteriorA : SimpleGraph (Fin 10) := partialA.comap exteriorVertexA
instance : DecidableRel exteriorA.Adj := by unfold exteriorA; infer_instance
def exteriorReadA : exteriorA →g partialA := ⟨exteriorVertexA,fun h => h⟩
def outsideA (after : Bool) : exteriorA.Coloring Color :=
  (fieldA after).comp exteriorReadA
def portA (i : Fin 9) : Fin 10 := ⟨i.val,by have := i.isLt; omega⟩

private def chainLengthsA : String :=
    "NNNNNNAANFABAFAFAABADABAABAAJAJAJJAJAFAFABADDAAAAAAFFAALLLALLALFABAFAFAAAAHAAAHH" ++
    "AFFAFFFAAFAFAFABADDBAAABAABA"
private def chainValuesA : String :=
    "ABCDEFEDCBAIAAAAAAABAIABCDEFEDCBAAAAAACBAIABCDEFEDCAAAAAADCBAIABCDEFEDAAAAAAEDCB" ++
    "AIABCDEFEAAAAAAFEDCBAIABCDEFAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAIABCDEFE" ++
    "DCBAIAAAAAAAGEGAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" ++
    "AAAAAAAEGAGEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAGAGEGAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" ++
    "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACJCAAAAAAAAAAAAAAAAA" ++
    "AAAAAAAAAAAAAAAAAAEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAHAAAA" ++
    "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABGDGFGIGBAAAAAAAAAAAAAAAAAAA" ++
    "AAAAAAAAAADGBGFGIGDAAAAAAAAAAAAAAAAAAAAAAAAAAAAAFGBGDGIGFAAAAAAAAAAGBGDGFGIGAAAA" ++
    "AAAAAAAAAAAAAAAAAAAAAAAAAIGBGDGFGIAAAAAAAAAAAAAAAAAAAAAAAAAAAAABJDJBAAAAAAAAAAAA" ++
    "AAAAAAAAAAAAAAAAAAAAADJBJDAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAFAAAAAAAAAAAAAAAAAAAA" ++
    "AAAAAAAAAAAAAAAAAHIHAAAAAAAAAAAAAAAAIHIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" ++
    "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" ++
    "AAAAAAAAAGHGJGAAAAAAAAAAAAAAHGJGHAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" ++
    "AAAAABCDGFGIGDCBAAAAAAAACBGDGFGIGBCAAAAAAAADCBGFGIGBCDAAAAAAAAAAAAAAAAAAAAAAAAAA" ++
    "AFGBCDCBGIGFAAAAAAAAGBCDCBGFGIGAAAAAAAAAAAAAAAAAAAAAAAAAAAIGBCDCBGFGIAAAAAAAAAGE" ++
    "GAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAEGAGEAA" ++
    "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAGAGEGAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" ++
    "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACJGHGJCAAAAAAAAAAAAAAAAAAAAAAAAAAA" ++
    "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAGHGJCJGAAAAAAAAAAAAHGJCJGHAAAAAAAAAAAA" ++
    "AAAAAAAAAAAAAAAAAAAABAIAAAAAAAAAAAAAAABAIABAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADEFE" ++
    "DAAAAAAAAAAAAAAEDEFEAAAAAAAAAAAAAAFEDEFAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" ++
    "AAAAAAAAAAAIABAIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABJDJBAAAAAAAAAAAAAAAAAAAAAAAAAA" ++
    "AAAAAAADJBJDAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAFAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" ++
    "AAAHIHAAAAAAAAAAAAAAAAIHIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" ++
    "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" ++
    "AAAAAAAAAAAAAAHAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
def componentTourA (after : Bool) (p : Fin 6) (i : Fin 9) : List (Fin 10) :=
  readChain 10 19 chainLengthsA chainValuesA
    ((if after then 54 else 0)+9*p.val+i.val)
private theorem componentCheckedA : ∀ after p i,
    Certified (outsideA after) (pair p).1 (pair p).2
      (portA i) (componentTourA after p i) := by
  decide +kernel

theorem linkedA (after : Bool) (p : Fin 6) (i j : Fin 9) :
    Joined (outsideA after) (pair p).1 (pair p).2 (portA i) (portA j) ↔
      portA j ∈ componentTourA after p i :=
  joined_iff _ _ _ _ _ (componentCheckedA after p i) _

def starsB : Fin 16 → List (Fin 16) :=
  ![
  [1,9,11,8,6],
  [0,6,14,15,2,9],
  [1,15,3,10,9],
  [2,15,14,6,4,13,10],
  [3,6,5,13],
  [4,6,12,13],
  [0,8,7,12,5,4,3,14,1],
  [6,8,11,12],
  [0,11,7,6],
  [0,1,2,10,11],
  [2,3,13,12,11,9],
  [0,9,10,12,7,8],
  [5,6,7,11,10,13],
  [3,4,5,12,10],
  [1,6,3,15],
  [1,14,3,2]]
private theorem symmetricB : ∀ u v, v ∈ starsB u → u ∈ starsB v := by
  decide +kernel
private theorem looplessB : ∀ v, v ∉ starsB v := by decide +kernel
def graphB : SimpleGraph (Fin 16) where
  Adj u v := v ∈ starsB u
  symm := ⟨symmetricB⟩
  loopless := ⟨looplessB⟩
instance : DecidableRel graphB.Adj := by unfold graphB; infer_instance
def rowsB : GraphRotationRows.Rows graphB :=
  ⟨starsB,by decide +kernel,fun _ _ => Iff.rfl⟩
def rotationB := rowsB.rotation (⟨(0,1),by decide +kernel⟩ : graphB.Dart)
theorem cyclicB : rotationB.IsVertexwiseCyclic := rowsB.cyclic _
def faceStepB (p : Fin 16 × Fin 16) := (p.2,rowsB.next p.2 p.1)
theorem triangularB : ExceptionalOverlap.Triangular rotationB := by
  have checked : ∀ u, (starsB u).all (fun v => decide
      (faceStepB (faceStepB (faceStepB (u,v))) = (u,v))) = true := by
    decide +kernel
  intro d
  apply Dart.ext
  change faceStepB (faceStepB (faceStepB d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)
def tourB : List (Fin 16) :=
  [0,1,2,3,4,5,6,7,8,11,9,10,12,13,12,10,9,11,8,7,6,14,15,14,6,5,4,3,2,1,0]
theorem connectedB : graphB.Connected :=
  connected_of_tour graphB tourB (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem dartsB : Nat.card graphB.Dart = 84 := by
  rw [rowsB.dart_count]
  decide +kernel
theorem planarB : (SimpleGraphBridge.rotationHypermap rotationB).Planar :=
  (GraphTriangulationEuler.planar_iff_balance rotationB cyclicB connectedB
    (GraphTriangulationEuler.covered connectedB) triangularB).mpr
      (by rw [Nat.card_fin,dartsB])

def partialB : SimpleGraph (Fin 15) := graphB.comap (9 : Fin 16).succAbove
instance : DecidableRel partialB.Adj := by unfold partialB; infer_instance
/-- The finite coordinates describe exactly the actual deleted graph. -/
def deletionB : partialB ≃g FacialHoleExchange.Deleted graphB 9 where
  toEquiv := finSuccAboveEquiv 9
  map_rel_iff' := by rfl

def valuesB : Bool → Fin 16 → Color
  | false => ![c0,c1,c0,c1,c0,c1,c2,c3,c1,c0,c3,c2,c0,c2,c3,c2]
  | true => ![c2,c1,c0,c1,c2,c1,c0,c3,c1,c0,c3,c0,c2,c0,c3,c2]
def fieldB (after : Bool) : partialB.Coloring Color :=
  .mk (fun v => valuesB after ((9 : Fin 16).succAbove v))
    (fun {u v} edge => (by decide +kernel : ∀ t u v, partialB.Adj u v →
      valuesB t ((9 : Fin 16).succAbove u) ≠
        valuesB t ((9 : Fin 16).succAbove v)) after u v edge)

def switchChainB : List (Fin 15) := [0,6,4,12,11,10,0]
private theorem switchCheckedB :
    0 ∈ switchChainB ∧ switchChainB.IsChain partialB.Adj ∧
      (∀ x ∈ switchChainB, fieldB false x=c0 ∨ fieldB false x=c2) ∧
      (∀ x ∈ switchChainB, ∀ y, partialB.Adj x y →
        (fieldB false y=c0 ∨ fieldB false y=c2) → y ∈ switchChainB) := by
  decide +kernel

noncomputable def physicalStepB : Step (fieldB false) (fieldB true) := by
  let K := ((fieldB false).bicoloredSubgraph c0 c2).connectedComponentMk
    ⟨0,Or.inl (by decide +kernel)⟩
  have same : (fieldB false).swapOnKempeComponent c0 c2 K = fieldB true := by
    apply DFunLike.ext
    intro v
    rw [(fieldB false).swap_apply_of_chain c0 c2 K switchChainB
      switchCheckedB.2.1 switchCheckedB.2.2.1 switchCheckedB.2.2.2
      switchCheckedB.1 ((fieldB false).mem_kempeComponentSet_self
        (Or.inl (by decide +kernel))) v]
    exact (by decide +kernel : ∀ v, (if v ∈ switchChainB then
      Equiv.swap c0 c2 (fieldB false v) else fieldB false v) = fieldB true v) v
  exact cast (congrArg (Step (fieldB false)) same)
    (Step.switch (fieldB false) c0 c2 K)

def exteriorVertexB (v : Fin 11) : Fin 15 :=
  ⟨if v.val<9 then v.val else v.val+4,by have := v.isLt; split_ifs <;> omega⟩
def exteriorB : SimpleGraph (Fin 11) := partialB.comap exteriorVertexB
instance : DecidableRel exteriorB.Adj := by unfold exteriorB; infer_instance
def exteriorReadB : exteriorB →g partialB := ⟨exteriorVertexB,fun h => h⟩
def outsideB (after : Bool) : exteriorB.Coloring Color :=
  (fieldB after).comp exteriorReadB
def portB (i : Fin 9) : Fin 11 := ⟨i.val,by have := i.isLt; omega⟩

private def chainLengthsB : String :=
    "NNNNNNAANFADAFAFAABABABAABAALALALLALAFAFABADDAAAAAAHHAALLLALLALFADAFAFAAAABAAAFF" ++
    "ANNANNNAANAFAFABADDBAAABAABA"
private def chainValuesB : String :=
    "ABCDEFEDCBAIAAAAAAAAABAIABCDEFEDCBAAAAAAAACBAIABCDEFEDCAAAAAAAADCBAIABCDEFEDAAAA" ++
    "AAAAEDCBAIABCDEFEAAAAAAAAFEDCBAIABCDEFAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" ++
    "AAAAAAAAIABCDEFEDCBAIAAAAAAAAAGEGAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACKCAAAAAA" ++
    "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAEGAGEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAGAGEG" ++
    "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" ++
    "AAAAAAAAAAAAAAAAAAAACAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAEAAAAAAAAAAAAAAAAA" ++
    "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAHAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" ++
    "AAAAAAAAAAAAAAAAAAAAAAAAAAAABGDKDGFGIGBAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADGBKBGFGIG" ++
    "DAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAFGBKDKBGIGFAAAAAAAAAAGBKDKBGFGIGAAAAAAAAAAAAAAAA" ++
    "AAAAAAAAAAAAAAAIGBKDKBGFGIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABJDJBAAAAAAAAAAAAAAAAAA" ++
    "AAAAAAAAAAAAAAAAAAADJBJDAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAFAAAAAAAAAAAAAAAAAA" ++
    "AAAAAAAAAAAAAAAAAAAAAAAHIHAAAAAAAAAAAAAAAAAAIHIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" ++
    "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" ++
    "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAGHGJKJGAAAAAAAAAAAAAAHGJKJGHAAAAAAAAAAAAAAAAAAAAA" ++
    "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABCDGFGIGDCBAAAAAAAAAACBGDGFGIGBCAAAAAAAAAADCB" ++
    "GFGIGBCDAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAFGBCDCBGIGFAAAAAAAAAAGBCDCBGFGIGAAAAAAAAA" ++
    "AAAAAAAAAAAAAAAAAAAAAAIGBCDCBGFGIAAAAAAAAAAAGEGAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" ++
    "AAAAACKCAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAEGAGEAAAAAAAAAAAAAAAAAAAAAAAAAAAA" ++
    "AAAAAAAAAGAGEGAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" ++
    "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" ++
    "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAGHGJGAAAAAAAAAAAAAAAAHGJGHAAAAAAAAAAAAAAAA" ++
    "AAAAAAAAAAAAAAAAAAAAAABKDEFEDKBAIAAAAAAAAABAIABKDEFEDKBAAAAAAAAAAAAAAAAAAAAAAAAA" ++
    "AAAADEFEDKBAIABKDAAAAAAAAEDKBAIABKDEFEAAAAAAAAFEDKBAIABKDEFAAAAAAAAAAAAAAAAAAAAA" ++
    "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAIABKDEFEDKBAIAAAAAAAAAAAAAAAAAAAAAAAAAAAAABJDJBAAAA" ++
    "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADJBJDAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAFAAAA" ++
    "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAHIHAAAAAAAAAAAAAAAAAAIHIAAAAAAAAAAAAAAAAAAA" ++
    "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" ++
    "AAAEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAHAAAAAAAAAAAAA" ++
    "AAAAAAAAAAAAAAAAAAAAAAAAAAAA"
def componentTourB (after : Bool) (p : Fin 6) (i : Fin 9) : List (Fin 11) :=
  readChain 11 21 chainLengthsB chainValuesB
    ((if after then 54 else 0)+9*p.val+i.val)
private theorem componentCheckedB : ∀ after p i,
    Certified (outsideB after) (pair p).1 (pair p).2
      (portB i) (componentTourB after p i) := by
  decide +kernel

theorem linkedB (after : Bool) (p : Fin 6) (i j : Fin 9) :
    Joined (outsideB after) (pair p).1 (pair p).2 (portB i) (portB j) ↔
      portB j ∈ componentTourB after p i :=
  joined_iff _ _ _ _ _ (componentCheckedB after p i) _

def core : Fin 5 → Fin 15 := ![9,11,10,12,13]
theorem same_core_stars : ∀ i : Fin 5,
    (starsA (core i)).map Fin.castSucc = starsB (core i).castSucc := by
  decide +kernel

theorem core_profile :
    (∀ i j : Fin 5, graphA.Adj (core i) (core j) ↔
      i≠j ∧ i.val ≤ j.val+2 ∧ j.val ≤ i.val+2) ∧
    (∀ i, (starsA (core i)).length = if i=0 ∨ i=4 then 5 else 6) := by
  decide +kernel

theorem same_old_field : ∀ after, ∀ v : Fin 14,
    fieldA after v = fieldB after v.castSucc := by decide +kernel

def Relations := Fin 6 → Fin 9 → Fin 9 → Prop
def Observation := (Fin 9 → Color) × (Fin 4 → Color) × Relations

def corePortA : Fin 4 → Fin 14 := ![9,10,11,12]
def corePortB : Fin 4 → Fin 15 := ![9,10,11,12]

def observeA (after : Bool) : Observation :=
  (fun i => outsideA after (portA i),
   fun i => fieldA after (corePortA i),
   fun p i j => Joined (outsideA after) (pair p).1 (pair p).2 (portA i) (portA j))
def observeB (after : Bool) : Observation :=
  (fun i => outsideB after (portB i),
   fun i => fieldB after (corePortB i),
   fun p i j => Joined (outsideB after) (pair p).1 (pair p).2 (portB i) (portB j))

theorem same_observation : observeA false = observeB false := by
  apply Prod.ext
  · exact funext ((by decide +kernel : ∀ i,
      outsideA false (portA i) = outsideB false (portB i)))
  · apply Prod.ext
    · exact funext ((by decide +kernel : ∀ i : Fin 4,
        fieldA false (corePortA i) = fieldB false (corePortB i)))
    · funext p i j
      apply propext
      change Joined (outsideA false) (pair p).1 (pair p).2 (portA i) (portA j) ↔
        Joined (outsideB false) (pair p).1 (pair p).2 (portB i) (portB j)
      rw [linkedA,linkedB]
      exact (by decide +kernel : ∀ p i j,
        portA j ∈ componentTourA false p i ↔
          portB j ∈ componentTourB false p i) p i j

theorem different_connection :
    Joined (outsideA true) c0 c3 (portA 2) (portA 6) ∧
      ¬ Joined (outsideB true) c0 c3 (portB 2) (portB 6) := by
  change Joined (outsideA true) (pair 2).1 (pair 2).2 (portA 2) (portA 6) ∧
    ¬ Joined (outsideB true) (pair 2).1 (pair 2).2 (portB 2) (portB 6)
  rw [linkedA,linkedB]
  decide +kernel

theorem different_updated_observation : observeA true ≠ observeB true := by
  intro same
  have equal : Joined (outsideA true) c0 c3 (portA 2) (portA 6) =
      Joined (outsideB true) c0 c3 (portB 2) (portB 6) :=
    congrArg (fun o : Observation => o.2.2 2 2 6) same
  exact different_connection.2 (Eq.mp equal different_connection.1)

/-- Even the full retained core field and all six current component
relations do not give a well-defined update for this fixed physical switch. -/
theorem no_update_function : ¬ ∃ update : Observation → Observation,
    update (observeA false) = observeA true ∧
      update (observeB false) = observeB true := by
  rintro ⟨update,left,right⟩
  exact different_updated_observation (left.symm.trans
    ((congrArg update same_observation).trans right))


/-- The failed update is supplied by actual spherical graphs and actual
whole-component switches, with the same embedded strip and old field. -/
theorem physical_counterexample :
    (SimpleGraphBridge.rotationHypermap rotationA).Planar ∧
    (SimpleGraphBridge.rotationHypermap rotationB).Planar ∧
    (∀ i : Fin 5, (starsA (core i)).map Fin.castSucc = starsB (core i).castSucc) ∧
    (∀ after, ∀ v : Fin 14, fieldA after v = fieldB after v.castSucc) ∧
    Nonempty (Step (fieldA false) (fieldA true)) ∧
    Nonempty (Step (fieldB false) (fieldB true)) ∧
    observeA false = observeB false ∧
    observeA true ≠ observeB true ∧
    ¬ (∃ update : Observation → Observation,
      update (observeA false) = observeA true ∧
        update (observeB false) = observeB true) :=
  ⟨planarA,planarB,same_core_stars,same_old_field,⟨physicalStepA⟩,
    ⟨physicalStepB⟩,same_observation,different_updated_observation,no_update_function⟩

end FourColor.JointComponentUpdateObstruction
