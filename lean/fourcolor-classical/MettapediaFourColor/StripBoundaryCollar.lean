import MettapediaFourColor.FacialComponentBoundary
import MettapediaFourColor.StripHighPortExample

/-!
# The actual D0099 exterior has an ordered spherical collar

Collapsing the eight-vertex core of the source-preserving sphere gives a
thirty-two-vertex triangular sphere. Its new centre has the eleven source
ports in their original order. Removing that centre leaves exactly the
existing exterior graph. This is a geometric interpretation, not a claim
that colours transfer through the collapse.

Every colouring of the exterior therefore supplies jointly noncrossing
actual component blocks. No selected boundary colour word is assumed.
-/

namespace FourColor.StripBoundaryCollar

open SimpleGraph Color Mettapedia.GraphTheory.FourColor
set_option maxRecDepth 10000

def star : Fin 32 → List (Fin 32) :=
  ![[1,31,10,18,15],[0,15,2,31],[1,15,12,29,3,31],
    [2,29,14,24,4,31],[3,24,5,31],[4,24,21,6,31],
    [5,21,30,7,31],[6,30,11,8,31],[7,11,23,9,31],
    [8,23,10,31],[0,31,9,23,16,17,18],[7,30,27,16,23,8],
    [2,15,25,26,22,29],[18,20,19,26,25],[3,29,22,19,20,24],
    [0,18,25,12,2,1],[10,23,11,27,17],[10,16,27,28,18],
    [0,10,17,28,20,13,25,15],[13,20,14,22,26],[13,18,28,24,14,19],
    [5,24,28,30,6],[12,26,19,14,29],[8,11,16,10,9],
    [3,14,20,28,21,5,4],[12,15,18,13,26],[12,25,13,19,22],
    [11,30,28,17,16],[17,27,30,21,24,20,18],[2,12,22,14,3],
    [6,21,28,27,11,7],[0,1,2,3,4,5,6,7,8,9,10]]

theorem row_nodup : ∀ v, (star v).Nodup := by decide +kernel
theorem row_symm : ∀ u v, v ∈ star u → u ∈ star v := by decide +kernel
theorem row_loopless : ∀ v, v ∉ star v := by decide +kernel

def sphere : SimpleGraph (Fin 32) where
  Adj u v := v ∈ star u
  symm := ⟨row_symm⟩
  loopless := ⟨row_loopless⟩
instance : DecidableRel sphere.Adj := by unfold sphere; infer_instance

def rows : GraphRotationRows.Rows sphere := ⟨star,row_nodup,fun _ _ => Iff.rfl⟩
def rotation := rows.rotation (⟨(0,1),by decide +kernel⟩ : sphere.Dart)
theorem cyclic : rotation.IsVertexwiseCyclic := rows.cyclic _
def faceStep (p : Fin 32 × Fin 32) := (p.2,rows.next p.2 p.1)

theorem face_check : ∀ u, (star u).all (fun v => decide
    (faceStep (faceStep (faceStep (u,v))) = (u,v))) = true := by decide +kernel

theorem triangular : ExceptionalOverlap.Triangular rotation := by
  intro d
  apply Dart.ext
  change faceStep (faceStep (faceStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (face_check d.fst) d.snd d.adj)

def tour : List (Fin 32) :=
  [0,1,15,18,10,31,2,12,25,13,20,28,17,16,23,8,7,6,5,4,3,29,22,
    26,19,14,24,21,30,27,11,27,30,21,24,14,19,26,22,29,3,4,5,6,7,8,
    9,8,23,16,17,28,20,13,25,12,2,31,10,18,15,1,0]
theorem tour_chain : tour.IsChain sphere.Adj := by decide +kernel
theorem tour_covers : ∀ v : Fin 32, v ∈ tour := by decide +kernel

theorem connected : sphere.Connected := by
  let p := Walk.ofSupport tour (by decide +kernel) tour_chain
  have reach (v : Fin 32) : sphere.Reachable (tour.head (by decide +kernel)) v := by
    refine ⟨p.takeUntil v ?_⟩
    simpa only [p,Walk.support_ofSupport] using tour_covers v
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

theorem dart_count : Nat.card sphere.Dart = 180 := by rw [rows.dart_count]; decide +kernel
theorem planar : (SimpleGraphBridge.rotationHypermap rotation).Planar :=
  (GraphTriangulationEuler.planar_iff_balance rotation cyclic connected
    (GraphTriangulationEuler.covered connected) triangular).mpr
      (by rw [Nat.card_fin,dart_count])

def collapse (v : Fin 39) : Fin 32 := if h : v.val < 31 then ⟨v.val,by omega⟩ else 31

/-- Every original edge survives unless its endpoints are both in the
collapsed core. -/
theorem collapsed_edges : ∀ u v, StripHighPortExample.ambient.Adj u v →
    collapse u = collapse v ∨ sphere.Adj (collapse u) (collapse v) := by decide +kernel

def coreNeighbour : Fin 11 → Fin 39 := ![38,38,36,33,34,34,31,31,32,35,37]

def edgeSource (u v : Fin 32) : Fin 39 :=
  if h : u.val < 31 then ⟨u.val,by omega⟩
  else if h : v.val < 11 then coreNeighbour ⟨v.val,h⟩ else 31

/-- Conversely every new edge has specified original endpoints. No search
over possible preimages is needed by the checker. -/
theorem edges_realized : ∀ u v, sphere.Adj u v →
    collapse (edgeSource u v) = u ∧ collapse (edgeSource v u) = v ∧
      StripHighPortExample.ambient.Adj (edgeSource u v) (edgeSource v u) := by decide +kernel

def includeExterior (v : Fin 31) : Fin 32 := ⟨v.val,by omega⟩
theorem exterior_adj : ∀ u v, StripHighPortExample.exterior.Adj u v ↔
    sphere.Adj (includeExterior u) (includeExterior v) := by decide +kernel

def exteriorHom : StripHighPortExample.exterior →g sphere where
  toFun := includeExterior
  map_rel' := fun h => (exterior_adj _ _).mp h

theorem exterior_injective : Function.Injective exteriorHom := by
  intro u v same
  apply Fin.ext
  exact congrArg (fun w : Fin 32 => w.val) same

theorem exterior_outside (v : Fin 31) : exteriorHom v ≠ (31 : Fin 32) := by
  intro same
  have := congrArg Fin.val same
  change v.val = 31 at this
  omega

def collar : FacialComponentBoundary.Collar StripHighPortExample.exterior rotation 11 where
  centre := 31
  read := exteriorHom
  read_injective := exterior_injective
  outside := exterior_outside
  port := StripHighPortExample.port
  port_injective := by decide +kernel
  edge := by decide +kernel
  turn := by
    intro i j next
    apply Dart.ext
    change faceStep (includeExterior (StripHighPortExample.port i),31) =
      (31,includeExterior (StripHighPortExample.port j))
    exact (by decide +kernel : ∀ i j : Fin 11, i.val + 1 = j.val →
      faceStep (includeExterior (StripHighPortExample.port i),31) =
        (31,includeExterior (StripHighPortExample.port j))) i j next

variable {α : Type*}

/-- All actual same-pair blocks are noncrossing, for every exterior colouring. -/
theorem same_pair (C : StripHighPortExample.exterior.Coloring α) (a b : α)
    (K L : (C.bicoloredSubgraph a b).ConnectedComponent) (different : K ≠ L)
    (u x v y : Fin 11) (ux : u < x) (xv : x < v) (vy : v < y)
    (mu : StripHighPortExample.port u ∈ C.kempeComponentSet a b K)
    (mv : StripHighPortExample.port v ∈ C.kempeComponentSet a b K)
    (mx : StripHighPortExample.port x ∈ C.kempeComponentSet a b L) :
    StripHighPortExample.port y ∉ C.kempeComponentSet a b L :=
  collar.same_pair cyclic connected planar C a b K L different u x v y ux xv vy mu mv mx

/-- Complementary pair blocks obey their joint constraint in the same map
and colouring, not just separate noncrossing tests for each pair. -/
theorem complementary (C : StripHighPortExample.exterior.Coloring α) (a b c d : α)
    (apart : ∀ e, (e = a ∨ e = b) → (e = c ∨ e = d) → False)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    (L : (C.bicoloredSubgraph c d).ConnectedComponent)
    (u x v y : Fin 11) (ux : u < x) (xv : x < v) (vy : v < y)
    (mu : StripHighPortExample.port u ∈ C.kempeComponentSet a b K)
    (mv : StripHighPortExample.port v ∈ C.kempeComponentSet a b K)
    (mx : StripHighPortExample.port x ∈ C.kempeComponentSet c d L) :
    StripHighPortExample.port y ∉ C.kempeComponentSet c d L :=
  collar.complementary cyclic connected planar C a b c d apart K L u x v y
    ux xv vy mu mv mx

end FourColor.StripBoundaryCollar
