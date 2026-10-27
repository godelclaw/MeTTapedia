import MettapediaFourColor.GraphTriangulationEuler
import MettapediaFourColor.BoundaryCapNearRepair
import Mettapedia.GraphTheory.Kempe.SeparatedChains

/-!
# Releasing the auxiliary diagonal is necessary for a strip cap

Two sixteen-vertex spherical triangulations share the same exterior of the
four-triangle strip. They differ by the diagonal flip used in cap growth.
Each has a complete four-colouring, but no complete field colours both.
Thus a repair which insists on preserving the auxiliary diagonal cannot
finish, regardless of its choice of auxiliary colouring or Kempe history.

Deleting that diagonal permits two certified physical component switches.
The resulting field colours the target and identifies the deleted edge's
endpoints. This is a specific common-exterior repair and an obstruction to
the stronger retained-edge rule, not a universal strip D-repair theorem.
The configuration mathematics is due to Robertson, Sanders, Seymour and
Thomas; the Kempe semantics reuse the Gonthier/Emery development.
-/

namespace FourColor.StripCapReleasedEdge

open Color SimpleGraph
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate
open Mettapedia.GraphTheory.FourColor.SimpleGraphDartRotation

set_option maxRecDepth 10000

/-- `false` is the auxiliary cap; `true` is the target cap. -/
def stars : Bool → Fin 16 → List (Fin 16)
  | false => ![[1,9,10,8,15,14],[0,14,15,8,2,9],[1,8,5,3,11,9],
      [2,5,4,11],[3,5,12,11],[2,8,6,12,4,3],[5,8,7,13,12],[6,8,13],
      [0,10,13,7,6,5,2,1,15],[0,1,2,11,10],[0,9,11,12,13,8],
      [2,3,4,12,10,9],[4,5,6,13,10,11],[6,7,8,10,12],[0,15,1],[0,8,1,14]]
  | true => ![[8,15,14,9,10],[2,9,14,15,8],[1,8,5,3,11,9],
      [2,5,4,11],[3,5,12,11],[2,8,6,12,4,3],[5,8,7,13,12],[6,8,13],
      [0,10,13,7,6,5,2,1,15],[0,14,1,2,11,10],[0,9,11,12,13,8],
      [2,3,4,12,10,9],[4,5,6,13,10,11],[6,7,8,10,12],[0,15,1,9],[0,8,1,14]]

private theorem symmetric : ∀ s u v, v ∈ stars s u → u ∈ stars s v := by
  decide +kernel
private theorem loopless : ∀ s v, v ∉ stars s v := by decide +kernel

def graph (s : Bool) : SimpleGraph (Fin 16) where
  Adj u v := v ∈ stars s u
  symm := ⟨symmetric s⟩
  loopless := ⟨loopless s⟩
instance (s : Bool) : DecidableRel (graph s).Adj := by unfold graph; infer_instance

def rows (s : Bool) : GraphRotationRows.Rows (graph s) :=
  ⟨stars s,by revert s; decide +kernel,fun _ _ => Iff.rfl⟩
def rotation (s : Bool) := (rows s).rotation
  (⟨(0,8),(by decide +kernel : ∀ s, (graph s).Adj 0 8) s⟩ : (graph s).Dart)
theorem cyclic (s : Bool) : (rotation s).IsVertexwiseCyclic := (rows s).cyclic _

def faceStep (s : Bool) (p : Fin 16 × Fin 16) := (p.2,(rows s).next p.2 p.1)
theorem triangular (s : Bool) : ExceptionalOverlap.Triangular (rotation s) := by
  have checked : ∀ s u, (stars s u).all (fun v => decide
      (faceStep s (faceStep s (faceStep s (u,v))) = (u,v))) = true := by decide +kernel
  intro d
  apply Dart.ext
  exact of_decide_eq_true (List.all_eq_true.mp (checked s d.fst) d.snd d.adj)

def tour : List (Fin 16) :=
  [0,8,1,2,3,4,5,6,7,13,10,9,11,12,11,9,10,13,7,6,5,4,3,2,1,14,15,14,1,8,0]

theorem connected (s : Bool) : (graph s).Connected := by
  have ne : tour ≠ [] := by decide +kernel
  have chain : tour.IsChain (graph s).Adj := by
    exact (by decide +kernel : ∀ s, tour.IsChain (graph s).Adj) s
  let p := Walk.ofSupport tour ne chain
  have reach (v : Fin 16) : (graph s).Reachable (tour.head ne) v := by
    refine ⟨p.takeUntil v ?_⟩
    have covers : ∀ v : Fin 16, v ∈ tour := by decide +kernel
    simpa only [p,Walk.support_ofSupport] using covers v
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

theorem planar (s : Bool) : (SimpleGraphBridge.rotationHypermap (rotation s)).Planar := by
  apply (GraphTriangulationEuler.planar_iff_balance (rotation s) (cyclic s)
    (connected s) (GraphTriangulationEuler.covered (connected s)) (triangular s)).mpr
  rw [(rows s).dart_count,Nat.card_fin]
  exact (by decide +kernel : ∀ s, 6 * 16 = (∑ v, (stars s v).length) + 12) s

def ring : List (Fin 16) := [15,14,1,2,3,4,5,6,7,8]

theorem common_exterior : ∀ u v : Fin 16, u ∈ ring → v ∈ ring →
    ((graph false).Adj u v ↔ (graph true).Adj u v) := by decide +kernel

theorem diagonal_flip : ∀ u v : Fin 16,
    ((graph false).Adj u v ∧ ¬ (graph true).Adj u v ↔
      (u=0 ∧ v=1) ∨ (u=1 ∧ v=0)) ∧
    ((graph true).Adj u v ∧ ¬ (graph false).Adj u v ↔
      (u=9 ∧ v=14) ∨ (u=14 ∧ v=9)) := by decide +kernel

set_option synthInstance.maxSize 2048 in
private theorem palette : ∀ a b c d : Color,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (∀ x, x ≠ b → x ≠ c → x ≠ d → x=a) ∧
    (∀ x, x ≠ a → x ≠ c → x ≠ d → x=b) ∧
    (∀ x, x ≠ a → x ≠ b → x ≠ d → x=c) ∧
    (∀ x, x ≠ a → x ≠ b → x ≠ c → x=d) := by decide +kernel

/-- Every auxiliary colouring in this exterior forces the new diagonal
to be monochromatic. The proof uses forced colours and two remaining
cases; it does not enumerate all complete colourings. -/
theorem forced_defect (k : (graph false).Coloring Color) : k 9 = k 14 := by
  by_contra h
  have edge {u v : Fin 16} (huv : (graph false).Adj u v) : k u ≠ k v := k.valid huv
  obtain ⟨f0,f1,f2,f3⟩ := palette (k 0) (k 1) (k 9) (k 14)
    (edge (by decide +kernel)) (edge (by decide +kernel)) (edge (by decide +kernel))
    (edge (by decide +kernel)) (edge (by decide +kernel)) h
  have h15 : k 15 = k 9 := f2 _ (edge (by decide +kernel))
    (edge (by decide +kernel)) (edge (by decide +kernel))
  have h8 : k 8 = k 14 := f3 _ (edge (by decide +kernel)) (edge (by decide +kernel))
    (by simpa only [h15] using edge (u:=8) (v:=15) (by decide +kernel))
  have h2 : k 2 = k 0 := f0 _ (edge (by decide +kernel)) (edge (by decide +kernel))
    (by simpa only [h8] using edge (u:=2) (v:=8) (by decide +kernel))
  have h10 : k 10 = k 1 := f1 _ (edge (by decide +kernel)) (edge (by decide +kernel))
    (by simpa only [h8] using edge (u:=10) (v:=8) (by decide +kernel))
  have h11 : k 11 = k 14 := f3 _
    (by simpa only [h2] using edge (u:=11) (v:=2) (by decide +kernel))
    (by simpa only [h10] using edge (u:=11) (v:=10) (by decide +kernel))
    (edge (by decide +kernel))
  have two (x : Color) (ha : x ≠ k 0) (hd : x ≠ k 14) : x = k 1 ∨ x = k 9 := by
    by_cases hb : x = k 1
    · exact Or.inl hb
    · exact Or.inr (f2 _ ha hb hd)
  have p3 := two (k 3)
    (by simpa only [h2] using edge (u:=3) (v:=2) (by decide +kernel))
    (by simpa only [h11] using edge (u:=3) (v:=11) (by decide +kernel))
  have p5 := two (k 5)
    (by simpa only [h2] using edge (u:=5) (v:=2) (by decide +kernel))
    (by simpa only [h8] using edge (u:=5) (v:=8) (by decide +kernel))
  rcases p3 with h3 | h3
  · have h5 : k 5 = k 9 := by
      rcases p5 with h5 | h5
      · exact False.elim (edge (u:=3) (v:=5) (by decide +kernel) (h3.trans h5.symm))
      · exact h5
    have h4 : k 4 = k 0 := f0 _
      (by simpa only [h3] using edge (u:=4) (v:=3) (by decide +kernel))
      (by simpa only [h5] using edge (u:=4) (v:=5) (by decide +kernel))
      (by simpa only [h11] using edge (u:=4) (v:=11) (by decide +kernel))
    have h12 : k 12 = k 0 := f0 _
      (by simpa only [h10] using edge (u:=12) (v:=10) (by decide +kernel))
      (by simpa only [h5] using edge (u:=12) (v:=5) (by decide +kernel))
      (by simpa only [h11] using edge (u:=12) (v:=11) (by decide +kernel))
    exact edge (u:=4) (v:=12) (by decide +kernel) (h4.trans h12.symm)
  · have h5 : k 5 = k 1 := by
      rcases p5 with h5 | h5
      · exact h5
      · exact False.elim (edge (u:=3) (v:=5) (by decide +kernel) (h3.trans h5.symm))
    have h4 : k 4 = k 0 := f0 _
      (by simpa only [h5] using edge (u:=4) (v:=5) (by decide +kernel))
      (by simpa only [h3] using edge (u:=4) (v:=3) (by decide +kernel))
      (by simpa only [h11] using edge (u:=4) (v:=11) (by decide +kernel))
    have h12 : k 12 = k 9 := f2 _
      (by simpa only [h4] using edge (u:=12) (v:=4) (by decide +kernel))
      (by simpa only [h10] using edge (u:=12) (v:=10) (by decide +kernel))
      (by simpa only [h11] using edge (u:=12) (v:=11) (by decide +kernel))
    have h13 : k 13 = k 0 := f0 _
      (by simpa only [h10] using edge (u:=13) (v:=10) (by decide +kernel))
      (by simpa only [h12] using edge (u:=13) (v:=12) (by decide +kernel))
      (by simpa only [h8] using edge (u:=13) (v:=8) (by decide +kernel))
    have h6 : k 6 = k 14 := f3 _
      (by simpa only [h13] using edge (u:=6) (v:=13) (by decide +kernel))
      (by simpa only [h5] using edge (u:=6) (v:=5) (by decide +kernel))
      (by simpa only [h12] using edge (u:=6) (v:=12) (by decide +kernel))
    exact edge (u:=6) (v:=8) (by decide +kernel) (h6.trans h8.symm)

theorem no_common_field (k : (graph false).Coloring Color) :
    ¬ ∃ l : (graph true).Coloring Color, ∀ v, l v = k v := by
  rintro ⟨l,agree⟩
  exact l.valid (by decide +kernel : (graph true).Adj 9 14)
    ((agree 9).trans ((forced_defect k).trans (agree 14).symm))

def released : SimpleGraph (Fin 16) := (graph false).deleteEdges {s(0,1)}
instance : DecidableRel released.Adj := by unfold released; infer_instance

theorem release_exact : ∀ u v : Fin 16,
    released.Adj u v ↔ (graph true).Adj u v ∧ ¬ ((u=9 ∧ v=14) ∨ (u=14 ∧ v=9)) := by
  decide +kernel

def values : Fin 3 → Fin 16 → Color
  | 0 => ![c0,c2,c0,c1,c0,c2,c0,c2,c1,c1,c2,c3,c1,c3,c1,c3]
  | 1 => ![c2,c2,c0,c1,c0,c2,c0,c2,c1,c1,c0,c3,c1,c3,c1,c3]
  | 2 => ![c2,c2,c1,c0,c1,c2,c1,c2,c0,c0,c1,c3,c0,c3,c1,c3]

theorem released_proper : ∀ s u v, released.Adj u v → values s u ≠ values s v := by
  decide +kernel
def state (s : Fin 3) : released.Coloring Color :=
  .mk (values s) (fun h => released_proper s _ _ h)

def auxiliaryColour : (graph false).Coloring Color := .mk (values 0) (by decide +kernel)
def targetColour : (graph true).Coloring Color := .mk (values 2) (by decide +kernel)

def switchChain : Fin 2 → List (Fin 16) :=
  ![[0,10],[2,3,4,12,6,8,10,9,10,8,6,12,4,3,2]]
def switchRoot : Fin 2 → Fin 16 := ![0,2]
def firstColour : Fin 2 → Color := ![c0,c0]
def secondColour : Fin 2 → Color := ![c2,c1]

theorem switch_checked : ∀ i : Fin 2,
    switchRoot i ∈ switchChain i ∧ (switchChain i).IsChain released.Adj ∧
    (∀ x ∈ switchChain i, state i.castSucc x = firstColour i ∨
      state i.castSucc x = secondColour i) ∧
    (∀ x ∈ switchChain i, ∀ y, released.Adj x y →
      (state i.castSucc y = firstColour i ∨ state i.castSucc y = secondColour i) →
        y ∈ switchChain i) := by decide +kernel

def certificate (i : Fin 2) :
    KempeSeparatedChains.Certificate (state i.castSucc) (firstColour i) (secondColour i) where
  vertices := switchChain i
  root := switchRoot i
  root_mem := (switch_checked i).1
  connected := (switch_checked i).2.1
  active := (switch_checked i).2.2.1
  closed := (switch_checked i).2.2.2

theorem switch_eq (i : Fin 2) : (certificate i).swap = state i.succ := by
  ext x
  rw [KempeSeparatedChains.Certificate.swap_apply]
  exact (by decide +kernel : ∀ i : Fin 2, ∀ x : Fin 16,
    (if x ∈ switchChain i then
      Equiv.swap (firstColour i) (secondColour i) (state i.castSucc x)
      else state i.castSucc x) = state i.succ x) i x

noncomputable def history : History (state 0) (state 2) := by
  have indices : (0 : Fin 2).castSucc = (0 : Fin 3) ∧
      (0 : Fin 2).succ = (1 : Fin 3) ∧ (1 : Fin 2).castSucc = (1 : Fin 3) ∧
      (1 : Fin 2).succ = (2 : Fin 3) := by decide +kernel
  have first := (certificate 0).step
  have second := (certificate 1).step
  rw [switch_eq,indices.1,indices.2.1] at first
  rw [switch_eq,indices.2.2.1,indices.2.2.2] at second
  exact .cons first (.cons second (.refl _))

theorem history_length : history.length = 2 := rfl
theorem preserves_final_field : ∀ v, targetColour v = state 2 v := fun _ => rfl
theorem old_diagonal_released : targetColour 0 = targetColour 1 := rfl

end FourColor.StripCapReleasedEdge
