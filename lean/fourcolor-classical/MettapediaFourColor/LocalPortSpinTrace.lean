import MettapediaFourColor.LocalPortSpinSurface

/-!
# Portable witnesses of connectivity on a subgraph
-/
namespace FourColor.Augment.Local.Port.Vertex.Spin
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Cube Loom

variable {U V : Type} {E : Edges U} {p : U → Ink} {s : Ink} {i j : U}

/-- Both orientations of an edge may be used. -/
def wire (E : Edges U) (x y : U) : Prop :=
  (x,y) ∈ E ∨ (y,x) ∈ E

instance [DecidableEq U] (e : Edges U) (x y : U) : Decidable (wire e x y) := by
  unfold wire
  infer_instance

def line (E : Edges U) (p : U → Ink) (s : Ink) (i j : U) :=
  wire E i j ∧ p i + p j = s

instance [DecidableEq U] (E : Edges U) (p : U → Ink) (s : Ink) (i j : U) :
    Decidable (line E p s i j) := by
  unfold line
  infer_instance

def Trail (E : Edges U) (p : U → Ink) (s : Ink) (i : U) : List U → U → Prop
  | [], j => i = j
  | x :: r, j => line E p s i x ∧ Trail E p s x r j

instance [DecidableEq U] (E : Edges U) (p : U → Ink) (s : Ink) (i : U)
    (r : List U) (j : U) : Decidable (Trail E p s i r j) := by
  induction r generalizing i with
  | nil => rw [Trail]; infer_instance
  | cons x r h =>
    rw [Trail]
    exact @instDecidableAnd _ _ (by infer_instance) (h x)

def Draw (H : SimpleGraph V) (q : V → Ink) (φ : U → V) (E : Edges U) (p : U → Ink) :=
  (q ∘ φ = p) ∧ ∀ x y, wire E x y → H.Adj (φ x) (φ y)

variable {H : SimpleGraph V} {q : V → Ink} {φ : U → V}

theorem Draw.step (v : Draw H q φ E p) (e : line E p s i j) :
    (Vertex.chains H q s).Adj (φ i) (φ j) :=
  ⟨v.2 _ _ e.1,by simpa only [← v.1, Function.comp_apply] using e.2⟩

theorem Draw.trail {r : List U} (v : Draw H q φ E p) (e : Trail E p s i r j) :
    (Vertex.chains H q s).Reachable (φ i) (φ j) := by
  induction r generalizing i with
  | nil =>
    rw [Trail] at e
    rw [e]
  | cons x r ih =>
    rw [Trail] at e
    exact (v.step e.1).reachable.trans (ih e.2)

/-- A list of extra sites, each connected to some earlier site. -/
def Grow (E : Edges U) (p : U → Ink) (s : Ink) (r : List U) : List (U × U) → Prop
  | [] => True
  | e :: l => e.1 ∈ r ∧ line E p s e.1 e.2 ∧ Grow E p s (e.2 :: r) l

instance [DecidableEq U] (E : Edges U) (p : U → Ink) (s : Ink) (r : List U)
    (l : List (U × U)) : Decidable (Grow E p s r l) := by
  induction l generalizing r with
  | nil => rw [Grow]; infer_instance
  | cons e l h =>
    rw [Grow]
    let _ := h (e.2 :: r)
    infer_instance

theorem Draw.grow {r : List U} {l : List (U × U)} {x : V} (v : Draw H q φ E p)
    (e : Grow E p s r l)
    (t : ∀ i ∈ r, (Vertex.chains H q s).Reachable x (φ i))
    (h : i ∈ r ∨ i ∈ l.map Prod.snd) :
    (Vertex.chains H q s).Reachable x (φ i) := by
  induction l generalizing r with
  | nil => exact t _ (by simpa using h)
  | cons a l ih =>
    rw [Grow] at e
    refine ih e.2.2 ?_ ?_
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|b
      · exact (t _ e.1).trans (v.step e.2.1).reachable
      · exact t _ b
    · simp only [List.mem_cons,List.map_cons] at h ⊢
      exact or_assoc.mpr (or_left_comm.mp h)

end
end FourColor.Augment.Local.Port.Vertex.Spin
