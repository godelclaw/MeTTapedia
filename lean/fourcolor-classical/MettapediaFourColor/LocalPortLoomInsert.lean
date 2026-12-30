import MettapediaFourColor.LocalPortLoomEdge

/-!
# Repeated six-site blocks with a variable first join
-/
namespace FourColor.Augment.Local.Port.Vertex.Loom
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {U : Type} {P X Y : Duo U} {m : ℕ} {t : Fin m → Cell U}

theorem anchors (P X Y : Duo U) (t : Fin m → Cell U) (j : Fin m) :
    ((t j).1.1, P.1) ∈ band P X Y t ∧ ((t j).2.1.1, P.1) ∈ band P X Y t := by
  induction m generalizing X with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    cases j using Fin.cases with
    | zero =>
      rw [band]
      exact ⟨List.mem_append_left _ (by simp [links]),
        List.mem_append_right _ (List.mem_append_left _ (by simp [links]))⟩
    | succ i =>
      obtain ⟨a,b⟩ := ih (X := (t 0).2.2) (fun k => t k.succ) i
      rw [band]
      exact ⟨List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ a)),
        List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ b))⟩

def Repeats (P X Y : Duo Ink) (a : Cell Ink) :=
  Join P X Y ∧ Segment P X a ∧ Join P a.2.2 Y ∧ Segment P a.2.2 a

instance (P X Y : Duo Ink) (a : Cell Ink) : Decidable (Repeats P X Y a) := by
  unfold Repeats Segment Join On
  infer_instance

theorem Repeats.strung {P X Y : Duo Ink} {a : Cell Ink} {t : Fin m → Cell Ink}
    (h : Repeats P X Y a) (one : ∀ i, t i = a) : Thread P X Y t := by
  cases m with
  | zero => exact h.1
  | succ n =>
    rw [Thread, one 0]
    exact ⟨h.2.1,Thread.copy (fun i => by rw [one]; exact h.2.2.2)
      (fun i => by rw [one]) h.2.2.1⟩

namespace Hexagon

def pick (i : Bool) : Fin 6 := if i then 2 else 0
def middle : V → Colour :=
  ![0,3,2,1,3,3,1,0,1,0,3,2,1,2,1,2,0,2,1,3,0]
def finalRow : V → Colour :=
  ![0,3,2,1,3,2,1,0,1,0,3,2,1,3,1,2,0,2,1,3,0]
def fresh (i : Bool) : Fin 6 → Colour :=
  if i then ![0,2,3,0,2,1] else ![3,0,2,1,0,2]
def panel (i : Bool) : Cell Ink :=
  let v := letter ∘ fresh i
  ((v 0,v 1),(v 2,v 3),(v 4,v 5))

def fill (n : Bool → ℕ) (u : V → Colour) : W n → Ink
  | .inl v => letter (u v)
  | .inr ⟨i,_,k⟩ => letter (fresh i k)

def Works (u : V → Colour) (i : Bool) :=
  let K := support.rail i
  Repeats (read (letter ∘ u) K.poles) (read (letter ∘ u) K.start)
    (read (letter ∘ u) K.stop) (panel i)

instance (u : V → Colour) (i : Bool) : Decidable (Works u i) := by
  unfold Works
  infer_instance

theorem both : ∀ i, Works middle i ∧ Works finalRow i := by decide +kernel

variable (n : Bool → ℕ)

theorem fits {u : V → Colour} (a : ∀ i, Works u i) :
    ∀ i, Sat (support.longEdges n i) (fill n u) := by
  intro i
  unfold Frame.longEdges
  apply (band_iff _ _ _ _).mpr
  exact Repeats.strung (a i) fun _ => rfl

theorem finished : Vertex.Proper (whole n) (fill n finalRow) := by
  have f : support.Wide n (fill n finalRow) := Frame.wide.mpr ⟨?_,fits n (fun i => (both i).2)⟩
  · have g : fill n finalRow (left n) ≠ fill n finalRow (right n) :=
      show letter 3 ≠ letter 1 by decide
    rintro i j (e|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact f.proper e
    · exact g
    · exact g.symm
  · rintro e mem
    obtain ⟨v,h,rfl⟩ := List.mem_map.mp mem
    exact (show Sat body (letter ∘ finalRow) by decide +kernel) _ h

theorem ready : Vertex.Proper (opened n) (fill n middle) := by
  have check : ∀ e ∈ body, e.1 ≠ 4 → e.2 ≠ 4 → letter (middle e.1) ≠ letter (middle e.2) :=
    by decide +kernel
  have valid (u v : W n) (x : u ≠ left n) (y : v ≠ left n)
      (a : edgeSet (support.core.map (Prod.map Sum.inl Sum.inl)) (support.longEdges n) u v) :
      fill n middle u ≠ fill n middle v := by
    rcases a with e|⟨i,e⟩
    · obtain ⟨⟨r,s⟩,h,b⟩ := List.mem_map.mp e
      change ((Sum.inl r, Sum.inl s) : W n × W n) = (u,v) at b
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj b
      exact check _ h (fun a => x (congrArg Sum.inl a)) (fun a => y (congrArg Sum.inl a))
    · exact fits n (fun j => (both j).1) i _ e
  intro u v e
  rcases (interior n e).2 with a|a
  · exact valid _ _ e.1 e.2.1 a
  · exact (valid _ _ e.2.1 e.1 a).symm

theorem peg (i : Bool) (j : Fin (n i)) :
    (opened n).Adj (.inr ⟨i,j,pick i⟩) (.inl 6) := by
  refine ⟨(by intro h; cases h), fun h => (show (6 : V) ≠ 4 by decide) (Sum.inl.inj h),
    sub n ⟨(by intro h; cases h),.inl (.inr ⟨i,?_⟩)⟩⟩
  have a := anchors ((support.rail i).map Sum.inl).poles ((support.rail i).map Sum.inl).start
    ((support.rail i).map Sum.inl).stop (cell (V := V) n i) j
  cases i
  · exact a.1
  · exact a.2

end Hexagon

end
end FourColor.Augment.Local.Port.Vertex.Loom
