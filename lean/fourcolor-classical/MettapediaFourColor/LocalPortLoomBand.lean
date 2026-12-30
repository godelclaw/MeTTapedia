import MettapediaFourColor.LocalPortLoomThread

/-!
# The edges of a strip
-/
namespace FourColor.Augment.Local.Port.Vertex.Loom
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V W I : Type}

def read (p : V → Ink) (x : Duo V) : Duo Ink := (p x.1, p x.2)
def six (p : V → Ink) (x : Cell V) : Cell Ink :=
  (read p x.1, read p x.2.1, read p x.2.2)

abbrev Edges (V : Type) := List (V × V)
def Sat (E : Edges V) (p : V → Ink) : Prop :=
  ∀ e ∈ E, p e.1 ≠ p e.2

instance (E : Edges V) (p : V → Ink) : Decidable (Sat E p) := by
  unfold Sat
  infer_instance

variable {E F : Edges V} {p : V → Ink}

theorem append : Sat (E ++ F) p ↔ Sat E p ∧ Sat F p := by
  simp only [Sat, List.mem_append, or_imp, forall_and]

def links (P X Y : Duo V) : Edges V :=
  [(X.1,Y.1), (X.2,Y.1), (X.2,Y.2), (Y.1,P.1), (Y.2,P.2), (Y.1,Y.2)]

theorem links_iff (P X Y : Duo V) :
    Sat (links P X Y) p ↔ Join (read p P) (read p X) (read p Y) := by
  simp [Sat, links, Join, On, read]

def band (P : Duo V) : ∀ {n : ℕ}, Duo V → Duo V → (Fin n → Cell V) → Edges V
  | 0, X, Y, _ => links P X Y
  | n+1, X, Y, t => links P X (t 0).1 ++ (links P (t 0).1 (t 0).2.1 ++
      (links P (t 0).2.1 (t 0).2.2 ++
        band P (n := n) (t 0).2.2 Y (fun i => t i.succ)))

theorem band_iff {n : ℕ} (P X Y : Duo V) (t : Fin n → Cell V) :
    Sat (band P X Y t) p ↔
      Thread (read p P) (read p X) (read p Y) (six p ∘ t) := by
  induction n generalizing X with
  | zero => exact links_iff P X Y
  | succ n ih =>
    rw [band, append, append, append, links_iff, links_iff, links_iff, ih, Thread]
    simp only [Segment, Function.comp_def, six, and_assoc]

/-- End data. The pole sites can be shared across strips. -/
structure Rail (V : Type) where
  poles : Duo V
  start : Duo V
  stop : Duo V

def Rail.map (K : Rail V) (f : V → W) : Rail W :=
  ⟨Prod.map f f K.poles, Prod.map f f K.start, Prod.map f f K.stop⟩

def Rail.Flat (K : Rail V) (p : V → Ink) : Prop :=
  p K.poles.1 = p K.poles.2 ∧ p K.start.1 = p K.stop.2 ∧
  Base (p K.stop.1) (p K.start.1) (p K.start.2) (p K.poles.1)

def Rail.stripe (K : Rail V) (p : V → Ink) :=
  block (p K.stop.1) (p K.start.1) (p K.start.2)

def Rail.cross (K : Rail V) (p : V → Ink) :=
  Join (read p K.poles) (read p K.start) (read p K.stop)

def Rail.holds (K : Rail V) (p : V → Ink) :=
  On (read p K.poles) (read p K.start)

variable {K : Rail V} {n : ℕ} {t : Fin n → Cell Ink}

theorem Rail.Flat.strung (h : K.Flat p) (e : ∀ i, t i = K.stripe p) :
    Thread (read p K.poles) (read p K.start) (read p K.stop) t := by
  simp only [read, ← h.1, ← h.2.1]
  exact h.2.2.thread e

theorem Rail.Flat.unique (h : K.Flat p)
    (w : Thread (read p K.poles) (read p K.start) (read p K.stop) t) :
    ∀ i, t i = K.stripe p := by
  simp only [read, ← h.1, ← h.2.1] at w
  exact h.2.2.expand w

theorem Rail.Flat.shorten {s : Ink} {q : V → Ink} (h : K.Flat p) (nz : s ≠ 0)
    (old : ∀ v, Shift s (p v) (q v))
    (fresh : ∀ i, Across s (K.stripe p) (t i)) (o : K.holds q)
    (w : Thread (read q K.poles) (read q K.start) (read q K.stop) t) : K.cross q := by
  apply h.2.2.shorten nz _ ⟨old _, old _⟩ fresh o w
  exact ⟨old _, by change Shift s (p K.poles.1) (q K.poles.2); rw [h.1]; exact old _⟩

end
end FourColor.Augment.Local.Port.Vertex.Loom
