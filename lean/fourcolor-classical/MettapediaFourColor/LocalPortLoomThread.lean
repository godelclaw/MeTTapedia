import MettapediaFourColor.LocalPortLoomCell

/-!
# Collapsing any number of six-site segments
-/
namespace FourColor.Augment.Local.Port.Vertex.Loom
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

/-- Read the pairs from left to right, ending at Y. -/
def Thread (P : Duo Ink) : ∀ {n : ℕ}, Duo Ink → Duo Ink → (Fin n → Cell Ink) → Prop
  | 0, X, Y, _ => Join P X Y
  | n+1, X, Y, t => Segment P X (t 0) ∧ Thread P (n := n) (t 0).2.2 Y (fun i => t i.succ)

variable {a b c d s : Ink} {P X Y : Duo Ink} {T : Cell Ink} {n : ℕ}
  {t : Fin n → Cell Ink}

theorem Thread.copy (inner : ∀ i, Segment P X (t i)) (equal : ∀ i, (t i).2.2 = X)
    (last : Join P X Y) : Thread P X Y t := by
  induction n with
  | zero => exact last
  | succ n ih =>
    refine ⟨inner 0, ?_⟩
    rw [equal 0]
    exact ih (fun i => inner i.succ) (fun i => equal i.succ)

theorem Base.thread (h : Base a b c d) (equal : ∀ i, t i = block a b c) :
    Thread (d, d) (b, c) (a, b) t :=
  .copy (fun i => by rw [equal i]; exact h.segment.1)
    (fun i => by rw [equal i]; rfl) h.segment.2

theorem Base.shorten (h : Base a b c d) (nz : s ≠ 0)
    (r : Along s (d, d) P) (x : Along s (b, c) X)
    (u : ∀ i, Across s (block a b c) (t i)) (o : On P X)
    (walk : Thread P X Y t) : Join P X Y := by
  induction n with
  | zero => exact walk
  | succ n ih =>
    obtain ⟨first, rest⟩ := walk
    rw [← h.six nz r x (u 0) o first] at rest
    exact ih (fun i => u i.succ) rest

private theorem fourth {a b c d f : Ink} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (bf : b ≠ f) (cf : c ≠ f) (fd : f ≠ d) :
    f = a :=
  (show ∀ a b c d f : Ink, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      b ≠ f → c ≠ f → f ≠ d → f = a by decide +kernel) _ _ _ _ _ ab ac ad bc bd cd bf cf fd

theorem Base.step (h : Base a b c d) (e : Join (d, d) (b, c) X) : X = (a, b) := by
  have x : X.1 = a := fourth h.ab h.ac h.ad h.bc h.bd h.cd e.1 e.2.1 e.2.2.2.1
  refine Prod.ext x ?_
  exact fourth h.bc h.ab.symm h.bd h.ac.symm h.cd h.ad e.2.2.1
    (by rw [← x]; exact e.2.2.2.2.2) e.2.2.2.2.1

theorem Base.rotate (h : Base a b c d) : Base c a b d :=
  ⟨h.ac.symm, h.bc.symm, h.ab, h.cd, h.ad, h.bd⟩

theorem Base.forced (h : Base a b c d) (e : Segment (d, d) (b, c) T) :
    T = block a b c := by
  obtain ⟨f, g, j⟩ := e
  have x := h.step f
  rw [x] at g
  have y := h.rotate.step g
  rw [y] at j
  have z := h.rotate.rotate.step j
  exact Prod.ext x (Prod.ext y z)

theorem Base.expand (h : Base a b c d) (walk : Thread (d, d) (b, c) (a, b) t) :
    ∀ i, t i = block a b c := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    obtain ⟨e, r⟩ := walk
    have eq := h.forced e
    rw [eq] at r
    intro i
    refine Fin.cases eq (fun j => ?_) i
    exact ih (t := fun k => t k.succ) r j

end
end FourColor.Augment.Local.Port.Vertex.Loom
