import MettapediaFourColor.LocalPortSpinObserve
import MettapediaFourColor.LocalPortSwirlTemplate

/-!
# The tube and the longer obstructed cap share the same active collar
-/
namespace FourColor.Augment.Local.Port.Vertex.Spin
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Cube Loom

open Port.Dual
open Binary.Restore
namespace Mix
open Tally.Triad
variable {n : ℕ} {H : SimpleGraph (Point n)} {p q : Point n → Ink}

namespace Fork
open Swirl (Pt Time)
open Tally.Triad.Strand
variable {u v : Point n}

def embed (x : Base) : Pt := ⟨x.val,by omega⟩

def project : Point n → Pt
  | some (.inl i) => embed i
  | _ => 91

def shade (t : Time) : Point n → Ink := names (Swirl.tick t) ∘ before (Swirl.tick t)

theorem project_zero (i : Point n) : project i = 0 ↔ i = foot 0 := by
  rcases i with _|i
  · simp [project,foot]
  rcases i with i|i
  · constructor
    · intro h
      have q : i = 0 := Fin.ext (congrArg (fun x : Pt => x.val) h)
      rw [q]; rfl
    · intro h
      have q : i = 0 := Sum.inl.inj (Option.some.inj h)
      rw [q]; rfl
  simp [project,foot]

theorem remote_seam (k : Fin (n + 1)) (v : Seam) : 30 < (project (seam k v)).val := by
  induction k using Fin.cases with
  | zero => rw [seam_zero]; change 30 < 76 + v.val; omega
  | succ j => rw [seam_next]; exact (by decide : 30 < (91 : Pt).val)

theorem remote_window (j : Fin n) (i : Band) : 30 < (project (Spin.window j i)).val := by
  rcases split_band i with ⟨u,rfl⟩|⟨u,rfl⟩
  · rw [at_start]; exact remote_seam _ _
  rw [at_later]
  exact (by decide : 30 < (91 : Pt).val)

theorem colouring : ∀ i : Fin 46, ∀ t : Fin 3,
    shiftDown ⟨t.val,by omega⟩ (face ⟨t.val,by omega⟩ ⟨i.val,by omega⟩) =
    Swirl.word ⟨t.val,by omega⟩ ⟨i.val,by omega⟩ := by decide +kernel

theorem read (i : Base) (hi : i.val ≤ 45) :
    Swirl.Fork.Reads (project (n := n)) shade (foot i) := by
  intro t ht
  change shiftDown (Swirl.tick t) (face (Swirl.tick t) i) = _
  have kt : Swirl.tick t = ⟨t.val,by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  rw [kt]
  exact colouring ⟨i.val,by omega⟩ ⟨t.val,by omega⟩

set_option maxRecDepth 8192 in
theorem head_check : (core ++ chosen).all (fun e => decide (
    e.1.val ≤ 30 ∨ e.2.val ≤ 30 →
    e.1.val ≤ 45 ∧ e.2.val ≤ 45 ∧ e.1 ≠ e.2 ∧
    (wire Swirl.core (embed e.1) (embed e.2) ∨ wire Swirl.chosen (embed e.1) (embed e.2))))
      = true := by decide +kernel

end Fork
end Mix

end
end FourColor.Augment.Local.Port.Vertex.Spin
