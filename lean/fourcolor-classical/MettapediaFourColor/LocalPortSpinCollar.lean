import MettapediaFourColor.LocalPortSpinContact

/-!
# The patch is present at the head of every repeated tube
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

def Head (u v : Point n) := (project u).val ≤ 30 ∨ (project v).val ≤ 30

def Copies (u v : Point n) := Swirl.source.Adj (project u) (project v) ∧
  Swirl.Fork.Reads project shade u ∧ Swirl.Fork.Reads project shade v

theorem Copies.turn (h : Copies u v) : Copies v u := ⟨h.1.symm,h.2.2,h.2.1⟩

theorem copy_link (h : link n chosen u v) (near : Head u v) : Copies u v := by
  rcases h with ⟨⟨i,j⟩,m,rfl,rfl⟩|⟨k,b,_,rfl,rfl⟩|⟨k,rfl,rfl⟩
  · have check := of_decide_eq_true (List.all_eq_true.mp head_check (i,j) m)
    have bound : i.val ≤ 30 ∨ j.val ≤ 30 := near
    obtain ⟨hi,hj,ne,y⟩ := check bound
    exact ⟨⟨fun e => ne (Fin.ext (congrArg (fun x : Pt => x.val) e)),y.imp id Or.inl⟩,
      read i hi,read j hj⟩
  · exact (near.elim (remote_window k b.1).not_ge (remote_window k b.2).not_ge).elim
  exact (near.elim (remote_seam _ k).not_ge
    (by decide : ¬ (91 : Pt).val ≤ 30)).elim

theorem copy_spoke (i : Fin 5) : Copies (foot (n := n) 0) (foot (lip i)) :=
  ⟨Swirl.circle.center i,read 0 (by decide),read (lip i) (by simp [lip]; omega)⟩

theorem fit (n : ℕ) : Swirl.Fork.Fits (source n) (foot 0) project shade := by
  refine ⟨project_zero,?_,?_⟩
  · intro u v e a
    rcases e with ⟨_,h|h⟩|⟨rfl,i,rfl⟩|⟨rfl,i,rfl⟩
    · exact copy_link h a
    · exact (copy_link h (Or.symm a)).turn
    · exact copy_spoke _
    exact (copy_spoke _).turn
  rw [hole_eq]
  exact fun _ _ e q => proper limits _ e ((names (Swirl.tick 1)).injective q)

end Fork
end Mix

end
end FourColor.Augment.Local.Port.Vertex.Spin
