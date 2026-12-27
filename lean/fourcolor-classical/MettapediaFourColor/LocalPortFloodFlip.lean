import MettapediaFourColor.LocalPortReverse
import MettapediaFourColor.LocalPortFloodStartSolo

/-!
# Reflecting any wheel test across its first petal
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {n k : ℕ} [NeZero k] {L : Layout n k} {A B : Set (Fin k)}

variable {M : Layout n k}

def Mirror (L M : Layout n k) :=
  ∀ i j, L.Joined i j → M.Joined (-i) (1 - j)

def Flip (L : Layout n k) :=
  ∀ i j, L.Joined i j → L.Joined (-i) (1 - j)

theorem flip_disk {z : Fin k → W} (dv : Divides H z) :
    Divides H (fun x => z (1 - x)) := by
  simpa only [sub_eq_add_neg,add_comm (1 : Fin k)] using
    (PlanarCuts.reverse_divides (shift_divides dv 1))

theorem Mirror.ready (sym : Mirror L M) {w : Word k}
    (r : M.Ready (fun i => w (1 - i))) : L.Ready w := by
  obtain ⟨a,x,f⟩ := r
  refine ⟨a,fun i => x (-i),fun i => ⟨(f _).1,?_,?_⟩⟩
  · have eq : -(i+1)+1 = -i := by rw [neg_add,add_assoc,neg_add_cancel,add_zero]
    have adj := (f (-(i+1))).2.1
    rw [eq] at adj
    exact adj.symm
  intro t
  obtain ⟨u,h⟩ := sym i _ ⟨t,rfl⟩
  simpa only [h,sub_sub_cancel] using (f (-i)).2.2 u

theorem Mirror.strategy (sym : Mirror L M)
    (marks : ∀ i, 1 - i ∈ B ↔ i ∈ A) (play : M.Strategy A) : L.Strategy B := by
  intro w ok a tie
  have prop : Proper (fun i => w (1 - i)) := by
    intro i
    change w (1 - i) ≠ w (1 - (i+1))
    rw [show 1 - (i+1) = -i by abel,show 1 - i = -i+1 by abel]
    exact Ne.symm (ok _)
  have anchor : Layout.Takes A (fun i => w (1 - i)) a :=
    fun i => (tie _).trans (marks i)
  intro V _ G z cuts p use agree
  obtain ⟨q,m,r⟩ := play _ prop _ anchor (flip_disk cuts) p use
    (congrArg (fun l : Word k => fun i => l (1 - i)) agree)
  exact ⟨q,m,sym.ready (w := q ∘ z) r⟩

theorem Flip.ready (sym : Flip L) {w : Word k}
    (r : L.Ready (fun i => w (1 - i))) : L.Ready w :=
  Mirror.ready (M := L) sym r

theorem Flip.strategy (sym : Flip L)
    (marks : ∀ i, 1 - i ∈ B ↔ i ∈ A) (play : L.Strategy A) : L.Strategy B :=
  Mirror.strategy sym marks play

/-- Each gap for A has a flank unmarked under B that cannot
belong to any gap for B, or vice versa. -/
def DisjointGaps (A B : Set (Fin k)) :=
  ∀ i j, i ∉ A → j ∉ A → Near i j → ∀ u v, u ∉ B → v ∉ B → Near u v →
    ((i ∉ B ∧ i ≠ u ∧ i ≠ v) ∨ (j ∉ B ∧ j ≠ u ∧ j ≠ v)) ∨
    ((u ∉ A ∧ u ≠ i ∧ u ≠ j) ∨ (v ∉ A ∧ v ≠ i ∧ v ≠ j))

theorem DisjointGaps.choose {z : Fin k → W} {w : W}
    (f : DisjointGaps A B) : ¬Clasp H z (· ∈ A) w ∨ ¬Clasp H z (· ∈ B) w := by
  by_contra! h
  obtain ⟨a,b,i,j,_,_,x,y,_,_,_,_,_,_,e,l,r,_,_,top⟩ := h.1
  obtain ⟨c,d,u,v,_,_,s,t,_,_,_,_,_,_,q,g,k,_,_,bot⟩ := h.2
  rcases f i j x y e u v s t q with ((⟨m,n,p⟩|⟨m,n,p⟩)|(⟨m,n,p⟩|⟨m,n,p⟩))
  · exact (bot i m l).elim n p
  · exact (bot j m r).elim n p
  · exact (top u m g).elim n p
  exact (top v m k).elim n p

end Flood

end
end FourColor.Augment.Local.Port.Height
