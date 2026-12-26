import MettapediaFourColor.MicroSimulate

/-!
# Linking through GSLT proof histories

The original and linked machines can have different persistent
histories. They need only represent their own current slot tables.
One successful module yields a cited history for the linked
module, even when it reuses earlier scratch addresses.
-/

namespace FourColor.MicroLink

open Mettapedia.Languages.Micromath
open InstructionSemantics PersistentReplay ModelExtension
open Mettapedia.GSLT.Compilation.Correctness.SetHistory

set_option autoImplicit false

abbrev Log := List (Instruction × Option Claim)

def rebase (L : Layout) (w : Marks) : Log → Log
  | [] => []
  | (op,e) :: es =>
    (emit L w op, e.map (rename L)) :: rebase L (next w op) es

def finalMarks (w : Marks) : Log → Marks
  | [] => w
  | (op,_) :: es => finalMarks (next w op) es

def Preserved (L : Layout) (t u : State) := ∀ i, i < L.first → u.slot i = t.slot i

variable {L : Layout} {w : Marks} {s s' t : State} {es : Log}

theorem length (L : Layout) (w : Marks) (es : Log) : (rebase L w es).length = es.length := by
  induction es generalizing w with
  | nil => rfl
  | cons h es ih => cases h; simp [rebase,ih]

theorem link (h : Mirrors L w s t) (run : Trace s es s') :
    ∃ t', Trace t (rebase L w es) t' ∧ Mirrors L (finalMarks w es) s' t' ∧
      Preserved L t t' := by
  induction run generalizing w t with
  | stop => exact ⟨_,.stop,h,fun _ _ => rfl⟩
  | next step _ ih =>
    obtain ⟨m,first,obs,now⟩ := simulate h step
    obtain ⟨u,last,endState,kept⟩ := ih now
    refine ⟨u,?_,endState,fun i hi => (kept i hi).trans (outside first i hi)⟩
    rw [rebase,obs]
    exact .next first last

theorem cited (C : Carrier Claim) {hs ht : List (Option Claim)} {ps pt : Nat → Nat}
    (source : Addresses hs ps s) (target : Addresses ht pt t)
    (h : Mirrors L w s t) {z : Nat}
    (ok : Cited Apply C s.frontier hs (events ps hs.length es) z) :
    Cited Apply C t.frontier ht (events pt ht.length (rebase L w es)) (z + L.offset) := by
  obtain ⟨u,run,rfl⟩ := (replay_iff C source es z).mp ok
  obtain ⟨m,done,eq,_⟩ := link h run
  exact (replay_iff C target _ _).mpr ⟨m,done,eq.frontier.symm⟩

theorem replay {D : Type} (C : Carrier Claim) {hs ht : List (Option Claim)} {ps pt : Nat → Nat}
    (source : Addresses hs ps s) (target : Addresses ht pt t)
    (h : Mirrors L w s t) {z : Nat}
    (ok : Cited Apply C s.frontier hs (events ps hs.length es) z)
    {base : Assignment D} (v : Valid t base) (choices : Symbol → BinaryOperation D) :
    ∃ (u : State) (final : Assignment D), z + L.offset = u.frontier ∧ AgreesThrough t.frontier base final ∧ Valid u final :=
  replay_extends C v choices target (cited C source target h ok)

end FourColor.MicroLink
