import Mettapedia.Combinatorics.WitnessRigidity.ProbePullback
import Mettapedia.Combinatorics.WitnessRigidity.AddressMixProgram

/-!
# A logical program with exactly the same state set and at most one reread
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead ResidualMemory SkipProgram ProbeProjection
open scoped Classical

noncomputable section

variable {I B A : Type} {L : List I} {w : Bits (I ⊕ B)}

def One {J Q : Type} (M : Machine J Q) :=
  ∀ x, ∃ l q, Halt M x M.start l q ∧ Wiring.repeats l ≤ 1

variable [Fintype B] [Fintype A]

theorem Scan.pull (s : Scan I B A) (hl : L.Nodup) (e : B ↪ I) :
    One ((double e).pull (s.program L)) ∧
    Wins ((double e).pull (s.program L)) =
      ResidualMemory.project (double e) (Wins (s.program L)) := by
  constructor
  · intro x
    have hh := s.history L ((double e).bit x)
    obtain ⟨q,hq,_⟩ := Wiring.forward hh
    exact ⟨_,q,hq,(s.cost hl e _ hh).2⟩
  funext x
  apply propext
  have hh := s.history L ((double e).bit x)
  obtain ⟨q,hq,he⟩ := Wiring.forward hh
  rw [ResidualMemory.project,finite_win hh,finite_win hq]
  simp only [Wiring.pull,he,Option.some.injEq,exists_eq_left']

variable {Z Y : Type} [Fintype Z] [Fintype Y]

abbrev States (B Z Y : Type) [Fintype B] [Fintype Z] [Fintype Y] :=
  Scan.State (line B Z Y) B (Reg (Vec Z))

theorem state_count (B Z Y : Type) [Fintype B] [Fintype Z] [Fintype Y] :
    Fintype.card (States B Z Y) = (Fintype.card B + Fintype.card Z + Fintype.card Y) *
      (8 * Fintype.card (Vec Z)^2) + (Fintype.card B + 2) := by
  unfold States line
  rw [Scan.size,length,Fintype.card_sum]
  simp only [Reg,Addr,Fintype.card_prod,show Fintype.card 𝔽 = 2 from ZMod.card _]
  ring

theorem machines (e : B ↪ Vec Z) (u : Y → Batch (Vec Z)) :
    ∃ (M : Machine (Site B Z Y ⊕ B) (States B Z Y))
      (P : Machine (Site B Z Y) (States B Z Y)),
      Free M ∧ (∀ w l z, Halt M w M.start l z →
        l.Nodup ∧ Wiring.repeats ((double (source B Z Y)).trace l) ≤ 1) ∧
      One P ∧ Wins P = test (encode e) u ∧
      ResidualMemory.project (double (source B Z Y)) (Wins M) = Wins P := by
  let s := scan e u
  let M := s.program (line B Z Y)
  let p := double (source B Z Y)
  have hc : (line B Z Y).Nodup := clean _ _
  obtain ⟨hp,he⟩ := s.pull hc (source B Z Y)
  exact ⟨M,p.pull M,s.free hc,fun w _ _ => s.cost hc _ w,hp,he.trans (computes e u),he.symm⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
