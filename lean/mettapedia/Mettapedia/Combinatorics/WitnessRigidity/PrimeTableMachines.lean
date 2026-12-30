import Mettapedia.Combinatorics.WitnessRigidity.PrimeTableProgram

/-!
# Read-once and one-reread implementations with an exact state count
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
open Finset CrossRead AddressMix ResidualMemory SkipProgram ProbeProjection
open scoped Classical

noncomputable section

variable {p : ℕ} {B Z Y : Type}
variable {ι : Vec Z ↪ ZMod p} {e : B ↪ Vec Z} {u : Y → Table p (Vec Z)}

variable [Fintype B] [Fintype Z] [Fintype Y] [NeZero p]

abbrev States (p : ℕ) (B Z Y : Type) [Fintype B] [Fintype Z] [Fintype Y] :=
  Scan.State (line B Z Y) B (Reg p (Vec Z))

theorem state_count (p : ℕ) [NeZero p] (B Z Y : Type) [Fintype B] [Fintype Z] [Fintype Y] :
    Fintype.card (States p B Z Y) = (Fintype.card B + Fintype.card Z + Fintype.card Y) *
      (Fintype.card (Vec Z)*p^2) + (Fintype.card B + 2) := by
  unfold States line
  rw [Scan.size,length,Fintype.card_sum]
  simp only [Reg,Addr,Fintype.card_prod,ZMod.card]
  ring

theorem machines (e : B ↪ Vec Z) (ι : Vec Z ↪ ZMod p) (u : Y → Table p (Vec Z)) :
    ∃ (M : Machine (Site B Z Y ⊕ B) (States p B Z Y))
      (P : Machine (Site B Z Y) (States p B Z Y)),
      Free M ∧ (∀ w l z, Halt M w M.start l z →
        l.Nodup ∧ Wiring.repeats ((double (source B Z Y)).trace l) ≤ 1) ∧
      One P ∧ Wins P = test (encode e) ι u ∧
      ResidualMemory.project (double (source B Z Y)) (Wins M) = Wins P := by
  let s := scan e ι u
  let M := s.program (line B Z Y)
  let p := double (source B Z Y)
  have hc : (line B Z Y).Nodup := clean _ _
  obtain ⟨hp,he⟩ := s.pull hc (source B Z Y)
  exact ⟨M,p.pull M,s.free hc,fun w _ _ => s.cost hc _ w,hp,he.trans (computes e ι u),he.symm⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
