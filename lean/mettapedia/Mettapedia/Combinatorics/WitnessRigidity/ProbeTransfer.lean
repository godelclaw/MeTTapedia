import Mettapedia.Combinatorics.WitnessRigidity.ProbeDecision
import Mettapedia.Combinatorics.WitnessRigidity.SkipHostsLower

/-!
# Exponential lower bounds under projections with a reread allowance
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProbeProjection
open Finset CrossRead SkipProgram SkipLaw SkipHosts
open scoped Classical

noncomputable section

variable {I Q : Type} {A J : Type*} [Fintype I] [Fintype Q]
variable {D r b : ℕ} {G : I → I → Prop} {p : Wiring I J} {M : Machine J Q}
variable {ok : Bits I → A → Prop} {out : Q → A} {yes : A → Prop}

theorem hard_decision {L : Machine I Q} (hg : Hard D G)
    (hd : Decides L (Legal G) (Fintype.card I / 10000)) :
    2^(Fintype.card I / D) ≤ Fintype.card Q :=
  hg Q L hd.1 hd.2

/-- Only the accepted inputs pay for rereads, and only the active probes
are charged. The debit for aliases is local to the actual history. -/
theorem hard_histories (hg : Hard D G)
    (hd : Decodes ok yes (Legal G))
    (hs : ∀ x l z, Halt M (p.bit x) M.start l z → ok x (out z))
    (ht : ∀ x, Legal G x → ∃ l z, Halt M (p.bit x) M.start l z ∧
      Wiring.repeats l + p.duplicates l.toFinset ≤
        Fintype.card I / 10000 + Wiring.repeats (p.silent l)) :
    2^(Fintype.card I / D) ≤ Fintype.card Q := by
  apply hard_decision hg
  refine Wiring.decision hd hs ?_
  intro x hx
  obtain ⟨l,z,h,hr⟩ := ht x hx
  rw [← p.conservation] at hr
  exact ⟨l,z,h,Nat.le_of_add_le_add_right hr⟩

theorem hard_selector [Fintype J] (hg : Hard D G)
    (hd : Decodes ok yes (Legal G)) (hs : ∀ x, Selects M out (p.bit x) (ok x) b)
    (hr : b + p.duplicates univ ≤ Fintype.card I / 10000) :
    2^(Fintype.card I / D) ≤ Fintype.card Q :=
  hard_decision hg (Wiring.selector hd hs hr)

theorem hard_separate [Fintype J] (hg : Hard D G)
    (hd : Decodes ok yes (Legal G))
    (hs : ∀ x, Selects M out (p.bit x) (ok x) (Fintype.card I / 10000))
    (hp : p.Separate univ) :
    2^(Fintype.card I / D) ≤ Fintype.card Q :=
  hard_selector hg hd hs (by rw [(p.duplicates_zero univ).mpr hp, Nat.add_zero])

end

end Mettapedia.Combinatorics.WitnessRigidity.ProbeProjection
