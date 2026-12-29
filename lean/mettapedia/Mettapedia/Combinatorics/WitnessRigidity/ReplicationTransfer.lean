import Mettapedia.Combinatorics.WitnessRigidity.ReplicationHosts
import Mettapedia.Combinatorics.WitnessRigidity.ProbeDecision
import Mettapedia.Combinatorics.WitnessRigidity.ReplicationObserve

/-!
# Transferring decision lower bounds with replication number as resource
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Replication
open Finset CrossRead CrossMass SkipTrace SkipProgram ProbeProjection SkipLaw
open scoped Classical

noncomputable section

variable {I Q : Type} {J K : Type*} [Fintype I] [Fintype Q]
variable {p : Wiring I J} {M : Machine J Q} {out : Q → K}
variable {ok : Bits I → K → Prop} {yes : K → Prop}
variable {G : I → I → Prop} {D b : ℕ}

def Selects (M : Machine J Q) (out : Q → K) (x : Bits J) (ok : K → Prop) (b : ℕ) :=
  ∃ l z, Halt M x M.start l z ∧ ok (out z) ∧ (reused l).card ≤ b

/-- This asks for a budget only on positive inputs and charges only the
observations that actually survive the representation change. -/
theorem hard_histories (hg : Hard D G)
    (hd : Decodes ok yes (Legal G))
    (hs : ∀ x l z, Halt M (p.bit x) M.start l z → ok x (out z))
    (ht : ∀ x, Legal G x → ∃ l z, Halt M (p.bit x) M.start l z ∧
      (p.support (reused l) ∪ aliases p l.toFinset).card ≤ Fintype.card I / 95) :
    2^(Fintype.card I / D) < Fintype.card Q := by
  let L := relabel M (yes ∘ out)
  apply hg Q (p.pull L)
  · intro x t ha
    have hw : ProbeProjection.Within (p.pull L) x M.start t :=
      ⟨t,ha,Nat.le_add_left _ _⟩
    obtain ⟨l,z,h,hz,_⟩ := Wiring.cost_iff.mp hw
    exact (hd x _ (hs x l z (Halt.relabel_iff.mp h))).mp hz
  · intro x hx
    obtain ⟨l,z,h,hr⟩ := ht x hx
    have hf : L.final z := (hd x _ (hs x l z h)).mpr hx
    obtain ⟨u,hu,he⟩ := Wiring.forward (p := p) (x := x)
      (show Halt L (p.bit x) L.start l z from Halt.relabel_iff.mpr h)
    refine ⟨(p.trace l).length,?_,?_⟩
    · change accept (p.pull L) (run (p.pull L) x L.start (p.trace l).length)
      rw [hu.runs.1]
      exact ⟨hu.terminal,z,he,hf⟩
    · change (retested (p.pull L) x L.start (p.trace l).length).card ≤ _
      rwa [retested_halt hu,reused_trace]

theorem hard_selector [Fintype J] (hg : Hard D G)
    (hd : Decodes ok yes (Legal G))
    (hs : ∀ x, Replication.Selects M out (p.bit x) (ok x) b)
    (hr : min (p.support univ).card ((aliases p univ).card + b) ≤ Fintype.card I / 95) :
    2^(Fintype.card I / D) < Fintype.card Q := by
  refine hard_histories (M := M) (out := out) (p := p) hg hd ?_ ?_
  · intro x l z h
    obtain ⟨u,t,hu,ht,_⟩ := hs x
    obtain ⟨rfl,rfl⟩ := h.unique hu
    exact ht
  · intro x _
    obtain ⟨l,z,h,_,hb⟩ := hs x
    refine ⟨l,z,h,?_⟩
    rw [← reused_trace]
    exact (exact_budget _ _ _ _).mpr hr l (subset_univ _) hb

theorem hard_separate [Fintype J] (hg : Hard D G)
    (hd : Decodes ok yes (Legal G))
    (hs : ∀ x, Replication.Selects M out (p.bit x) (ok x) (Fintype.card I / 95))
    (hp : p.Separate univ) :
    2^(Fintype.card I / D) < Fintype.card Q := by
  apply Replication.hard_selector hg hd hs
  rw [(aliases_empty _ _).mpr hp,card_empty,zero_add]
  exact min_le_right _ _

end

end Mettapedia.Combinatorics.WitnessRigidity.Replication
