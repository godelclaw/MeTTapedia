import Mettapedia.Combinatorics.WitnessRigidity.TriggerPrefix

/-!
# Deterministic selection on records that contain copies
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead Isolation FiberLift SkipLaw ProbeProjection FiberReserve FiberCorner SkipProgram Replication PrefixFormula PrefixFormula.Scale ProbeProjection.Rows SkipHosts
open scoped Classical

noncomputable section

variable {I J Q K : Type} [Fintype Q] [Fintype J] {b v r a : ℕ}

/-- A physical program that returns a permissible answer on the image
can be simulated on the same states. No assumption on other inputs is
needed. The allowed answers are specified on the original instance. -/
theorem selecting_pull (p : Wiring I J) (M : Machine J Q) (out : Q → K)
    (x : Bits I) (ok : K → Prop)
    (hs : Replication.Selects M out (p.bit x) ok a)
    (hb : (aliases p univ).card + a ≤ b) :
    Replication.Selects (p.pull M) (fun u => out ((p.endpoint M u).getD u)) x ok b := by
  obtain ⟨l,z,hl,ho,hr⟩ := hs
  obtain ⟨u,hu,he⟩ := Wiring.forward (p := p) (x := x) hl
  refine ⟨p.trace l,u,hu,by simpa [he] using ho,?_⟩
  rw [reused_trace]
  exact (cost_bound a p l hr).trans ((min_le_right _ _).trans hb)

/-- A single total-on-promise deterministic selector, without free
observations or routing. The output alphabet is arbitrary. -/
theorem Direct.single (h : Direct v r b) (e : Names v r)
    (M : Machine (Physical v r) Q) (out : Q → Column (Labels v) r)
    (hs : ∀ x, dom e (symbols v r) x → (∃ y, sat e (symbols v r) x y) →
      Replication.Selects M out x (Success (sat e (symbols v r) x) id) (v/95)) :
    2^b < Fintype.card Q := by
  apply Exists.elim (h Unit (fun _ => Q) (by simp only [Fintype.card_unit]; exact Nat.succ_le_of_lt (by positivity)) e (fun _ => M) (fun _ => out)
    (fun _ _ => 0) (fun _ => 0) ?_) (fun _ hq => hq)
  constructor
  · intro x hx hy
    obtain ⟨l,z,hl,_,hr⟩ := hs x hx hy
    exact ⟨(),by simp [FiberMonitor.cell,FiberMonitor.test,FiberMonitor.tally],l,z,hl,hr⟩
  · intro _ x hx hy _ l z hl
    obtain ⟨l',z',hl',ho,_⟩ := hs x hx hy
    obtain ⟨rfl,rfl⟩ := hl.unique hl'
    exact ho

/-- All input-dependent choices are made by the program. Each terminal
has a fixed list index. Neither the size of the list nor the description
of its entries enters this statement. -/
def OnRecord (e : Names v r) (p : Wiring (Physical v r) J)
    (F : K → Column (Labels v) r) (M : Machine J Q) (out : Q → K) (a : ℕ) :=
  ∀ x, dom e (symbols v r) x → (∃ y, sat e (symbols v r) x y) →
    Replication.Selects M out (p.bit x) (Success (sat e (symbols v r) x) F) a

theorem Direct.record (h : Direct v r b) (e : Names v r) (p : Wiring (Physical v r) J)
    (F : K → Column (Labels v) r) (M : Machine J Q) (out : Q → K)
    (hs : OnRecord e p F M out a) (hb : (aliases p univ).card + a ≤ v/95) :
    2^b < Fintype.card Q := by
  apply h.single e (p.pull M) (fun u => F (out ((p.endpoint M u).getD u)))
  intro x hx hy
  obtain ⟨l,z,hl,ho,hr⟩ := selecting_pull p M out x _ (hs x hx hy) hb
  exact ⟨l,z,hl,ho,hr⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
