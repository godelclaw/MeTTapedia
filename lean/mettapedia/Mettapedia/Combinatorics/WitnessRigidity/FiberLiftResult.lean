import Mettapedia.Combinatorics.WitnessRigidity.FiberLiftPins

/-!
# Transferring decision certificates at the exact cost of a physical history
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberLift
open Finset CrossRead ProbeProjection FiberMonitor FiberReserve FiberCorner SkipLaw SkipTrace SkipProgram Replication
open scoped Classical

noncomputable section

variable {I J A K : Type} [Fintype I] [Fintype J] {G : I → I → Prop}
variable {p : Wiring I J} {g h r D : ℕ}

def ValidAt (G : I → I → Prop) (ok : Bits I → K → Prop) (S : Finset I) (k : K) :=
  ∀ y, ZeroOn S y → ok y k → Legal G y

/-- Each correct output on a positive input can be certified by at most
g zeros of that input. The certificate may depend on the input and output. -/
def Certifies (G : I → I → Prop) (ok : Bits I → K → Prop) (g : ℕ) :=
  ∀ x, Legal G x → ∀ k, ok x k →
    ∃ S : Finset I, S.card ≤ g ∧ ZeroOn S x ∧ ValidAt G ok S k

variable {Q : Type} [Fintype Q] {M : Machine J Q} {out : Q → K}
variable {x : Bits I} {S : Finset I} {ok : Bits I → K → Prop}

/-- Only the sites that actually recur after projection are charged. -/
def cost (p : Wiring I J) (l : List J) :=
  (p.support (reused l) ∪ aliases p l.toFinset).card

omit [Fintype I] in
theorem cost_bound (b : ℕ) (p : Wiring I J) (l : List J) (hl : (reused l).card ≤ b) :
    cost p l ≤ min (p.support univ).card ((aliases p univ).card + b) := by
  unfold cost
  rw [← reused_trace]
  exact (exact_budget _ _ _ _).mpr le_rfl _ (subset_univ _) hl

def decideWith (p : Wiring I J) (M : Machine J Q) (out : Q → K)
    (G : I → I → Prop) (ok : Bits I → K → Prop) (S : Finset I) :=
  p.pull (relabel M (ValidAt G ok S ∘ out))

omit [Fintype J] in
theorem arrive {l z} (ht : Halt M (p.bit x) M.start l z)
    (ho : ValidAt G ok S (out z)) (hr : cost p l ≤ r) :
    Replication.Within (decideWith p M out G ok S) x r := by
  let L := relabel M (ValidAt G ok S ∘ out)
  obtain ⟨u,hu,he⟩ := Wiring.forward (p := p) (x := x)
    (show Halt L (p.bit x) L.start l z from Halt.relabel_iff.mpr ht)
  refine ⟨(p.trace l).length,?_,?_⟩
  · change accept (p.pull L) (run (p.pull L) x L.start (p.trace l).length)
    rw [hu.runs.1]
    exact ⟨hu.terminal,z,he,ho⟩
  change (retested (p.pull L) x L.start (p.trace l).length).card ≤ _
  rw [retested_halt hu,reused_trace]
  exact hr

omit [Fintype I] [Fintype J] in
theorem sound (hs : ZeroOn S x)
    (ho : ∀ l z, Halt M (p.bit x) M.start l z → ok x (out z))
    (hw : ResidualMemory.Wins (decideWith p M out G ok S) x) : Legal G x := by
  let L := relabel M (ValidAt G ok S ∘ out)
  obtain ⟨t,ht⟩ := hw
  have hh : ProbeProjection.Within (p.pull L) x M.start t := ⟨t,ht,Nat.le_add_left _ _⟩
  obtain ⟨l,z,h,hz,_⟩ := Wiring.cost_iff.mp hh
  exact hz x hs (ho l z (Halt.relabel_iff.mp h))

end

end Mettapedia.Combinatorics.WitnessRigidity.FiberLift
