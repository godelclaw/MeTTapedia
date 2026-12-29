import Mettapedia.Combinatorics.WitnessRigidity.ReplicationPrefix
import Mettapedia.Combinatorics.WitnessRigidity.AdviceRandom

/-!
# Pulling back a partial answer with a replication budget
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead ProbeProjection Replication
open scoped Classical

noncomputable section

variable {I Q : Type} {J K : Type*} [Fintype I] [Fintype Q]
variable {p : Wiring I J} {M : Machine J Q} {out : Q → Option K}
variable {ok : Bits J → K → Prop} {yes : K → Prop}
variable {G : I → I → Prop} {μ : Bits I → ℝ} {D b : ℕ}

/-- An abstention at a terminal is permitted. Every answer, even outside
the budget, must be valid at that input. -/
def Reliable (M : Machine J Q) (out : Q → Option K) (ok : Bits J → K → Prop) :=
  ∀ z l t k, Halt M z M.start l t → out t = some k → ok z k

def Issues (M : Machine J Q) (out : Q → Option K) (b : ℕ) (z : Bits J) :=
  ∃ l t k, Halt M z M.start l t ∧ out t = some k ∧ (reused l).card ≤ b

/-- The pullback accepts precisely the answers decoded as positive. -/
def inspect (p : Wiring I J) (M : Machine J Q) (out : Q → Option K)
    (yes : K → Prop) : Machine I Q :=
  p.pull (relabel M (fun t => ∃ k, out t = some k ∧ yes k))

omit [Fintype I] in
theorem Reliable.sound (hs : Reliable M out ok)
    (hd : Decodes (ok ∘ p.bit) yes (Legal G)) :
    SoundRun G (inspect p M out yes) := by
  intro x t ha
  have hw : ProbeProjection.Within (inspect p M out yes) x M.start t :=
    ⟨t,ha,Nat.le_add_left _ _⟩
  unfold inspect at hw
  obtain ⟨l,z,h,⟨k,hk,hz⟩,_⟩ := Wiring.cost_iff.mp hw
  exact (hd x k (hs _ _ _ _ (Halt.relabel_iff.mp h) hk)).mp hz

theorem Reliable.within [Fintype J] {x : Bits I} {r : ℕ}
    (hs : Reliable M out ok) (hd : Decodes (ok ∘ p.bit) yes (Legal G))
    (hr : min (p.support univ).card ((aliases p univ).card + b) ≤ r)
    (hx : Legal G x) (hi : Issues M out b (p.bit x)) :
    Replication.Within (inspect p M out yes) x r := by
  obtain ⟨l,t,k,h,hk,hb⟩ := hi
  let L := relabel M (fun t => ∃ k, out t = some k ∧ yes k)
  have hf : L.final t := ⟨k,hk,(hd x k (hs _ _ _ _ h hk)).mpr hx⟩
  obtain ⟨u,hu,he⟩ := Wiring.forward (p := p) (x := x)
    (show Halt L (p.bit x) L.start l t from Halt.relabel_iff.mpr h)
  refine ⟨(p.trace l).length,?_,?_⟩
  · change accept (p.pull L) (run (p.pull L) x L.start (p.trace l).length)
    rw [hu.runs.1]
    exact ⟨hu.terminal,t,he,hf⟩
  · change (retested (p.pull L) x L.start (p.trace l).length).card ≤ _
    rw [retested_halt hu]
    exact (exact_budget _ _ _ _).mpr hr l (subset_univ _) hb

/-- A common probability bound for every reliable small selector. -/
def AnswerBound {X : Type*} [Fintype X] (ν : X → ℝ) (enc : X → Bits J)
    (ok : Bits J → K → Prop) (s b : ℕ) (q : ℝ) :=
  ∀ (Q : Type) [Fintype Q] (M : Machine J Q) (out : Q → Option K),
    Fintype.card Q ≤ s → Reliable M out ok → bulk ν (Issues M out b ∘ enc) ≤ q

theorem Resistant.transfer [Fintype J] (hg : Resistant D G μ)
    (hd : Decodes (ok ∘ p.bit) yes (Legal G))
    (hr : min (p.support univ).card ((aliases p univ).card + b) ≤ Fintype.card I / 95) :
    AnswerBound μ p.bit ok (2^(Fintype.card I / D)) b (Real.exp (-(Fintype.card I : ℝ) / D)) := by
  intro Q _ M out hq hs
  apply le_trans _ (hg.small Q _ hq (hs.sound hd))
  exact bulk_mono hg.pos fun x hx hi => hs.within hd hr (hg.legal hx) hi

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
