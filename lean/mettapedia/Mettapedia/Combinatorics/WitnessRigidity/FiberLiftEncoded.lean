import Mettapedia.Combinatorics.WitnessRigidity.TriggerRecords
import Mettapedia.Combinatorics.WitnessRigidity.ProbeDivergence

/-!
# Branch-specific layouts, exact retest cost and partial correctness
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberLift
open Finset CrossRead Isolation SkipProgram ProbeProjection FiberReserve FiberMonitor Replication
open scoped Classical

noncomputable section

variable {I J A K Y : Type} [Fintype I] [Fintype J]
variable {V Q : A → Type} [∀ j, AddCommGroup (V j)] [∀ j, Fintype (Q j)]

/-- A common instance can have different signed representations for
different programs. Correctness is tested on the original instance.
Only one eligible branch has to finish within the cost bound. -/
structure Encoded (p : A → Wiring I J) (w : ∀ j, J → V j) (s : ∀ j, V j)
    (M : ∀ j, Machine J (Q j)) (out : ∀ j, Q j → K)
    (dom : Bits I → Prop) (sat : Bits I → Y → Prop)
    (F : A → K → Finset Y) (pay : A → List J → Prop) : Prop where
  fast : ∀ x, dom x → (∃ y, sat x y) → ∃ j, cell (w j) (s j) ((p j).bit x) ∧
    ∃ l z, Halt (M j) ((p j).bit x) (M j).start l z ∧ pay j l
  sound : ∀ j x, dom x → (∃ y, sat x y) → cell (w j) (s j) ((p j).bit x) →
    ∀ l z, Halt (M j) ((p j).bit x) (M j).start l z → Success (sat x) (F j) (out j z)

variable {p : A → Wiring I J} {w : ∀ j, J → V j} {s : ∀ j, V j}
variable {M : ∀ j, Machine J (Q j)} {out : ∀ j, Q j → K}
variable {dom : Bits I → Prop} {sat : Bits I → Y → Prop}
variable {F : A → K → Finset Y} {pay : A → List J → Prop} {b : ℕ}

theorem Encoded.transport (h : Encoded p w s M out dom sat F pay)
    (i : I) (hp : ∀ j l, pay j l → cost (p j) l ≤ b) :
    Selector (fun j => coeff (p j) (w j)) (fun j => s j - offset (p j) (w j))
      (fun j => (p j).faithful (M j) i)
      (fun j u => out j (((p j).endpoint (M j) u).getD u)) dom sat F b := by
  constructor
  · intro x hx hy
    obtain ⟨j,hj,l,z,hl,hr⟩ := h.fast x hx hy
    obtain ⟨u,hu,_⟩ := (Wiring.faithful_iff (p := p j) (M := M j) (x := x)
      (s := (M j).start) (l := (p j).trace l) (z := z) i).mpr ⟨l,hl,rfl⟩
    refine ⟨j,pull_iff.mp hj,_,u,hu,?_⟩
    rw [reused_trace]
    exact hp j l hr
  intro j x hx hy hc l u hl
  obtain ⟨ht,he⟩ := Wiring.faithful_halt hl
  cases ha : (p j).endpoint (M j) u with
  | none => exact False.elim (he ha)
  | some z =>
    obtain ⟨k,hk,_⟩ := Wiring.backwards (p := p j) (M := M j)
      (x := x) (s := (M j).start) (h := l) (z := z) ⟨u,ht,ha⟩
    simpa [ha] using h.sound j x hx hy (pull_iff.mpr hc) k z hk

theorem increase {L : Type} [AddCommGroup L] {u : I → L} {a : ℕ}
    (hu : Light u a) (ha : a ≤ b) : Light u b := by
  rcases hu with hl | ⟨hb,hl⟩
  · exact Or.inl (hl.trans (Nat.add_le_add_right ha _))
  exact Or.inr ⟨hb,hl.trans (Nat.pow_le_pow_right (by decide) ha)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.FiberLift
