import Mettapedia.Combinatorics.WitnessRigidity.IsolationTransfer
import Mettapedia.Combinatorics.WitnessRigidity.FiberLiftCover

/-!
# Correctness of witness isolation under overlapping physical promises
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberLift
open Finset CrossRead ProbeProjection FiberMonitor FiberReserve FiberCorner SkipLaw SkipTrace SkipProgram Replication Isolation
open scoped Classical

noncomputable section

variable {I J A K : Type} [Fintype I] [Fintype J] {G : I → I → Prop}
variable {p : Wiring I J} {g h r D : ℕ}

variable {V Q : A → Type} [∀ j, AddCommGroup (V j)] [∀ j, Fintype (Q j)]
variable {v : ∀ j, J → V j} {s : ∀ j, V j} {M : ∀ j, Machine J (Q j)}
variable {ok : A → Bits I → K → Prop} {out : ∀ j, Q j → K}

variable {Y : Type} {dom : Bits J → Prop} {sat : Bits J → Y → Prop}
variable {F : A → K → Finset Y} {R : Bits I → Y → Prop} {b : ℕ}

/-- Every satisfiable word has at least one branch terminating within
budget. Halting branches must return a correct index on their own cell. -/
structure Selector (v : ∀ j, J → V j) (s : ∀ j, V j) (M : ∀ j, Machine J (Q j))
    (out : ∀ j, Q j → K) (dom : Bits J → Prop) (sat : Bits J → Y → Prop)
    (F : A → K → Finset Y) (b : ℕ) : Prop where
  fast : ∀ u, dom u → (∃ y, sat u y) → ∃ j, cell (v j) (s j) u ∧
    ∃ l z, Halt (M j) u (M j).start l z ∧ (reused l).card ≤ b
  sound : ∀ j u, dom u → (∃ y, sat u y) → cell (v j) (s j) u →
    ∀ l z, Halt (M j) u (M j).start l z → Success (sat u) (F j) (out j z)

omit [Fintype I] [∀ j, Fintype (Q j)] in
theorem Selector.cover (hm : Selector v s M out dom sat F b)
    (G : I → I → Prop) (ht : ∀ x, dom (p.bit x) ∧ sat (p.bit x) = R x)
    (hn : ∀ x, ∃ y, R x y)
    (hr : min (p.support univ).card ((aliases p univ).card + b) ≤ r) :
    Covers p G v s M out (fun j x => Success (R x) (F j)) r := by
  have he (x) : ∃ y, sat (p.bit x) y := by rw [(ht x).2]; exact hn x
  constructor
  · intro x _
    obtain ⟨j,hj,l,z,hl,hb⟩ := hm.fast _ (ht x).1 (he x)
    exact ⟨j,hj,l,z,hl,(cost_bound _ _ _ hb).trans hr⟩
  intro j x hj l z hl
  have hs := hm.sound j _ (ht x).1 (he x) hj l z hl
  rwa [(ht x).2] at hs

variable [Fintype A]

theorem Selector.lower (hm : Selector v s M out dom sat F b)
    (hg : FiberCorner.Resistant D G)
    (he : ∀ j, Certifies G (fun x => Success (R x) (F j)) g)
    (ht : ∀ x, dom (p.bit x) ∧ sat (p.bit x) = R x) (hn : ∀ x, ∃ y, R x y)
    (hr : min (p.support univ).card ((aliases p univ).card + b) ≤ Fintype.card I / 95)
    (hv : ∀ j, Light (v j) h)
    (hh : g + h ≤ limit (Fintype.card I) D)
    (ha : Fintype.card A * (RereadGap.ball I g).card ≤ 2^limit (Fintype.card I) D) :
    ∃ j, 2^(Fintype.card I / D) < Fintype.card (Q j) :=
  transfer hg he (hm.cover G ht hn hr) (fun j => short_of_light (light p (hv j))) hh ha

end

end Mettapedia.Combinatorics.WitnessRigidity.FiberLift
