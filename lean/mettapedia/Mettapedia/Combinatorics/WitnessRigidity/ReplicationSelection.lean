import Mettapedia.Combinatorics.WitnessRigidity.IsolationTransfer
import Mettapedia.Combinatorics.WitnessRigidity.ReplicationTransfer

/-!
# Exact-one success under replication bounds on satisfiable inputs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Replication
open Finset CrossRead CrossMass SkipTrace SkipProgram ProbeProjection SkipLaw Isolation LabelCover
open scoped Classical

noncomputable section

variable {I Q : Type} {J K : Type*} [Fintype I] [Fintype Q]
variable {p : Wiring I J} {M : Machine J Q} {out : Q → K}
variable {ok : Bits I → K → Prop} {yes : K → Prop}
variable {G : I → I → Prop} {D b : ℕ}

variable {Y L : Type*} [Fintype J] {T : I → Finset L} {dom : Bits J → Prop}

/-- Only well-formed satisfiable inputs impose a correctness and retest requirement. -/
def Solves (M : Machine J Q) (out : Q → K) (dom : Bits J → Prop)
    (sat : Bits J → Y → Prop) (F : K → Finset Y) (b : ℕ) :=
  ∀ z, dom z → (∃ y, sat z y) → Replication.Selects M out z (Success (sat z) F) b

theorem instance_lower {sat : Bits J → Y → Prop} {F : K → Finset Y}
    {g : Y → L} {d : Y} (hg : Hard D G) (ht : Represents T (Legal G)) (hc : Complete g F d)
    (hp : ∀ x, dom (p.bit x) ∧ sat (p.bit x) = extend d g (Enabled T x))
    (hr : (aliases p univ).card + b ≤ Fintype.card I / 95)
    (hs : Replication.Solves M out dom sat F b) :
    2^(Fintype.card I / D) < Fintype.card Q := by
  refine Replication.hard_selector (out := out) (yes := fun k => d ∈ F k)
    (ok := fun x => Success (sat (p.bit x)) F) (M := M) hg ?_ ?_ ((min_le_right _ _).trans hr)
  · intro x k h
    rw [(hp x).2] at h
    exact (decode hc h).trans (ht x).symm
  · intro x
    apply hs _ (hp x).1
    rw [(hp x).2]
    exact ⟨d,Or.inl rfl⟩

variable [Fintype Y] [AddCommGroup L] [Fintype K] [Fintype L]
variable {sat : Bits J → Bits Y → Prop}

theorem selection_lower (hg : Hard D G) (ht : Represents T (Legal G))
    (he : Encodes T dom sat) (hq : 2 ≤ Fintype.card L) (F : K → Finset (Bits Y))
    (hsize : Fintype.card K * Fintype.card L * (Fintype.card L - 1) < 2^Fintype.card Y)
    (hs : Replication.Solves M out dom sat F (Fintype.card I / 95)) :
    2^(Fintype.card I / D) < Fintype.card Q := by
  obtain ⟨w,d,hc⟩ := affine_complete F hq hsize
  obtain ⟨p,hp,hw⟩ := he w d
  exact Replication.instance_lower hg ht hc hw
    (by rw [(aliases_empty _ _).mpr hp,card_empty,zero_add]) hs

end

end Mettapedia.Combinatorics.WitnessRigidity.Replication
