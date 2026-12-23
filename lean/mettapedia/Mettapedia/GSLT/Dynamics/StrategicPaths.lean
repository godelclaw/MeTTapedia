import Mettapedia.GSLT.Dynamics.StrategicObservation

/-!
# An exact execution-path criterion for all downward tests

A target path may be matched by a different source path for each public
history. The cost comparison must use the path witnessing the outcome.
It suffices to check histories below uniformly available actions.
-/

namespace Mettapedia.GSLT.Dynamics.StrategicObservation

open Mettapedia.GSLT.Ultrainfinite Mettapedia.GSLT.IndexedOperational
open Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Policy ExecutionPathObservation
open Mettapedia.Cybernetics.DistinctionCalculus

namespace Interface

variable {S T : GSLT} {A O B C : Type*} [Monoid C] [Preorder C]
  (I : Interface S A O B C) (s : Set S.Term)
  (J : Interface T A O B C) (t : Set T.Term) (n : ℕ)

def offers (h : List (A × O)) (a : A) :=
  ∀ x ∈ s, ∀ {y} (p : ExecutionPath S x y), I.publicTrace p = h →
    ∃ z, ∃ step : S.Step y z, (I.publicStep ⟨_,_,step⟩).1 = a

theorem ready_iff (h : List (A × O)) (a : A) :
    I.monitor.audit.ready (I.monitor.audit.after (seed S C s) h) a ↔ I.offers s h a := by
  constructor
  · intro ready x hx y p tr
    obtain ⟨o,z,step,label,_⟩ := ready (y,I.total p) ((I.from_seed ..).mpr ⟨x,hx,p,tr,rfl⟩)
    exact ⟨z.1,step,congrArg Prod.fst label⟩
  intro all y mem
  obtain ⟨x,hx,p,tr,_⟩ := (I.from_seed ..).mp mem
  obtain ⟨z,step,e⟩ := all x hx p tr
  let l : S.LabeledStep := ⟨_,_,step⟩
  exact ⟨(I.publicStep l).2,(z,y.2 * I.price l),step,Prod.ext e rfl,rfl⟩

def matchesPaths (h : List (A × O)) :=
  ∀ y ∈ t, ∀ {z} (q : ExecutionPath T y z), J.publicTrace q = h →
    ∃ x ∈ s, ∃ u, ∃ p : ExecutionPath S x u, I.publicTrace p = h ∧
      J.output z = I.output u ∧ J.total q ≤ I.total p

def covers (n : ℕ) :=
  ∀ h : List (A × O), h.length ≤ n → I.monitor.audit.legal (seed S C s) h →
    I.matchesPaths s J t h ∧ (h.length < n → ∀ a, I.offers s h a → J.offers t h a)

theorem covers_iff :
    I.covers s J t n ↔ Monitor.bounds I.monitor (seed S C s) J.monitor (seed T C t) n := by
  constructor
  · intro all h len ok
    obtain ⟨paths,next⟩ := all h len ok
    refine ⟨fun z hz => ?_,fun lt a live =>
      (J.ready_iff ..).mpr (next lt a ((I.ready_iff ..).mp live))⟩
    obtain ⟨y,hy,q,tr,eq⟩ := (J.from_seed ..).mp hz
    obtain ⟨x,hx,u,p,hp,same,le⟩ := paths y hy q tr
    exact ⟨(u,I.total p),(I.from_seed ..).mpr ⟨x,hx,p,hp,rfl⟩,same,eq.trans_le le⟩
  intro all h len ok
  obtain ⟨paths,next⟩ := all h len ok
  refine ⟨fun y hy z q tr => ?_,fun lt a live =>
    (J.ready_iff ..).mp (next lt a ((I.ready_iff ..).mpr live))⟩
  obtain ⟨u,hu,le⟩ := paths (z,J.total q) ((J.from_seed ..).mpr ⟨y,hy,q,tr,rfl⟩)
  obtain ⟨x,hx,p,hp,eq⟩ := (I.from_seed ..).mp hu
  exact ⟨x,hx,u.1,p,hp,le.1,le.2.trans_eq eq⟩

theorem transfer_iff :
    Policy.transfer I.monitor.audit (seed S C s) J.monitor.audit (seed T C t) n ↔
      I.covers s J t n :=
  Monitor.audit_iff.trans (I.covers_iff s J t n).symm

theorem preserve {W : Type*} (test : W → Receipt B C → Prop)
    (mono : Monitor.downward test) (ok : I.covers s J t n) :
    Policy.transfer (I.monitor.game test) (seed S C s)
      (J.monitor.game test) (seed T C t) n :=
  Monitor.bounds_transfer ((I.covers_iff ..).mp ok) mono

open scoped Classical in
noncomputable def observer (n : ℕ) : Tolerance (Set S.Term) :=
  Tolerance.ofReport fun u => {p : Plan A O (Option (Receipt B C)) n |
    I.monitor.audit.solves (seed S C u) p}

theorem indistinguishable (u : Set S.Term) :
    (I.observer n).Indistinguishable s u ↔ I.covers s I u n ∧ I.covers u I s n := by
  rw [observer,Tolerance.ofReport_indistinguishable,← transfer_iff,← transfer_iff]
  exact Set.Subset.antisymm_iff

end Interface
end Mettapedia.GSLT.Dynamics.StrategicObservation
