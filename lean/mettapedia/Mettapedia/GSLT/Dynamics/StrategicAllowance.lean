import Mettapedia.GSLT.Dynamics.StrategicPotential
import Mettapedia.GSLT.Dynamics.StrategicDeterminism
import Mathlib.Algebra.Order.Monoid.Unbundled.TypeTags

/-!
# The cost of transferring all policies from a known term

For natural prices on a publicly determined dynamics, a single local
potential certificate is necessary and sufficient for transferring
all finite strategies under every downward terminal test. The initial
allowance is charged once on the source side.
-/

namespace Mettapedia.GSLT.Dynamics.StrategicObservation

open Mettapedia.GSLT.Ultrainfinite Mettapedia.GSLT.IndexedOperational
open Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Policy ExecutionPathObservation

namespace Potential
open BudgetDisclosure

variable {S : GSLT} {A O B : Type*} {s : S.Term} {k : ℕ}
    {I J : Interface S A O B (Multiplicative ℕ)}

def rate (I : Interface S A O B (Multiplicative ℕ)) (l : S.LabeledStep) := (I.price l).toAdd

theorem bill (I : Interface S A O B (Multiplicative ℕ)) {x y : S.Term}
    (p : ExecutionPath S x y) : (I.total p).toAdd = spent (rate I) p := by
  induction p with
  | refl => rfl
  | cons step q ih =>
    simp only [Interface.total,spent,events_cons,List.map_cons,List.sum_cons,List.prod_cons] at *
    exact congrArg (rate I ⟨_,_,step.down⟩ + ·) ih

def diagonal (S : GSLT) (s : S.Term) : BisimulationWitness S where
  Related x y := PLift (x = y ∧ reach S s x)
  forward := by
    rintro x y ⟨rfl,r⟩ z h
    exact ⟨z,h,⟨rfl,extend r h⟩⟩
  backward := by
    rintro x y ⟨rfl,r⟩ z h
    exact ⟨z,h,⟨rfl,extend r h⟩⟩

def certificate (same : J.publicStep = I.publicStep)
    (out : ∀ x, reach S s x → J.output x = I.output x)
    {v : S.Term → ℕ} (ok : valid s (rate I) (rate J) k v) :
    I.Credit J (diagonal S s) where
  potential := fun {x _} _ => Multiplicative.ofAdd (v x)
  nonnegative := fun _ => Nat.zero_le _
  output := by
    rintro x y ⟨rfl,r⟩
    exact out x r
  enabled := by
    rintro x y z ⟨rfl,r⟩ step
    rw [same]
    rfl
  report := by
    rintro x y z ⟨rfl,r⟩ step
    rw [same]
    rfl
  pays := by
    rintro x y z ⟨rfl,r⟩ step
    exact ok.2 r step

def permits (I J : Interface S A O B (Multiplicative ℕ)) (s : S.Term) (k : ℕ) :=
  ∀ n, transfer I.monitor.audit {(s,Multiplicative.ofAdd k)} J.monitor.audit {(s,1)} n

theorem permits_of_valid (same : J.publicStep = I.publicStep)
    (out : ∀ x, reach S s x → J.output x = I.output x)
    {v : S.Term → ℕ} (ok : valid s (rate I) (rate J) k v) : permits I J s k := by
  intro n
  apply Monitor.audit_iff.mpr
  apply (certificate same out ok).sufficient
  rintro y (rfl : y = (s,1))
  refine ⟨(s,Multiplicative.ofAdd k),rfl,⟨rfl,⟨.refl s⟩⟩,?_⟩
  rw [one_mul]
  exact ok.1

theorem permits_iff (det : I.determines) (same : J.publicStep = I.publicStep) :
    permits I J s k ↔
      (∀ x, reach S s x → J.output x = I.output x) ∧ ∃ v, valid s (rate I) (rate J) k v := by
  refine ⟨fun all => ?_,fun ⟨out,_,ok⟩ => permits_of_valid same out ok⟩
  have every {x : S.Term} (p : ExecutionPath S s x) :
      J.output x = I.output x ∧ spent (rate J) p ≤ k + spent (rate I) p := by
    obtain ⟨legal,one⟩ := Interface.singleton_path det p (Multiplicative.ofAdd k)
    have sim := Monitor.audit_bounds (all (I.publicTrace p).length)
    have tr : J.publicTrace p = I.publicTrace p := by simp [Interface.publicTrace,same]
    have mem : (x,J.total p) ∈ J.monitor.audit.after {(s,1)} (I.publicTrace p) :=
      (J.after_iff ..).mpr ⟨(s,1),rfl,p,tr,(one_mul _).symm⟩
    obtain ⟨z,hz,le⟩ := (sim _ le_rfl legal).1 _ mem
    rw [one,Set.mem_singleton_iff] at hz
    subst z
    rw [← bill J p,← bill I p]
    exact le
  exact ⟨fun _ ⟨p⟩ => (every p).1,iff_valid.mp fun p => (every p).2⟩

end Potential
end Mettapedia.GSLT.Dynamics.StrategicObservation
