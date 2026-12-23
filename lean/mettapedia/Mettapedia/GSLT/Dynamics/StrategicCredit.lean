import Mettapedia.GSLT.Dynamics.StrategicPaths

/-!
# Amortized transfer along a proof-relevant bisimulation

The potential is indexed by the particular witness relating the two
terms. Each target move pays for itself and the next potential out of
the current potential and the matching source move. Multiplication need
not commute. The forward match only has to preserve the action, while
the backward match also preserves the report.
-/

namespace Mettapedia.GSLT.Dynamics.StrategicObservation

open Mettapedia.GSLT.Ultrainfinite Mettapedia.GSLT.IndexedOperational
open Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Policy ExecutionPathObservation

namespace Interface

variable {S : GSLT} {A O B C : Type*} [Monoid C] [Preorder C]
  (I J : Interface S A O B C) (b : BisimulationWitness S)

structure Credit where
  potential : ∀ {x y}, b.Related x y → C
  nonnegative : ∀ {x y} (r : b.Related x y), 1 ≤ potential r
  output : ∀ {x y}, b.Related x y → J.output y = I.output x
  enabled : ∀ {x y z} (r : b.Related x y) (step : S.Step x z),
    (J.publicStep ⟨y,_,(b.forward r step).step⟩).1 = (I.publicStep ⟨_,_,step⟩).1
  report : ∀ {x y z} (r : b.Related x y) (step : S.Step y z),
    I.publicStep ⟨x,_,(b.backward r step).step⟩ = J.publicStep ⟨_,_,step⟩
  pays : ∀ {x y z} (r : b.Related x y) (step : S.Step y z),
    J.price ⟨_,_,step⟩ * potential (b.backward r step).related ≤
      potential r * I.price ⟨x,_,(b.backward r step).step⟩

namespace Credit

variable {I J b} [MulLeftMono C] [MulRightMono C] (P : I.Credit J b)

def relates (x y : S.Term × C) := ∃ r : b.Related x.1 y.1, y.2 * P.potential r ≤ x.2

theorem sufficient (s t : Set (S.Term × C)) (n : ℕ)
    (start : ∀ y ∈ t, ∃ x ∈ s, P.relates x y) :
    Monitor.bounds I.monitor s J.monitor t n := by
  apply Monitor.local_bound start
  · rintro x y ⟨r,le⟩
    exact ⟨P.output r,by
      change y.2 ≤ x.2
      exact le_trans (by simpa using mul_le_mul_right (P.nonnegative r) y.2) le⟩
  · rintro x y ⟨r,_⟩ a ⟨o,z,step,lab,_⟩
    let l : S.LabeledStep := ⟨_,_,(b.forward r step).step⟩
    have e : (J.publicStep l).1 = a := (P.enabled r step).trans (congrArg Prod.fst lab)
    exact ⟨(J.publicStep l).2,(l.target,y.2 * J.price l),l.step,Prod.ext e rfl,rfl⟩
  rintro x y ⟨r,le⟩ a o z _ ⟨step,lab,cost⟩
  let l : S.LabeledStep := ⟨_,_,(b.backward r step).step⟩
  refine ⟨(l.target,x.2 * I.price l),⟨l.step,(P.report r step).trans lab,rfl⟩,
    (b.backward r step).related,?_⟩
  change z.2 * _ ≤ x.2 * I.price l
  rw [cost,mul_assoc]
  exact (mul_le_mul_right (P.pays r step) _).trans
    (by rw [← mul_assoc]; exact mul_le_mul_left le _)

theorem no_deposit {s t : Set S.Term} (n : ℕ)
    (start : ∀ y ∈ t, ∃ x ∈ s, ∃ r : b.Related x y, P.potential r = 1) :
    I.covers s J t n := by
  apply (I.covers_iff ..).mpr
  apply P.sufficient
  rintro y ⟨mem,eq⟩
  obtain ⟨x,hx,r,e⟩ := start _ mem
  exact ⟨(x,1),⟨hx,rfl⟩,r,by change y.2 * P.potential r ≤ 1; rw [eq,e,one_mul]⟩

end Credit
end Interface
end Mettapedia.GSLT.Dynamics.StrategicObservation
