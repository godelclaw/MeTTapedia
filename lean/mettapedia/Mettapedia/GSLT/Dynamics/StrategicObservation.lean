import Mettapedia.GSLT.Dynamics.BudgetDisclosure
import Mettapedia.Combinatorics.WitnessRigidity.PolicySimulation

/-!
# Public actions, reported events and private accumulated costs

A strategy chooses a public action and branches on the reported response.
The underlying GSLT step and its price can remain private. We identify
each residual population with the endpoints of actual execution paths
having precisely the prescribed public history.
-/

namespace Mettapedia.GSLT.Dynamics.StrategicObservation

open Mettapedia.GSLT.Ultrainfinite Mettapedia.GSLT.IndexedOperational
open Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Policy ExecutionPathObservation

structure Interface (S : GSLT) (A O B C : Type*) where
  publicStep : S.LabeledStep → A × O
  output : S.Term → B
  price : S.LabeledStep → C

namespace Interface

variable {S : GSLT} {A O B C : Type*} [Monoid C] (I : Interface S A O B C)

def monitor : Monitor (S.Term × C) A O (Receipt B C) where
  view x := ⟨I.output x.1,x.2⟩
  step x a o y := ∃ h : S.Step x.1 y.1, I.publicStep ⟨_,_,h⟩ = (a,o) ∧
    y.2 = x.2 * I.price ⟨_,_,h⟩

def publicTrace {x y : S.Term} (p : ExecutionPath S x y) :=
  (events p).map I.publicStep

def total {x y : S.Term} (p : ExecutionPath S x y) :=
  ((events p).map I.price).prod

omit [Monoid C] in
theorem public_append {x y z : S.Term} (p : ExecutionPath S x y) (q : ExecutionPath S y z) :
    I.publicTrace (p.append q) = I.publicTrace p ++ I.publicTrace q := by
  simp [publicTrace]

theorem total_append {x y z : S.Term} (p : ExecutionPath S x y) (q : ExecutionPath S y z) :
    I.total (p.append q) = I.total p * I.total q := by
  simp [total]

variable [Preorder C]

theorem after_iff (s : Set (S.Term × C)) (h : List (A × O)) (z : S.Term × C) :
    z ∈ I.monitor.audit.after s h ↔
      ∃ x ∈ s, ∃ p : ExecutionPath S x.1 z.1, I.publicTrace p = h ∧ z.2 = x.2 * I.total p := by
  induction h generalizing s with
  | nil =>
    rw [System.after]
    constructor
    · intro hz
      exact ⟨z,hz,.refl _,rfl,by simp [total]⟩
    rintro ⟨⟨x,c⟩,hx,p,tr,eq⟩
    obtain ⟨y,d⟩ := z
    change ExecutionPath S x y at p
    cases p with
    | refl =>
      change d = c * _ at eq
      simp [total] at eq
      subst d
      exact hx
    | cons => simp [publicTrace] at tr
  | cons pair tail ih =>
    obtain ⟨a,o⟩ := pair
    rw [System.after,ih]
    constructor
    · rintro ⟨⟨y,d⟩,⟨x,hx,step,label,add⟩,q,tr,eq⟩
      change d = x.2 * _ at add
      change z.2 = d * _ at eq
      refine ⟨x,hx,.cons ⟨step⟩ q,?_,?_⟩
      · simp only [publicTrace,events_cons,List.map_cons,label]
        exact congrArg (List.cons (a,o)) tr
      rw [eq,add,mul_assoc]
      rfl
    rintro ⟨⟨x,c⟩,hx,p,tr,eq⟩
    obtain ⟨u,d⟩ := z
    change ExecutionPath S x u at p
    cases p with
    | refl => simp [publicTrace] at tr
    | @cons _ y _ step q =>
      simp only [publicTrace,events_cons,List.map_cons,List.cons.injEq] at tr
      refine ⟨(y,c * I.price ⟨_,_,step.down⟩),
        ⟨(x,c),hx,step.down,tr.1,rfl⟩,q,tr.2,?_⟩
      simpa only [total,events_cons,List.map_cons,List.prod_cons,mul_assoc] using eq

def seed (S : GSLT) (C : Type*) [One C] (s : Set S.Term) : Set (S.Term × C) :=
  {z | z.1 ∈ s ∧ z.2 = 1}

theorem from_seed (s : Set S.Term) (h : List (A × O)) (z : S.Term × C) :
    z ∈ I.monitor.audit.after (seed S C s) h ↔
      ∃ x ∈ s, ∃ p : ExecutionPath S x z.1, I.publicTrace p = h ∧ z.2 = I.total p := by
  rw [after_iff]
  constructor
  · rintro ⟨x,⟨mem,e⟩,p,tr,eq⟩
    exact ⟨x.1,mem,p,tr,by rwa [e,one_mul] at eq⟩
  rintro ⟨x,mem,p,tr,eq⟩
  exact ⟨(x,1),⟨mem,rfl⟩,p,tr,by simpa⟩

end Interface
end Mettapedia.GSLT.Dynamics.StrategicObservation
