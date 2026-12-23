import Mettapedia.GSLT.Dynamics.StrategicCredit

/-!
# Composition of amortized bisimulation witnesses

The credit for the last comparison is spent first. The product in
reverse order makes the two local inequalities compose even for
ordered, noncommutative resources.
-/

namespace Mettapedia.GSLT.Dynamics.StrategicObservation

open Mettapedia.GSLT.Ultrainfinite Mettapedia.GSLT.IndexedOperational
open Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Policy ExecutionPathObservation

namespace Interface.Credit

variable {S : GSLT} {A O B C : Type*} [Monoid C] [Preorder C]
    {I J K : Interface S A O B C} {b c : BisimulationWitness S}

def identity (I : Interface S A O B C) : I.Credit I (BisimulationWitness.refl S) where
  potential _ := 1
  nonnegative _ := le_rfl
  output r := congrArg I.output r.down.symm
  enabled := by
    intro x y z r step
    obtain ⟨rfl⟩ := r
    rfl
  report := by
    intro x y z r step
    obtain ⟨rfl⟩ := r
    rfl
  pays := by
    intro x y z r step
    obtain ⟨rfl⟩ := r
    rw [mul_one,one_mul]
    exact le_rfl

variable [MulLeftMono C] [MulRightMono C]

def compose (P : I.Credit J b) (Q : J.Credit K c) : I.Credit K (b.trans c) where
  potential r := Q.potential r.2.2 * P.potential r.2.1
  nonnegative r := by
    simpa using mul_le_mul' (Q.nonnegative r.2.2) (P.nonnegative r.2.1)
  output r := (Q.output r.2.2).trans (P.output r.2.1)
  enabled r step :=
    (Q.enabled r.2.2 (b.forward r.2.1 step).step).trans (P.enabled r.2.1 step)
  report r step :=
    (P.report r.2.1 (c.backward r.2.2 step).step).trans (Q.report r.2.2 step)
  pays := by
    intro x z w r step
    obtain ⟨y,p,q⟩ := r
    let mid := c.backward q step
    let back := b.backward p mid.step
    change K.price ⟨_,_,step⟩ * (Q.potential mid.related * P.potential back.related) ≤
      Q.potential q * P.potential p * I.price ⟨_,_,back.step⟩
    rw [← mul_assoc]
    apply (mul_le_mul_left (Q.pays q step) _).trans
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_right (P.pays p mid.step) _

end Interface.Credit
end Mettapedia.GSLT.Dynamics.StrategicObservation
