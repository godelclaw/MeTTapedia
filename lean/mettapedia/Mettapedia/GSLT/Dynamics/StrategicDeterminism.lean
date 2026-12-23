import Mettapedia.GSLT.Dynamics.StrategicPaths

/-!
# When the public history determines the path

A public action and report pair, together with the starting term,
uniquely determines the next term. The condition still allows an
adversary to choose the report. Every actual path then gives an
admissible history starting from that one term.
-/

namespace Mettapedia.GSLT.Dynamics.StrategicObservation

open Mettapedia.GSLT.Ultrainfinite Mettapedia.GSLT.IndexedOperational
open Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Policy ExecutionPathObservation

namespace Interface

variable {S : GSLT} {A O B C : Type*} [Monoid C] [Preorder C]
    {I J : Interface S A O B C} {x y : S.Term}

def determines (I : Interface S A O B C) :=
  ∀ {u v w} (a : S.Step u v) (b : S.Step u w),
    I.publicStep ⟨_,_,a⟩ = I.publicStep ⟨_,_,b⟩ → v = w

theorem single (det : I.determines) (step : S.Step x y) (c : C) :
    let l : S.LabeledStep := ⟨x,y,step⟩
    I.monitor.audit.post {(x,c)} (I.publicStep l).1 (I.publicStep l).2 =
      {(y,c * I.price l)} := by
  intro l
  ext z
  constructor
  · rintro ⟨u,(rfl : u = (x,c)),h,e,d⟩
    have same : z.1 = y := det h step e
    obtain ⟨v,k⟩ := z
    change v = y at same
    subst v
    exact Prod.ext rfl d
  rintro (rfl : z = (y,c * I.price l))
  exact ⟨(x,c),rfl,step,rfl,rfl⟩

theorem singleton_path (det : I.determines) (p : ExecutionPath S x y) (c : C) :
    I.monitor.audit.legal {(x,c)} (I.publicTrace p) ∧
    I.monitor.audit.after {(x,c)} (I.publicTrace p) = {(y,c * I.total p)} := by
  induction p generalizing c with
  | refl => simp [publicTrace,total,System.legal,System.after]
  | @cons x y z step q ih =>
    let l : S.LabeledStep := ⟨_,_,step.down⟩
    have root : I.monitor.audit.ready {(x,c)} (I.publicStep l).1 := by
      rintro u (rfl : u = (x,c))
      exact ⟨(I.publicStep l).2,(y,c * I.price l),step.down,rfl,rfl⟩
    change _ ∧ I.monitor.audit.after {(x,c)} (I.publicStep l :: I.publicTrace q) =
      {(z,c * (I.price l * I.total q))}
    change I.monitor.audit.legal _ (I.publicStep l :: I.publicTrace q) ∧ _
    rw [System.legal,System.after,single det step.down,← mul_assoc]
    exact ⟨⟨root,(ih _).1⟩,(ih _).2⟩

theorem legal_path (det : I.determines) (p : ExecutionPath S x y) :
    I.monitor.audit.legal (seed S C {x}) (I.publicTrace p) ∧
    I.monitor.audit.after (seed S C {x}) (I.publicTrace p) = {(y,I.total p)} := by
  have e : seed S C {x} = {(x,1)} := by
    ext z
    simp only [seed,Set.mem_ofPred,Set.mem_singleton_iff,Prod.ext_iff]
  simpa only [e,one_mul] using singleton_path det p 1

theorem needed (det : I.determines) (same : J.publicStep = I.publicStep)
    (all : ∀ n, I.covers {x} J {x} n) (p : ExecutionPath S x y) :
    J.output y = I.output y ∧ J.total p ≤ I.total p := by
  obtain ⟨legal,one⟩ := legal_path det p
  have sim := (I.covers_iff ..).mp (all (I.publicTrace p).length)
  have tr : J.publicTrace p = I.publicTrace p := by simp [publicTrace,same]
  obtain ⟨z,hz,le⟩ := (sim _ le_rfl legal).1 (y,J.total p)
    ((J.from_seed ..).mpr ⟨x,rfl,p,tr,rfl⟩)
  rw [one,Set.mem_singleton_iff] at hz
  subst z
  exact le

end Interface
end Mettapedia.GSLT.Dynamics.StrategicObservation
