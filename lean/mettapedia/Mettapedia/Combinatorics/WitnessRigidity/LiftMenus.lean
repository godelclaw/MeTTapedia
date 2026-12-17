import Mettapedia.Combinatorics.WitnessRigidity.LiftClosure
import Mettapedia.Combinatorics.WitnessRigidity.LiftLines

/-!
# Independent choices of witness increments

A prescribed set of witnesses can include several lifts of the same
input. It must contain a baseline for every x, at least one of the
two candidate lifts for each permitted unit probe, and a lift for
every valid mask. Quadratic closure decides compatibility with a
single system. The same choice data compose over independent blocks.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Lift

open Module
variable {I J Z Y : Type*} [DecidableEq I] [AddCommGroup Z] [Module F Z]
  [AddCommGroup Y] [Module F Y] {h : Vec I → Z} {d : I → Bool → Z}

def allowedLifts (I Z : Type*) : Set (Point I Z) :=
  {p | Valid p.1 p.2.1}

structure Menu (S : Set (Point I Z)) (h : Vec I → Z) (d : I → Bool → Z) : Prop where
  cover : ∀ x y, Valid x y → ∃ z, (x,y,z) ∈ S
  base : ∀ x, (x,0,h x) ∈ S
  unit : ∀ x i, x i ≠ 0 → ∃ b, (x,Pi.single i 1,h x+d i b) ∈ S

structure Solves (q : Point I Z → Y) (h : Vec I → Z) (d : I → Bool → Z) : Prop where
  quad : Quadratic q
  exact : Exact q
  base : ∀ x, q (x,0,h x) = 0
  unit : ∀ x i, x i ≠ 0 → ∃ b, q (x,Pi.single i 1,h x+d i b) = 0

def step (d : I → Bool → Z) (i : I) (b : Bool) : Point I Z :=
  (0,Pi.single i 1,d i b)

omit [Module F Z] [Module F Y] in
theorem Solves.tests {q : Point I Z → Y} (s : Solves q h d) (x : Vec I) (i : I) :
    x i ≠ 0 ↔ ∃ b, polar q (step d i b) (x,0,h x) = q 0 - q (step d i b) := by
  simp only [← increment (s.base x),step,Prod.mk_add_mk,add_zero,zero_add]
  refine ⟨s.unit x i,?_⟩
  rintro ⟨b,t⟩ g
  simpa using (s.exact x (Pi.single i 1)).mp ⟨_,t⟩ i g

omit [Module F Z] [Module F Y] in
theorem Solves.menu {q : Point I Z → Y} (s : Solves q h d) :
    Menu {p | q p = 0} h d :=
  ⟨fun x y => (s.exact x y).mpr,s.base,s.unit⟩

theorem characterization [Fintype I] [Fintype Z] [Module.Finite F Z] :
    (∃ (r : ℕ) (q : Point I Z → Vec (Fin r)), Solves q h d) ↔
      ∃ S, Menu S h d ∧
        forced (Observation.power (linear (Point I Z)) 2) S ⊆ allowedLifts I Z := by
  constructor
  · rintro ⟨r,q,s⟩
    refine ⟨_,s.menu,fun p a => (s.exact p.1 p.2.1).mp ⟨p.2.2,?_⟩⟩
    exact funext fun i => a _ (quadratic_power (components.mp s.quad i))
      fun y hy => congrFun (show q y = 0 from hy) i
  rintro ⟨S,m,c⟩
  obtain ⟨r,q,_,quad,hits,sound⟩ := quadratic_iff.mp c
  refine ⟨r,q,quad,?_,fun x => hits _ (m.base x),?_⟩
  · intro x y
    constructor
    · rintro ⟨z,hz⟩
      exact sound _ hz
    intro v
    obtain ⟨z,hz⟩ := m.cover x y v
    exact ⟨z,hits _ hz⟩
  intro x i n
  obtain ⟨b,hb⟩ := m.unit x i n
  exact ⟨b,hits _ hb⟩

section Blocks

variable {B : Type*} [DecidableEq B] {q : Point I Z → Y}

def blockSystem (B : Type*) (q : Point I Z → Y) (p : Point (B × I) (B → Z)) (b : B) :=
  q (fun i => p.1 (b,i),fun i => p.2.1 (b,i),p.2.2 b)

def blockBase (B : Type*) (h : Vec I → Z) (x : Vec (B × I)) (b : B) := h fun i => x (b,i)

def blockSteps (B : Type*) [DecidableEq B] (d : I → Bool → Z) (i : B × I) (t : Bool) :=
  (Pi.single i.1 (d i.2 t) : B → Z)

omit [Module F Z] [Module F Y] in
theorem Solves.blocks (s : Solves q h d) :
    Solves (blockSystem B q) (blockBase B h) (blockSteps B d) := by
  constructor
  · intro u v w
    funext b
    let atB (p : Point (B × I) (B → Z)) : Point I Z :=
      (fun i => p.1 (b,i),fun i => p.2.1 (b,i),p.2.2 b)
    exact s.quad (atB u) (atB v) (atB w)
  · intro x y
    constructor
    · rintro ⟨z,hz⟩ ⟨b,i⟩
      exact (s.exact (fun i => x (b,i)) (fun i => y (b,i))).mp ⟨z b,congrFun hz b⟩ i
    intro v
    choose z hz using fun b : B => (s.exact (fun i => x (b,i)) (fun i => y (b,i))).mpr
      (fun i => v (b,i))
    exact ⟨z,funext hz⟩
  · intro x
    exact funext fun b => s.base (fun i => x (b,i))
  rintro x ⟨b,i⟩ n
  obtain ⟨t,a⟩ := s.unit (fun j => x (b,j)) i n
  refine ⟨t,funext fun j => ?_⟩
  by_cases e : j = b
  · subst j
    have e : (Pi.single i 1 : Vec I) = fun j => if j = i then 1 else 0 := by
      ext k
      simp [Pi.single_apply]
    simpa [blockSystem,blockSteps,blockBase,Pi.single_apply,e] using a
  simpa [blockSystem,blockSteps,blockBase,Pi.single_apply,e,Pi.zero_def]
    using s.base (fun i => x (j,i))

end Blocks

end Mettapedia.Combinatorics.WitnessRigidity.Lift
