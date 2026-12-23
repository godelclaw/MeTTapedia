import Mettapedia.GSLT.Core.GSLTConstructions
import Mettapedia.GSLT.Dynamics.ExecutionPathObservation
import Mettapedia.Cybernetics.DistinctionCalculus.Basic
import Mettapedia.Combinatorics.WitnessRigidity.DisclosureBudgets

/-!
# Budgeted answers as a distinction observer on executions

A step price is supplied on actual labeled transitions. Matched prices and
agreement on terminal reports transport every attainable answer at its
original budget. Dropping price preservation can lose arbitrarily many
distinctions even in a one-step system with the same possible answers.
-/

namespace Mettapedia.GSLT.Dynamics.BudgetDisclosure
open Mettapedia.GSLT.Ultrainfinite Mettapedia.GSLT.IndexedOperational
open Mettapedia.Cybernetics.DistinctionCalculus
open Mettapedia.Combinatorics.WitnessRigidity.Disclosure
open ExecutionPathObservation
open scoped Classical

variable {S : GSLT} {W : Type*}

def spent (price : S.LabeledStep → ℕ) {x y : S.Term} (p : ExecutionPath S x y) :=
  ((events p).map price).sum

theorem spent_append (price : S.LabeledStep → ℕ) {x y z : S.Term}
    (p : ExecutionPath S x y) (q : ExecutionPath S y z) :
    spent price (p.append q) = spent price p + spent price q := by
  simp [spent]

/-- A report can be available at any endpoint. A zero-length path is legal. -/
def attainable (price : S.LabeledStep → ℕ) (out : S.Term → Set W)
    (x : S.Term) (n : ℕ) : Set W :=
  {w | ∃ y, ∃ p : ExecutionPath S x y, spent price p ≤ n ∧ w ∈ out y}

noncomputable def observer (price : S.LabeledStep → ℕ) (out : S.Term → Set W) :
    Tolerance S.Term := Tolerance.ofReport (attainable price out)

/-- A local condition on the responses selected by a carried bisimulation. -/
def Matches (b : BisimulationWitness S) (price : S.LabeledStep → ℕ) :=
  ∀ {x y z} (r : b.Related x y) (h : S.Step x z),
    price ⟨x,z,h⟩ = price ⟨y,(b.forward r h).otherTarget,(b.forward r h).step⟩

theorem lift_path {b : BisimulationWitness S} {price : S.LabeledStep → ℕ}
    (h : Matches b price) {x y z : S.Term} (p : ExecutionPath S x z) (r : b.Related x y) :
    ∃ t, ∃ q : ExecutionPath S y t, spent price p = spent price q ∧ Nonempty (b.Related z t) := by
  induction p generalizing y with
  | refl => exact ⟨y,.refl y,rfl,⟨r⟩⟩
  | cons step rest ih =>
    let m := b.forward r step.down
    obtain ⟨t,q,e,rel⟩ := ih m.related
    refine ⟨t,.cons ⟨m.step⟩ q,?_,rel⟩
    simp only [spent,events_cons,List.map_cons,List.sum_cons]
    exact congrArg₂ (· + ·) (h r step.down) e

theorem indistinguishable {b : BisimulationWitness S} {price : S.LabeledStep → ℕ}
    {out : S.Term → Set W} (fwd : Matches b price) (back : Matches b.symm price)
    (same : ∀ {x y}, b.Related x y → out x = out y) {x y : S.Term} (r : b.Related x y) :
    (observer price out).Indistinguishable x y := by
  rw [observer,Tolerance.ofReport_indistinguishable]
  funext n
  ext w
  constructor
  · rintro ⟨z,p,h,hz⟩
    obtain ⟨t,q,e,⟨rt⟩⟩ := lift_path fwd p r
    exact ⟨t,q,e ▸ h,same rt ▸ hz⟩
  · rintro ⟨z,p,h,hz⟩
    obtain ⟨t,q,e,⟨rt⟩⟩ := lift_path back p r
    exact ⟨t,q,e ▸ h,(same rt).symm ▸ hz⟩

section Star
variable {X : Type*}

/-- Every source can emit every answer. No emitted answer can step further. -/
abbrev star (X W : Type*) : GSLT where
  Term := X ⊕ W
  equations := ⊥
  rewrites a b := a.isLeft ∧ b.isRight
  rewrites_resp_left := by
    intro a b c e h
    change a = b at e
    subst b
    exact ⟨c,h,show c = c from rfl⟩
  rewrites_resp_right := by
    intro a b c h e
    change b = c at e
    exact e ▸ h

theorem all_sources (x y : X) :
    (star X W).Bisimilar (Sum.inl x) (Sum.inl y) := by
  let R : X ⊕ W → X ⊕ W → Prop := fun a b => a.isLeft = b.isLeft
  refine ⟨R,⟨?_,?_⟩,rfl⟩
  · intro a b e c h
    exact ⟨c,⟨e.symm.trans h.1,h.2⟩,rfl⟩
  · intro a b e c h
    exact ⟨c,⟨e.trans h.1,h.2⟩,rfl⟩

def toll (c : X → W → ℕ) (s : (star X W).LabeledStep) :=
  match (s.source : X ⊕ W), (s.target : X ⊕ W) with
  | .inl x, .inr w => c x w
  | _, _ => 0

def output : (star X W).Term → Set W := fun z => {w | z = Sum.inr w}

theorem star_iff (c : X → W → ℕ) (x : X) (w : W) (n : ℕ) :
    w ∈ attainable (toll c) output (Sum.inl x) n ↔ c x w ≤ n := by
  constructor
  · rintro ⟨z,p,h,hz⟩
    cases p with
    | refl => cases (show Sum.inl x = Sum.inr w from hz)
    | @cons _ y _ step rest =>
      change X ⊕ W at y
      cases y with
      | inl a => cases (show false = true from step.down.2)
      | inr b =>
        cases rest with
        | refl =>
          have e : b = w := Sum.inr.inj hz
          subst w
          change c x b + 0 ≤ n at h
          exact h
        | cons step _ => cases (show false = true from step.down.1)
  · intro h
    refine ⟨Sum.inr w,.cons ⟨⟨rfl,rfl⟩⟩ (.refl _),?_,rfl⟩
    change c x w + 0 ≤ n
    exact h

/-- All the deadline rows in the coloring theorem are reachable sets of
a single GSLT, with the budget accounted along its paths. -/
theorem realizes {m : ℕ} (d : Fin m → X → Option Bool) (x : X) (i : Fin m) :
    attainable (toll (fee d)) output (Sum.inl x) (i.val+1) = ↑(due d i x) := by
  ext w
  rw [star_iff,Finset.mem_coe,due,Finset.mem_filter]
  simp

/-- Ordinary bisimulation can identify every input while the cost observer
separates all bit vectors. -/
theorem separates {m : ℕ} (x y : Fin m → Bool) :
    (observer (toll (fee (fun i (z : Fin m → Bool) => some (z i)))) output).Indistinguishable
      (Sum.inl x) (Sum.inl y) ↔ x = y := by
  rw [observer,Tolerance.ofReport_indistinguishable]
  constructor
  · intro h
    funext i
    have e := congrFun h (i.val+1)
    rw [realizes,realizes] at e
    have eq := Finset.coe_injective e
    have good := (due_le _ i x y).mp eq.le
    simpa using good
  · rintro rfl
    rfl

end Star
section History
variable {V : Type*} [Monoid V]
    {grade : S.StepSpend V} {read : S.LabeledStep → V}

/-- Total deterministic grading, stated in terms of actual transitions.
This rules out both missing grades and unobserved alternative prices. -/
def Accounts (grade : S.StepSpend V) (read : S.LabeledStep → V) :=
  ∀ s : S.LabeledStep, ∀ v, grade.graded s.source s.target v ↔ read s = v

/-- A monoidal history readout and a running accumulator agree on exactly
which enriched endpoints are reachable. The monoid need not commute. -/
theorem history_iff (ok : Accounts grade read) (a b : S.Term × V) :
    (S.spendLift grade).MultiStep a b ↔
      ∃ p : ExecutionPath S a.1 b.1, b.2 = a.2 * ((events p).map read).prod := by
  constructor
  · intro h
    refine @GSLT.MultiStep.rec (S.spendLift grade)
      (fun x y _ => ∃ p : ExecutionPath S x.1 y.1, y.2 = x.2 * ((events p).map read).prod)
      ?_ ?_ a b h
    · intro x
      exact ⟨.refl _,by simp⟩
    · intro a b c step _ ih
      obtain ⟨v,hv,he⟩ := step
      obtain ⟨p,hp⟩ := ih
      let s : S.LabeledStep := ⟨_,_,grade.sound hv⟩
      have price : read s = v := (ok s v).mp hv
      refine ⟨.cons ⟨s.step⟩ p,?_⟩
      rw [hp,he,events_cons,List.map_cons,List.prod_cons,mul_assoc]
      exact congrArg (fun w => a.2 * (w * ((events p).map read).prod)) price.symm
  · obtain ⟨x,u⟩ := a
    obtain ⟨y,v⟩ := b
    change (∃ p : ExecutionPath S x y, v = u * ((events p).map read).prod) → _
    rintro ⟨p,rfl⟩
    induction p generalizing u with
    | refl => simp only [events_refl,List.map_nil,List.prod_nil,mul_one]; exact .refl _
    | cons h p ih =>
      let s : S.LabeledStep := ⟨_,_,h.down⟩
      rw [events_cons,List.map_cons,List.prod_cons,← mul_assoc]
      exact .step ⟨read s,(ok s _).mpr rfl,rfl⟩ (ih (u * read s))

end History

private theorem ticks (l : List S.LabeledStep) (price : S.LabeledStep → ℕ) :
    (l.map (Multiplicative.ofAdd ∘ price)).prod =
      Multiplicative.ofAdd (l.map price).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,List.prod_cons,List.sum_cons,ih]; rfl

/-- The budget observer can equivalently read the running spend in the
lifted system, starting at zero. -/
theorem attainable_iff_lift {grade : S.StepSpend (Multiplicative ℕ)}
    {price : S.LabeledStep → ℕ} (ok : Accounts grade (Multiplicative.ofAdd ∘ price))
    (out : S.Term → Set W) (x : S.Term) (n : ℕ) (w : W) :
    w ∈ attainable price out x n ↔
      ∃ y, ∃ k ≤ n, (S.spendLift grade).MultiStep (x,1) (y,Multiplicative.ofAdd k) ∧ w ∈ out y := by
  constructor
  · rintro ⟨y,p,h,hw⟩
    refine ⟨y,spent price p,h,(history_iff ok _ _).mpr ⟨p,?_⟩,hw⟩
    simp only [one_mul,ticks,spent]
  · rintro ⟨y,k,h,q,hw⟩
    obtain ⟨p,e⟩ := (history_iff ok _ _).mp q
    simp only [one_mul,ticks] at e
    have eq : k = spent price p := Multiplicative.ofAdd.injective e
    exact ⟨y,p,eq ▸ h,hw⟩

/-- For the one-step family the price really does define a total grade. -/
def starGrade {X : Type*} (c : X → W → ℕ) :
    (star X W).StepSpend (Multiplicative ℕ) where
  graded x y v := ∃ h : (star X W).Step x y, Multiplicative.ofAdd (toll c ⟨x,y,h⟩) = v
  sound := fun ⟨h,_⟩ => h
  resp_left := by
    intro x y z v eq h
    change x = y at eq
    subst y
    exact ⟨z,h,show z = z from rfl⟩
  resp_right := by
    intro x y z v h eq
    change y = z at eq
    exact eq ▸ h

theorem star_accounts {X : Type*} (c : X → W → ℕ) :
    Accounts (starGrade c) (Multiplicative.ofAdd ∘ toll c) := by
  intro s v
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨s.step,h⟩⟩

end Mettapedia.GSLT.Dynamics.BudgetDisclosure
