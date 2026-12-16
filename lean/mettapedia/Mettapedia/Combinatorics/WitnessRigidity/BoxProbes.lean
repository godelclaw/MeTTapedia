import Mettapedia.Combinatorics.WitnessRigidity.FibonacciCost

/-!
# Tensoring subcube bounds by shifts

A probe is a finite family of assignments with integer labels.
A box sends a sequence to the sum of its translates indexed by
samples in the box. For our lower bound the sequence is allowed
to be negative and has an upper bound of one.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {K : Type*} [Field K]
  {m n s : ℕ} {u : ℤ → K} {i j : ℤ}
variable {D E : Diagram} {P Q : D.Out → Prop} {R : E.Out → Prop} {a : Bool}

structure Probe (D : Diagram) where
  I : Type
  [finite : Fintype I]
  sample : I → D.Out
  label : I → ℤ

attribute [instance] Probe.finite

variable {p : Probe D} {q : Probe E}

def Probe.prod (p : Probe D) (q : Probe E) (a : Bool) : Probe (node a D E) where
  I := p.I × q.I
  sample j := (p.sample j.1,q.sample j.2)
  label j := p.label j.1 + q.label j.2

noncomputable def Probe.score (p : Probe D) (P : D.Out → Prop) (u : ℤ → K) (i : ℤ) :=
  ∑ j, flag K (P (p.sample j)) * u (i + p.label j)

theorem Probe.score_prod (p : Probe D) (q : Probe E) (a : Bool)
    (P : D.Out → Prop) (R : E.Out → Prop) (u : ℤ → K) :
    (p.prod q a).score (fun w => P w.1 ∧ R w.2) u =
      p.score P (q.score R u) := by
  funext k
  change (∑ j : p.I × q.I, flag K (P (p.sample j.1) ∧ R (q.sample j.2)) *
    u (k + (p.label j.1 + q.label j.2))) = _
  rw [Fintype.sum_prod_type]
  simp only [score,flag_and,mul_sum,add_assoc,mul_assoc]

theorem Probe.score_step (p : Probe D) (P : D.Out → Prop) (h : Recurs m u) :
    Recurs m (p.score P u) := by
  intro i
  simp only [score,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [show i+1+p.label j = i+p.label j+1 by omega,h,
    show i-1+p.label j = i+p.label j-1 by omega]
  ring

theorem Probe.score_add (p : Probe D) (P : D.Out → Prop) (u : ℤ → K) (i : ℤ) :
    p.score P u i + p.score (fun w => ¬ P w) u i = p.score (fun _ => True) u i := by
  rw [score,score,score,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases e : P (p.sample j) <;> simp [flag,e]

def Probe.Translates (p : Probe D) (K : Type*) [Field K] (m : ℕ)
    (P : D.Out → Prop) (j : ℤ) : Prop :=
  ∀ u : ℤ → K, Recurs m u → ∀ i, p.score P u i = u (i+j)

theorem Probe.Translates.prod (h : p.Translates K m P i) (g : q.Translates K m R j)
    (a : Bool) :
    (p.prod q a).Translates K m (fun w => P w.1 ∧ R w.2) (i+j) := by
  intro u e k
  rw [score_prod,h _ (q.score_step R e),g u e,add_assoc]

variable [LinearOrder K] [IsStrictOrderedRing K]

def Probe.Valid (p : Probe D) (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (m : ℕ) : Prop :=
  ∀ S : D.Out → Prop, D.Basic S → ∀ u : ℤ → K, Bounded m u → Bounded m (p.score S u)

theorem Probe.Valid.prod (h : p.Valid K m) (g : q.Valid K m)
    (t : Formula D) (v : Formula E) (a : Bool) : (p.prod q a).Valid K m := by
  rintro S ⟨k,z⟩ u e
  have x := z.convex
  by_cases ne : ∃ w, S w
  · obtain ⟨⟨b,c⟩,r⟩ := ne
    let L (w : D.Out) := ∃ y, S (w,y)
    let M (w : E.Out) := ∃ y, S (y,w)
    have l : D.Basic L := (convex_iff t ⟨b,c,r⟩).mp (by
      rintro i j ⟨y,d⟩ ⟨w,f⟩ k
      exact ⟨_,x _ _ d f (k,c)⟩)
    have y : E.Basic M := (convex_iff v ⟨c,b,r⟩).mp (by
      rintro i j ⟨y,d⟩ ⟨w,f⟩ k
      exact ⟨_,x _ _ d f (b,k)⟩)
    have eq : S = fun w => L w.1 ∧ M w.2 := funext fun w =>
      propext (convex_prod t v S x w.1 w.2)
    rw [eq,score_prod]
    exact h L l _ (g M y u e)
  have f : ∀ w, ¬S w := not_exists.mp ne
  exact ⟨score_step _ _ e.step,fun k => by simp [score,flag,f]⟩

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
