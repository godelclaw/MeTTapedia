import Mettapedia.Combinatorics.WitnessRigidity.SkipTraceCurrency

/-!
# A selected induced matching with a variable free part
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipEdge
open Finset CrossMass CrossRead SkipLaw SkipTrace
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {x y z : Bits I} {i j : I} {U F : Finset I}
variable {b : Block I} {d : B → Block I} {a c : B} {w m : Bits I → ℝ} {P : Bits I → Prop}
variable {H K : Finset (I × I)} {p q : I × I} {O : Bits I → Finset I}

def Incident (p : I × I) (i : I) := p.1 = i ∨ p.2 = i

structure Induced (G : I → I → Prop) (H : Finset (I × I)) : Prop where
  arc : ∀ p ∈ H, G p.1 p.2
  different : ∀ p ∈ H, p.1 ≠ p.2
  disjoint : ∀ ⦃p⦄, p ∈ H → ∀ ⦃q⦄, q ∈ H → ∀ ⦃i⦄, Incident p i → Incident q i → p = q
  isolated : ∀ ⦃p⦄, p ∈ H → ∀ ⦃q⦄, q ∈ H → ∀ ⦃i j⦄,
    Incident p i → Incident q j → G i j → p = q

theorem Induced.sub (h : Induced G H) (hk : K ⊆ H) : Induced G K where
  arc p hp := h.arc p (hk hp)
  different p hp := h.different p (hk hp)
  disjoint _ hp _ hq := h.disjoint (hk hp) (hk hq)
  isolated _ hp _ hq := h.isolated (hk hp) (hk hq)

def lhs (H : Finset (I × I)) (p : H) := p.val.1
def rhs (H : Finset (I × I)) (p : H) := p.val.2

theorem Induced.pairs (h : Induced G H) : Pairs (lhs H) (rhs H) := by
  refine ⟨?_,?_,?_⟩
  · intro p q he
    exact Subtype.ext (h.disjoint p.property q.property (Or.inl he) (Or.inl rfl))
  · intro p q he
    exact Subtype.ext (h.disjoint p.property q.property (Or.inr he) (Or.inr rfl))
  · intro p q he
    have hh := h.disjoint p.property q.property (Or.inl he) (Or.inr rfl)
    exact h.different _ p.property (he.trans (congrArg Prod.snd hh.symm))

def Clean (G : I → I → Prop) (x : Bits I) (p : I × I) :=
  ∀ i j, Incident p i → G i j → ¬ Incident p j → x j = false

def released (G : I → I → Prop) (H : Finset (I × I))
    (O : Bits I → Finset I) (x : Bits I) :=
  H.filter fun p => p.1 ∉ O x ∧ p.2 ∉ O x ∧ Clean G x p

theorem Induced.ext (h : Induced G H) (hp : p ∈ H)
    (hi : Incident p i) (hg : G i j) (hn : ¬ Incident p j) :
    ∀ q ∈ H, ¬ Incident q j := by
  intro q hq hj
  exact hn ((h.isolated hp hq hi hj hg).symm ▸ hj)

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipEdge
