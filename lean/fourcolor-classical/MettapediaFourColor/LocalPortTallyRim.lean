import MettapediaFourColor.LocalPortTallyCycle
import MettapediaFourColor.LocalPortBinaryAttach

/-!
# Five ports with all four colours present
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x i j : W} {p q : W → Ink}
  {a b c d e : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)}


structure Names (a b c d : Ink) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d

namespace Names
variable (n : Names a b c d)
include n

theorem acbd : Names a c b d := ⟨n.ac,n.ab,n.ad,n.bc.symm,n.cd,n.bd⟩
theorem adbc : Names a d b c := ⟨n.ad,n.ab,n.ac,n.bd.symm,n.cd.symm,n.bc⟩
theorem bacd : Names b a c d := ⟨n.ab.symm,n.bc,n.bd,n.ac,n.ad,n.cd⟩
theorem cdab : Names c d a b := ⟨n.cd,n.ac.symm,n.bc.symm,n.ad.symm,n.bd.symm,n.ab⟩
theorem abdc : Names a b d c := ⟨n.ab,n.ad,n.ac,n.bd,n.bc,n.cd.symm⟩
theorem bcad : Names b c a d := n.bacd.acbd
theorem bdac : Names b d a c := n.bacd.adbc

theorem cover (v : Ink) : v = a ∨ v = b ∨ v = c ∨ v = d :=
  (show ∀ x y z u v : Ink, x ≠ y → x ≠ z → x ≠ u → y ≠ z → y ≠ u → z ≠ u →
    v = x ∨ v = y ∨ v = z ∨ v = u by decide +kernel)
    _ _ _ _ _ n.ab n.ac n.ad n.bc n.bd n.cd

end Names

/-- All neighbours of x, in order, and all consecutive edges. -/
structure Ring (G : SimpleGraph W) (x : W) (z : Fin 5 → W) : Prop where
  center : ∀ i, G.Adj x (z i)
  rim : ∀ i, G.Adj (z i) (z (i+1))
  full : ∀ i, G.Adj x i → ∃ j, z j = i

def row (a b c d : Ink) : Fin 5 → Ink := ![a,b,a,c,d]

structure Readout (p : W → Ink) (z : Fin 5 → W) (a b c d : Ink) : Prop extends Names a b c d where
  first : p (z 0) = a
  gap : p (z 1) = b
  second : p (z 2) = a
  left : p (z 3) = c
  right : p (z 4) = d

theorem readout : Readout p z a b c d ↔ Names a b c d ∧ p ∘ z = row a b c d := by
  constructor
  · intro h
    refine ⟨h.toNames,?_⟩
    funext i; fin_cases i
    exacts [h.first,h.gap,h.second,h.left,h.right]
  rintro ⟨n,h⟩
  exact ⟨n,congrFun h 0,congrFun h 1,congrFun h 2,congrFun h 3,congrFun h 4⟩

def tone (x : W) (p : W → Ink) (a : Ink) (i : W) := i ≠ x ∧ p i = a
def sites (x : W) (p : W → Ink) (a b : Ink) (i : W) := i ≠ x ∧ (p i = a ∨ p i = b)

theorem reverse : sites x p a b = sites x p b a := by
  funext i
  simp only [sites,or_comm]

theorem Names.split (h : Names a b c d) (x : W) (p : W → Ink) :
    Split x (sites x p a b) (sites x p c d) where
  left u := u.1 rfl
  right u := u.1 rfl
  apart i k l := by
    rcases k.2 with m|m <;> rcases l.2 with j|j
    exacts [h.ac (m.symm.trans j),h.ad (m.symm.trans j),h.bc (m.symm.trans j),h.bd (m.symm.trans j)]
  full i t k := by
    rcases h.cover (p i) with u|u|u|u
    exacts [(k ⟨t,.inl u⟩).elim,(k ⟨t,.inr u⟩).elim,⟨t,.inl u⟩,⟨t,.inr u⟩]

theorem sparse (ok : Vertex.Proper (holeAt G x) p) (a b : Ink) :
    Sparse G (sites x p a b) := by
  intro i j k ij jk ik m n l
  have h := ok ⟨m.1,n.1,ij⟩
  have f := ok ⟨n.1,l.1,jk⟩
  have g := ok ⟨m.1,l.1,ik⟩
  rcases m.2 with v|v <;> rcases n.2 with w|w <;> rcases l.2 with u|u <;> grind

end
end FourColor.Augment.Local.Port.Vertex.Tally
