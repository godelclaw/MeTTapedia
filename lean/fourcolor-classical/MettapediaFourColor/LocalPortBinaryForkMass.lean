import MettapediaFourColor.LocalPortBinaryAttach

/-!
# Double counting at a common pentagon
-/
namespace FourColor.Augment.Local.Port.Vertex.Binary
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

namespace Restore
variable {K G : SimpleGraph W} {S T : Finset (W → Ink)} {z : Fin 6 → W} {w : Word 6}
  {x y t : W} {I : W → Prop}

attribute [local instance] Classical.propDecidable

/-- In a two-hole graph, a common pentagon has three surviving
neighbours. Its middle neighbour sees the other two. -/
structure Fork (K : SimpleGraph W) (x i j t : W) : Prop where
  row : ∀ a, K.Adj x a ↔ a = i ∨ a = t ∨ a = j
  left : K.Adj i t
  right : K.Adj t j

variable {i j : W} {u : ℤ}

private theorem half (a b c : Ink) (ab : a ≠ b) (bc : b ≠ c) :
    (∑ v : Ink, if v ≠ a ∧ v ≠ b ∧ v ≠ c then 2 - eqFee a c else 0) = 2 := by
  rw [← Moment.Triangle.four_eq]
  exact (show ∀ a b c : Ink, a ≠ b → b ≠ c →
    (Moment.Triangle.four fun v => if v ≠ a ∧ v ≠ b ∧ v ≠ c then 2 - eqFee a c else 0) = 2
    by decide +kernel) _ _ _ ab bc

theorem Fork.cost (f : Fork K x i j t) (ok : Vertex.Proper (holeAt K x) p) :
    (∑ a, if avoid K x p a then 2 - eqFee (p i) (p j) else 0) = 2 := by
  have xi : K.Adj x i := (f.row i).mpr (Or.inl rfl)
  have xj : K.Adj x j := (f.row j).mpr (.inr (.inr rfl))
  have xt : K.Adj x t := (f.row t).mpr (.inr (.inl rfl))
  have can (a : Ink) : avoid K x p a ↔ a ≠ p i ∧ a ≠ p t ∧ a ≠ p j := by
    refine ⟨fun h => ⟨h _ xi,h _ xt,h _ xj⟩,?_⟩
    rintro ⟨hi,ht,hj⟩ v hv
    rcases (f.row _).mp hv with rfl|rfl|rfl <;> assumption
  simp only [can]
  exact half _ _ _ (ok ⟨xi.ne.symm,xt.ne.symm,f.left⟩)
    (ok ⟨xt.ne.symm,xj.ne.symm,f.right⟩)

/-- Count a forced choice twice and each of two possible choices
once. This counts the original fields with a constant multiplier. -/
theorem Fork.total [Finite W] (f : Fork K x i j t)
    (cl : Moment.Closed (holeAt K x) S) :
    (S.card : ℤ) = 4 * (keep K S).card - 2 * ∑ p ∈ keep K S, eqFee (p i) (p j) := by
  have xi := ((f.row i).mpr (.inl rfl)).ne.symm
  have xj := ((f.row j).mpr (.inr (.inr rfl))).ne.symm
  have e := integrate cl (fun p => 2 - eqFee (p i) (p j)) (fun p q h => by rw [h i xi,h j xj])
  rw [Finset.sum_congr rfl fun p hp => f.cost (cl.good p hp),Finset.sum_sub_distrib] at e
  simp only [Finset.sum_const,nsmul_eq_mul] at e
  omega

theorem two_sides (m : Profile S z u) {i j : W}
    (which : (i = z 1 ∧ j = z 5) ∨ (i = z 2 ∧ j = z 4)) :
    (∑ p ∈ S, eqFee (p i) (p j)) = 7 * u := by
  rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact m.equal_sides
  have fee : average (flag 1024) = 7 := by decide +kernel
  have g (p : W → Ink) : eqFee (p (z 2)) (p (z 4)) =
      flag 1024 (Six.signature (p ∘ z)) := (marks (p ∘ z)).2.2.2.2.2.1.symm
  simp_rw [g]
  rw [m.read,fee]

theorem Fork.three [Finite W] (f : Fork K x i j t) (cl : Moment.Closed (holeAt K x) S)
    (m : Profile (keep K S) z u)
    (which : (i = z 1 ∧ j = z 5) ∨ (i = z 2 ∧ j = z 4)) :
    (S.card : ℤ) = 58 * u := by
  rw [f.total cl,two_sides m which,m.size]
  ring

end Restore

end
end FourColor.Augment.Local.Port.Vertex.Binary
