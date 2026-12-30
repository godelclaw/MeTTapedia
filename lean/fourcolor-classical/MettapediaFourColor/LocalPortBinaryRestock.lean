import MettapediaFourColor.LocalPortBinaryForkMass

/-!
# Putting both names back with one shared constraint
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

abbrev away2 (G : SimpleGraph W) (x y : W) := holeAt (holeAt G y) x

/-- All four exterior neighbours of each endpoint, in order. -/
structure PairPatch (G : SimpleGraph W) (x y : W) (z : Fin 6 → W) : Prop where
  edge : G.Adj x y
  first : ∀ p : W → Ink, ∀ c, avoid (holeAt G y) x p c ↔ arc true (p ∘ z) c
  second : ∀ p : W → Ink, ∀ c, avoid (holeAt G x) y p c ↔ arc false (p ∘ z) c
  free : ∀ i, z i ≠ x ∧ z i ≠ y
  ring : ∀ i, (away2 G x y).Adj (z i) (z (i+1))
  divides : Divides (away2 G x y) z

variable (f : PairPatch G x y z) [Finite W]
include f

theorem PairPatch.write (cl : Moment.Closed (away2 G x y) S) (hp : p ∈ S) (a b : Ink) :
    ∃ q ∈ S, q x = a ∧ q y = b ∧ q ∘ z = p ∘ z := by
  classical
  let r := Function.update p x a
  have hr : r ∈ S := (at_site (G := holeAt G y) (I := (· = x)) cl (x := x) rfl p a).mpr hp
  rw [away2,swap] at cl
  refine ⟨Function.update r y b,
    (at_site (G := holeAt G x) (I := (· = y)) cl (x := y) rfl r b).mpr hr,?_,
    Function.update_self _ _ _,?_⟩
  · rw [Function.update_of_ne f.edge.ne]
    exact Function.update_self _ _ _
  funext i
  simp [r,(f.free i).1,(f.free i).2]

omit [Finite W] in
theorem PairPatch.complete (ok : Vertex.Proper (away2 G x y) p)
    (first : arc true (p ∘ z) (p x)) (second : arc false (p ∘ z) (p y))
    (diff : p x ≠ p y) : Vertex.Proper G p := by
  have good := (attach (G := holeAt G y) ok).mpr ((f.first _ _).mpr first)
  apply (attach good).mpr
  intro i e
  by_cases a : i = x
  · subst i
    exact diff.symm
  exact (f.second p _).mpr second _ ⟨f.edge.ne.symm,a,e⟩

theorem PairPatch.measure (cl : Moment.Closed (away2 G x y) S)
    (miss : ∀ q ∈ S, ¬ Vertex.Proper G q) :
    ∃ u, Profile S z u := by
  refine profile f.divides cl (fun p hp i => cl.good p hp (f.ring i)) ?_
  rintro p hp ⟨a,b,ab,h₀,h₁,h₂,h₃,k₃,k₄,k₅,k₀⟩
  obtain ⟨q,hq,e,d,w⟩ := f.write cl hp a b
  apply miss _ hq
  apply f.complete (cl.good _ hq)
  · rw [e,w]
    exact ⟨h₀,h₁,h₂,h₃⟩
  · rw [d,w]
    exact ⟨k₃,k₄,k₅,k₀⟩
  rwa [e,d]

/-- Every surviving choice of the same punctured family is counted,
including assignments at isolated vertices. -/
theorem PairPatch.split (cl : Moment.Closed (away2 G x y) S)
    (miss : ∀ q ∈ S, ¬ Vertex.Proper G q) :
    ∃ u, Profile S z u ∧ 2 * ((keep (holeAt G y) S).card : ℤ) = 5 * u ∧
      2 * ((keep (holeAt G x) S).card : ℤ) = 5 * u := by
  obtain ⟨u,m⟩ := f.measure cl miss
  refine ⟨u,m,one (G := holeAt G y) cl m true (fun p _ => f.first p),?_⟩
  rw [away2,swap] at cl
  exact one (G := holeAt G x) cl m false (fun p _ => f.second p)

end Restore

end
end FourColor.Augment.Local.Port.Vertex.Binary
