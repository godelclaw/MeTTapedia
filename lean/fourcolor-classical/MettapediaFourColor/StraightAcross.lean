import MettapediaFourColor.StraightFlanks

/-!
# Continuing along a hexagon with a unique two-step path
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation
open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

open Port.Dual.Moment Fin.NatCast

structure StraightAt (G : SimpleGraph V) (x y z : V) : Prop where
  left : G.Adj x y
  right : G.Adj y z
  diff : x ≠ z
  apart : ¬G.Adj x z
  unique : ∀ t, G.Adj x t → G.Adj z t → t = y

variable {x y z l r s t : V} [Finite V] [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (size : G.degree y = 6)
  (line : StraightAt G x y z) (first : Pair G x y l r) (next : Pair G y z s t)

include geo size line in
theorem position : ∃ f : Fin 6 → V, RimAt R y f ∧ f 0 = x ∧ f 3 = z := by
  obtain ⟨f,rim,start⟩ := RimAt.around geo size line.left.symm
  obtain ⟨i,last⟩ := rim.covers line.right
  have far : i ≠ 0 := fun h => line.diff (start.symm.trans ((congrArg f h.symm).trans last))
  have miss : ¬ (0 + 1 = i ∨ i + 1 = 0) := by
    intro h
    have e := (rim_adj geo rim 0 i).mpr h
    rw [start,last] at e
    exact line.apart e
  have no (j : Fin 6) (u : 0 + 1 = j ∨ j + 1 = 0)
      (v : i + 1 = j ∨ j + 1 = i) : False := by
    have a := (rim_adj geo rim 0 j).mpr u
    have b := (rim_adj geo rim i j).mpr v
    rw [start] at a
    rw [last] at b
    exact (rim.spoke j).ne (line.unique _ a b).symm
  have test : ∀ a : Fin 6, a ≠ 0 → ¬ (0 + 1 = a ∨ a + 1 = 0) →
      (∀ j, 0 + 1 = j ∨ j + 1 = 0 → a + 1 = j ∨ j + 1 = a → False) → a = 3 := by
    decide +kernel
  exact ⟨f,rim,start,(congrArg f (test i far miss no).symm).trans last⟩

include geo size line first next in
theorem across : (G.Adj l s ∨ G.Adj l t) ∧
    ∀ v, G.Adj y v → v = x ∨ v = l ∨ v = r ∨ v = s ∨ v = t ∨ v = z := by
  obtain ⟨f,rim,rfl,rfl⟩ := position geo size line
  have a {i} (h : (0 : Fin 6) + 1 = i ∨ i + 1 = 0) :=
    first.all (f i) ⟨(rim_adj geo rim 0 i).mpr h,rim.spoke i⟩
  have b {i} (h : (3 : Fin 6) + 1 = i ∨ i + 1 = 3) :=
    next.all (f i) ⟨rim.spoke i,(rim_adj geo rim 3 i).mpr h⟩
  constructor
  · obtain ⟨i,e⟩ := rim.covers first.left.2
    have one := first.left.1
    rw [← e] at one
    have choice : i = 1 ∨ i = 5 :=
      (show ∀ j : Fin 6, 0 + 1 = j ∨ j + 1 = 0 → j = 1 ∨ j = 5 by decide)
        i ((rim_adj geo rim 0 i).mp one)
    rw [← e]
    rcases choice with rfl|rfl
    · have h := (rim_adj geo rim 1 2).mpr (by decide)
      exact (b (i := 2) (by decide)).imp (fun d => by rwa [← d]) (fun d => by rwa [← d])
    have h := (rim_adj geo rim 5 4).mpr (by decide)
    exact (b (i := 4) (by decide)).imp (fun d => by rwa [← d]) (fun d => by rwa [← d])
  intro v adj
  obtain ⟨i,rfl⟩ := rim.covers adj
  have list : ∀ j : Fin 6, j = 0 ∨ j = 3 ∨ (0 + 1 = j ∨ j + 1 = 0) ∨
      (3 + 1 = j ∨ j + 1 = 3) := by decide
  rcases list i with h|h|h|h
  · exact .inl (congrArg f h)
  · exact .inr (.inr (.inr (.inr (.inr (congrArg f h)))))
  · exact (a h).elim (fun k => .inr (.inl k)) (fun k => .inr (.inr (.inl k)))
  exact .inr (.inr (.inr ((b h).imp_right Or.inl)))

end
end FourColor.Augment.Local.Straight
