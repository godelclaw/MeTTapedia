import MettapediaFourColor.StraightAcross

/-!
# Reading both sides at the five-valent end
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

variable {x y b l r : V}

theorem Pair.flip (s : Pair G x y l r) : Pair G y x l r :=
  ⟨⟨s.left.2,s.left.1⟩,⟨s.right.2,s.right.1⟩,s.ne,s.gap,fun _ e => s.all _ ⟨e.2,e.1⟩⟩

theorem Pair.swap (s : Pair G x y l r) : Pair G x y r l :=
  ⟨s.right,s.left,s.ne.symm,fun h => s.gap h.symm,fun _ e => (s.all _ e).symm⟩

variable [Finite V] [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R)

include geo in
theorem start_five (five : G.degree x = 5) (first : G.Adj x y)
    (pair : Pair G x y l r) (last : G.Adj x b)
    (different : y ≠ b) (no : ¬ G.Adj y b) :
    ∃ z, Flank G x b z ∧ z ≠ y ∧
      (G.Adj l z ∨ G.Adj r z) ∧
      (∀ u, G.Adj x u → u = y ∨ u = l ∨ u = r ∨ u = z ∨ u = b) := by
  obtain ⟨f,rim,rfl⟩ := RimAt.around geo five first
  obtain ⟨i,rfl⟩ := rim.covers last
  have far : i ≠ 0 := fun h => different (congrArg f h.symm)
  have miss := (rim_adj geo rim 0 i).not.mp no
  have op : i = 2 ∨ i = 3 :=
    (show ∀ j : Fin 5, j ≠ 0 → ¬ (0 + 1 = j ∨ j + 1 = 0) → j = 2 ∨ j = 3
      by decide) i far miss
  let j : Fin 5 := -i
  have links : (i + 1 = j ∨ j + 1 = i) ∧ j ≠ 0 ∧
      (∃ h : Fin 5, (0 + 1 = h ∨ h + 1 = 0) ∧ (h + 1 = j ∨ j + 1 = h)) ∧
      (∀ k : Fin 5, k = 0 ∨ (0 + 1 = k ∨ k + 1 = 0) ∨ k = j ∨ k = i) := by
    unfold j
    rcases op with rfl|rfl <;> decide
  obtain ⟨e,d,⟨h,near,meet⟩,cover⟩ := links
  have ends (k) (a : (0 : Fin 5) + 1 = k ∨ k + 1 = 0) :=
    pair.all (f k) ⟨rim.spoke k,(rim_adj geo rim 0 k).mpr a⟩
  refine ⟨f j,⟨rim.spoke j,(rim_adj geo rim i j).mpr e⟩,rim.dist.ne d,?_,?_⟩
  · have a := (rim_adj geo rim h j).mpr meet
    exact (ends h near).imp (fun eq => by rwa [← eq]) (fun eq => by rwa [← eq])
  intro u a
  obtain ⟨k,rfl⟩ := rim.covers a
  rcases cover k with u|u|u|u
  · exact .inl (congrArg f u)
  · exact (ends k u).elim (fun w => .inr (.inl w)) (fun w => .inr (.inr (.inl w)))
  · exact .inr (.inr (.inr (.inl (congrArg f u))))
  exact .inr (.inr (.inr (.inr (congrArg f u))))

end
end FourColor.Augment.Local.Straight
