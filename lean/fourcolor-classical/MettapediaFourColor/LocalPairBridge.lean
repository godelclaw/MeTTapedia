import MettapediaFourColor.LocalPairRelease

/-! # A single shared edge bridges two separated demands -/
namespace FourColor.Augment.Local.Route
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G M B A : SimpleGraph V} {p : V → F2} {x y u v : V}

theorem released_one (edge : M.Adj u v)
    (only : ∀ i j, M.Adj i j ∧ B.Adj i j ↔ s(i, j) = s(u, v)) :
    releasedEnds M B = dot u + dot v := by
  funext i
  have eq : (∃ j, M.Adj i j ∧ B.Adj i j) ↔ i = u ∨ i = v := by
    simp only [only,Sym2.eq_iff]
    grind
  by_cases a : i = u
  · subst i; simp [releasedEnds,dot,eq,edge.ne]
  by_cases b : i = v
  · subst i; simp [releasedEnds,dot,eq,edge.ne.symm]
  simp [releasedEnds,dot,eq,a,b]

variable [Fintype V]

private theorem cancel_pair {r t : V → F2} (h : evenOn A (r + t)) (hr : evenOn A r) :
    evenOn A t := by
  have e : r + r = 0 := funext fun _ => twice _
  simpa only [← add_assoc,e,zero_add] using hr.add h

/-- If the original pair cannot communicate, each new endpoint must be
assigned to a different one of their components. -/
theorem four_iff (split : ¬A.Reachable x y) :
    evenOn A (dot x + dot y + (dot u + dot v)) ↔
      (A.Reachable x u ∧ A.Reachable y v) ∨ (A.Reachable x v ∧ A.Reachable y u) := by
  have left : dot x + dot y + (dot u + dot v) = dot x + dot u + (dot y + dot v) :=
    add_add_add_comm _ _ _ _
  have right : dot x + dot y + (dot u + dot v) = dot x + dot v + (dot y + dot u) := by
    rw [add_comm (dot u),add_add_add_comm]
  constructor
  · intro h
    by_cases a : A.Reachable x u
    · rw [left] at h
      exact .inl ⟨a,even_pair.mp (cancel_pair h (even_pair.mpr a))⟩
    by_cases b : A.Reachable x v
    · rw [right] at h
      exact .inr ⟨b,even_pair.mp (cancel_pair h (even_pair.mpr b))⟩
    have ne {i j : V} (e : ¬A.Reachable i j) : i ≠ j := by
      rintro rfl
      exact e .rfl
    obtain ⟨i,r,n,c⟩ := h.other (x := x) (by simp [dot,ne split,ne a,ne b])
    have off {z : V} (k : ¬A.Reachable x z) : i ≠ z := fun eq => k (eq ▸ r)
    exact (c (by simp [dot,n,off split,off a,off b])).elim
  rintro (⟨a,b⟩|⟨a,b⟩)
  · rw [left]
    exact (even_pair.mpr a).add (even_pair.mpr b)
  rw [right]
  exact (even_pair.mpr a).add (even_pair.mpr b)

variable [DecidableRel G.Adj]

theorem bridge_iff (g : Geometry G) (s : State G M p) (b : Full G B)
    (ne : x ≠ y) (ends : ∀ i, Free M i ↔ i = x ∨ i = y)
    (only : ∀ i j, M.Adj i j ∧ B.Adj i j ↔ s(i, j) = s(u, v))
    (sub : A ≤ G) (split : ¬(A \ B).Reachable x y) :
    (∃ K, Full (G \ B) K ∧ fixes A M K) ↔ A.Adj u v ∧
      (((A \ B).Reachable x u ∧ (A \ B).Reachable y v) ∨
       ((A \ B).Reachable x v ∧ (A \ B).Reachable y u)) := by
  have mark := (only u v).mpr rfl
  have pay : (M ⊓ B ≤ A) ↔ A.Adj u v := by
    refine ⟨fun h => h mark,?_⟩
    intro e i j h
    exact (show s(i, j) ∈ A.edgeSet from (only i j |>.mp h).symm ▸
      (show s(u, v) ∈ A.edgeSet from e))
  rw [release_iff g s b sub,pay,need_pair ne ends,released_one mark.1 only,
    four_iff split]

end
end FourColor.Augment.Local.Route
