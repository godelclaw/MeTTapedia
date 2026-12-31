import MettapediaFourColor.ShoreRibbon

/-!
# Extending two disjoint connected interiors until they touch
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.RingCut
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
variable {W : Type} {H : SimpleGraph W} {R : Data H}
  {A B : Set W} {x y u v : W} {k : ℕ} [NeZero k] {z : Fin k → W}

theorem grow [Finite W] {L R : Set W} (s : Solid H A) (l : Solid H L)
    (u : L ⊆ A) (v : R ⊆ A) (k : Disjoint L R)
    (n : L.Nonempty) (m : R.Nonempty) :
    ∃ B, L ⊆ B ∧ B ⊆ A ∧ Disjoint B R ∧ Solid H B ∧ Meets H B R := by
  let : Fintype W := Fintype.ofFinite _
  let good (B : Set W) := L ⊆ B ∧ B ⊆ A ∧ Disjoint B R ∧ Solid H B
  let all := Finset.univ.filter good
  have mem (B) : B ∈ all ↔ good B := by simp [all]
  obtain ⟨B,h,maximal⟩ := all.exists_max_image Set.ncard
    ⟨L,(mem _).mpr ⟨Set.Subset.rfl,u,k,l⟩⟩
  obtain ⟨a,b,c,d⟩ := (mem _).mp h
  refine ⟨B,a,b,c,d,?_⟩
  by_contra no
  have closed : ∀ ⦃i j⦄, i ∈ A → j ∈ A → H.Adj i j → i ∈ B → j ∈ B := by
    intro i j _ g e k
    by_contra off
    have jR : j ∉ R := fun t => no ⟨_,k,_,t,e⟩
    have bigger : B ∪ {j} ∈ all := by
      refine (mem _).mpr ⟨a.trans Set.subset_union_left,
        Set.union_subset b (Set.singleton_subset_iff.mpr g),?_,
        d.union (singleton_solid H _) k rfl e⟩
      rw [Set.disjoint_left]
      rintro _ (p|rfl) h
      · exact Set.disjoint_left.mp c p h
      · exact jR h
    exact (Nat.not_lt.mpr (maximal _ bigger)) (Set.ncard_lt_ncard
      ⟨Set.subset_union_left,fun f => off (f (.inr rfl))⟩)
  obtain ⟨i,g⟩ := n
  obtain ⟨j,f⟩ := m
  exact Set.disjoint_left.mp c (s (· ∈ B) closed (u g) (v f) (a g)) f

theorem overlap {L R : Set W} (l : Solid H L) (r : Solid H R)
    (h : x ∈ L) (k : x ∈ R) : Solid H (L ∪ R) := by
  intro t step i j a b
  have left := l t (fun _ _ g k => step (Or.inl g) (Or.inl k))
  have right := r t (fun _ _ g k => step (Or.inr g) (Or.inr k))
  rcases a with a|a <;> rcases b with b|b
  · exact left a b
  · exact fun p => right k b (left a h p)
  · exact fun p => left h b (right a k p)
  · exact right a b

end
end FourColor.Augment.Local.Port.Dual.Moment.RingCut
