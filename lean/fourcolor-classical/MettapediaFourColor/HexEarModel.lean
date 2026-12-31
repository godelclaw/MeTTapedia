import MettapediaFourColor.HexEarPoles

/-!
# The nine sites form branches of an actual minor
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexEar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region RimWord RingCut
variable {W : Type} {H : SimpleGraph W} {A B L R : Set W} {z z' : Fin 6 → W} {x y : W}

/-- Data shared by one and two slides. The hidden side C contains the
opposite tip and its interior. In the two-slide case C also contains
the vertex folded onto site three. -/
structure Frame (H : SimpleGraph W) (A B C D : Set W) (z z' : Fin 6 → W) : Prop where
  first : Fence H C A z
  second : Fence H D B z'
  hidden : insert (z' 0) B ⊆ C
  join : H.Adj (z 0) (z' 0)

variable {C D : Set W}

theorem Frame.hold (e : Frame H A B C D z z') (i) : z i ∈ kept B z' :=
  fun h => (e.first.outside i).1 (e.hidden h)

theorem Seam.frame (e : Seam H A B z z') :
    Frame H A B (insert (z' 0) B) (insert (z 0) A) z z' :=
  ⟨e.first,e.second,Set.Subset.rfl,e.join⟩

variable (e : Frame H A B C D z z') (p : Poles H B z' L R)

include e p

omit e in
theorem Poles.rim_only {i} (m : x ∈ branches z z' L R i)
    (k : x ∈ kept B z') : ∃ j, rim j = i ∧ z j = x := by
  rcases roles i with ⟨j,rfl⟩|rfl|rfl|rfl
  · rw [at_rim] at m
    exact ⟨j,rfl,Eq.symm m⟩
  · exact (k (.inl m)).elim
  · exact (k (.inr (p.left m))).elim
  · exact (k (.inr (p.right m))).elim

theorem Frame.blocks : Branches H (branches z z' L R) := by
  obtain ⟨a,u,b,v,_⟩ := p.link
  have special : z' 0 ∉ B := (e.second.outside 0).2
  have internal {x : W} {i j : N} (t : x ∈ branches z z' L R i)
      (w : x ∈ branches z z' L R j) (n : x ∉ kept B z') : i = j := by
    have low {r} (s : x ∈ branches z z' L R r) : r = 6 ∨ r = 7 ∨ r = 8 := by
      rcases roles r with ⟨j,rfl⟩|z
      · rw [at_rim] at s
        exact (n ((show x = z j from s).symm ▸ e.hold j)).elim
      exact z
    rcases low t with rfl|rfl|rfl <;> rcases low w with rfl|rfl|rfl
    · rfl
    · exact (special ((show x = z' 0 from t) ▸ p.left w)).elim
    · exact (special ((show x = z' 0 from t) ▸ p.right w)).elim
    · exact (special ((show x = z' 0 from w) ▸ p.left t)).elim
    · rfl
    · exact (Set.disjoint_left.mp p.apart t w).elim
    · exact (special ((show x = z' 0 from w) ▸ p.right t)).elim
    · exact (Set.disjoint_left.mp p.apart w t).elim
    · rfl
  constructor
  · intro i
    rcases roles i with ⟨j,rfl⟩|rfl|rfl|rfl
    · rw [at_rim]; exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
    · exact ⟨a,u⟩
    · exact ⟨b,v⟩
  · intro i
    rcases roles i with ⟨j,rfl⟩|rfl|rfl|rfl
    · rw [at_rim]; exact singleton_solid H _
    · exact singleton_solid H _
    · exact p.solidL
    · exact p.solidR
  intro i j x t w
  by_cases k : x ∈ kept B z'
  · obtain ⟨i,rfl,a⟩ := p.rim_only t k
    obtain ⟨j,rfl,b⟩ := p.rim_only w k
    exact congrArg rim (e.first.dist (a.trans b.symm))
  exact internal t w k

theorem Frame.strict [Finite W] (n : 3 ≤ B.ncard) :
    ∃ b, b ∉ kept B z' ∧ ∀ i, branches z z' L R i ≠ {b} := by
  obtain ⟨b,g,l,r⟩ := p.spare n
  refine ⟨b,fun h => h (.inr g),?_⟩
  intro i k
  rcases roles i with ⟨j,rfl⟩|rfl|rfl|rfl
  · rw [at_rim] at k
    exact e.hold j (.inr ((Set.singleton_injective k).symm ▸ g))
  · have eq : z' 0 = b := Set.singleton_injective k
    exact (e.second.outside 0).2 (eq.symm ▸ g)
  · exact l k
  · exact r k

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
