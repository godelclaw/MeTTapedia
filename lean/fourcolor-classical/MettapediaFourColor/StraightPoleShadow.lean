import MettapediaFourColor.StraightPoleOuter

/-!
# A unique large face across the outer pair
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

/-- Distinct companions at this face cannot approach within three steps. -/
def ApartAt (G : SimpleGraph W) [G.LocallyFinite] (v : W) :=
  ∀ a b, PartnerOf G v a → PartnerOf G v b →
    (∃ t : G.Walk a b, t.length ≤ 3) → a = b

def Shadow (G : SimpleGraph W) [G.LocallyFinite] (v p w : W) :=
  PartnerOf G v w ∧ ∀ z, Outside G v p z → z = w ∨ G.Adj w z

variable (cov : Covered G) (apart : ApartAt G v)
omit [Finite W] in
theorem outer_light (vp : G.Adj v p) (dp : G.degree p = 5)
    (a : Outside G v p x) (cover : Covered G) :
    ∃ z, PartnerOf G v z ∧ (x = z ∨ G.Adj z x) := by
  by_cases low : G.degree x ≤ 6
  · obtain ⟨z,e,h⟩ := cover dp a.1 low
    exact ⟨z,⟨fun eq => a.2.2 (eq.symm ▸ e.symm),h,
      .cons vp (.cons a.1 (.cons e .nil)),by simp⟩,.inr e.symm⟩
  exact ⟨x,⟨a.2.1.symm,Nat.lt_of_not_ge low,.cons vp (.cons a.1 .nil),by simp⟩,.inl rfl⟩

include apart
omit [Finite W] in
theorem same_shadow (u : PartnerOf G v p) (t : PartnerOf G v q)
    (a : x = p ∨ G.Adj p x) (b : y = q ∨ G.Adj q y)
    (link : x = y ∨ G.Adj x y) : p = q := by
  apply apart _ _ u t
  have one : ∃ w : G.Walk p x, w.length ≤ 1 := by
    rcases a with rfl|e
    · exact ⟨.nil,by simp⟩
    exact ⟨.cons e .nil,by simp⟩
  have last : ∃ w : G.Walk x q, w.length ≤ 2 := by
    rcases link with rfl|e <;> rcases b with rfl|f
    · exact ⟨.nil,by simp⟩
    · exact ⟨.cons f.symm .nil,by simp⟩
    · exact ⟨.cons e .nil,by simp⟩
    exact ⟨.cons e (.cons f.symm .nil),by simp⟩
  obtain ⟨m,l⟩ := one
  obtain ⟨n,k⟩ := last
  exact ⟨m.append n,by rw [Walk.length_append]; omega⟩

include geo
theorem shadow_extend (cover : Covered G) (vp : G.Adj v p) (dp : G.degree p = 5)
    (a : Outside G v p x) (t : PartnerOf G v w) (h : x = w ∨ G.Adj w x) :
    Shadow G v p w := by
  refine ⟨t,fun z b => ?_⟩
  obtain ⟨u,i,j⟩ := outer_light vp dp b cover
  exact same_shadow apart i t j h (outer_close geo dp vp b a) ▸ j

theorem shadow_next (cover : Covered G) (vp : G.Adj v p) (vq : G.Adj v q)
    (dp : G.degree p = 5) (dq : G.degree q = 5) (pq : G.Adj p q)
    (s : Shadow G v p w) : Shadow G v q w := by
  obtain ⟨i,a,b⟩ := outer_edge geo dp vp pq vq
  exact shadow_extend geo apart cover vq dq b s.1 (s.2 i a)

end
end FourColor.Augment.Local.Straight.Surround
