import MettapediaFourColor.StraightPoleLoadBound

/-!
# A pentagon with no large neighbour leaves three successive free edges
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

/-- The two sites cannot both see the same large vertex. -/
def FreeEdge (G : SimpleGraph W) [G.LocallyFinite] (p q : W) :=
  ∀ a, G.Adj p a → G.Adj q a → 7 ≤ G.degree a → False

omit [Finite W] in
theorem free_run (F : Fin 5 → Prop) (h : ∀ i, ¬F i → F (i + 2)) :
    ∃ i, F i ∧ F (i + 1) ∧ F (i + 2) := by
  by_cases all : ∀ i, F i
  · exact ⟨0,all _,all _,all _⟩
  push Not at all
  obtain ⟨i,no⟩ := all
  have f : F (i + 3) := by
    by_contra e
    have := h _ e
    rw [(by decide +kernel : ∀ j : Fin 5, j + 3 + 2 = j) i] at this
    exact no this
  by_cases t : F (i + 4)
  · exact ⟨i + 2,h _ no,by rwa [show i + 2 + 1 = i + 3 by abel],
      by rwa [show i + 2 + 2 = i + 4 by abel]⟩
  have b := h _ t
  rw [(by decide +kernel : ∀ j : Fin 5, j + 4 + 2 = j + 1) i] at b
  exact ⟨i + 1,b,by rw [show i + 1 + 1 = i + 2 by abel]; exact h i no,
    by rwa [show i + 1 + 2 = i + 3 by abel]⟩

include geo in
/-- Two disjoint marked edges would give a triangle of large vertices.
The fifth site's large neighbour supplies its third vertex. -/
theorem rim_run (cover : Covered G) (free : NoTriangle G)
    (five : G.degree x = 5) (bare : ¬Touch G x) (d : G.Dart) (hx : d.fst = x) :
    let u := fun i : Fin 5 => WheelNeighborhood.neighbor R d i
    let F := fun i => FreeEdge G (u i) (u (i + 1))
    ∃ i, F i ∧ F (i + 1) ∧ F (i + 2) := by
  subst x
  intro u F
  have link (i) : G.Adj d.fst (u i) := WheelNeighborhood.adjacent R d i
  have cycle := WheelNeighborhood.rim_adj_iff R d geo.triangular geo.cyclic (n := 5)
    five (by decide) geo.triangle_facial
  have edge (i) : G.Adj (u i) (u (i + 1)) := by
    apply (cycle _ _).mpr
    exact .inl (by fin_cases i <;> rfl)
  have skip (i : Fin 5) {z : W} (high : 7 ≤ G.degree z)
      (a : G.Adj (u i) z) (b : G.Adj (u (i + 2)) z) : False := by
    have ne : u i ≠ u (i + 2) := by
      intro e
      exact (by decide +kernel : ∀ j : Fin 5, j ≠ j + 2) i
        (WheelNeighborhood.neighbor_injective R d geo.cyclic (n := 5) five (by decide) e)
    have l := geo.four_cycle_chord _ _ _ _ (link i) a b.symm (link _).symm
      (by intro eq; rw [eq] at five; omega) ne
    have f := (cycle i (i + 2)).mp (l.resolve_left (fun e => bare ⟨_,e,high⟩))
    fin_cases i <;> exact absurd f (by decide +kernel)
  apply free_run F
  intro i no b e₂ e₃ hb
  apply no
  intro a e₀ e₁ ha
  obtain ⟨c,e₄,hc⟩ := sees cover five bare (link (i + 4))
  rw [show i + 2 + 1 = i + 3 by abel] at e₃
  have ab : a ≠ b := fun e => skip i ha e₀ (e.symm ▸ e₂)
  have bc : b ≠ c := by
    rintro rfl
    exact skip (i + 2) hb e₂ (by rwa [show i + 2 + 2 = i + 4 by abel])
  have ac : a ≠ c := by
    rintro rfl
    exact skip (i + 4) ha e₄ (by rwa [(by decide +kernel : ∀ j : Fin 5, j + 4 + 2 = j + 1) i])
  have step₁ : G.Adj (u (i + 1)) (u (i + 2)) := by
    rw [show i + 2 = i + 1 + 1 by abel]
    exact edge _
  have step₃ : G.Adj (u (i + 3)) (u (i + 4)) := by
    rw [show i + 4 = i + 3 + 1 by abel]
    exact edge _
  have step₄ : G.Adj (u (i + 4)) (u i) := by
    simpa only [(by decide +kernel : ∀ j : Fin 5, j + 4 + 1 = j) i] using edge (i + 4)
  exact bc (free a ha b c
    ⟨ab,hb,.cons e₁.symm (.cons step₁ (.cons e₂ .nil)),by simp⟩
    ⟨ac,hc.1,.cons e₀.symm (.cons step₄.symm (.cons e₄ .nil)),by simp⟩
    ⟨.cons e₃.symm (.cons step₃ (.cons e₄ .nil)),by simp⟩)

end
end FourColor.Augment.Local.Straight.Surround
