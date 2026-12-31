import MettapediaFourColor.HexLayerDisk

/-!
# A single request places equal names on the new seven-cycle
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexLayer
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open SimpleGraphDartRotation Region RimWord RingCut HexEar
variable {W : Type} {H : SimpleGraph W} {A B : Set W} {z y : Fin 6 → W} {v u : W}
  {ρ : Data H}

/-- Contract a two-edge path through a concealed vertex. The two
endpoints must be nonadjacent wherever the colouring is retained. -/
theorem tie [Finite W] (small : Supply H) (conn : H.Connected)
    {w : W} (a : H.Adj v u) (b : H.Adj u w) (n : ¬ H.Adj v w)
    (m : u ∈ B) :
    ∃ p, Vertex.Proper (erase H (· ∈ B)) p ∧ p v = p w := by
  classical
  let f x := if x = v ∨ x = w then u else x
  have vu : f v = u := ite_eq_left (.inl rfl)
  have wu : f w = u := ite_eq_left (.inr rfl)
  have uu : f u = u := by simp [f]
  have pc : Pieces H f := by
    intro i
    by_cases h : i = u
    · subst i
      change Solid H {v | f v = u}
      have eq : {x | f x = u} = ({v} ∪ {u}) ∪ {w} := by
        ext t
        change f t = u ↔ _
        simp [f]
        grind
      rw [eq]
      exact ((singleton_solid H v).union (singleton_solid H u) rfl rfl a).union
        (singleton_solid H w) (.inr rfl) rfl b
    intro t _ x y g k l
    have eq {x} (e : f x = i) : x = i := by
      unfold f at e
      split_ifs at e
      · exact (h e.symm).elim
      exact e
    rw [eq k,← eq g]
    exact l
  obtain ⟨p,hp⟩ := small.quotient conn pc ⟨(v,u),a⟩ (vu.trans uu.symm)
  refine ⟨p,?_,hp.same pc (vu.trans wu.symm)⟩
  rintro x y ⟨xB,yB,e⟩ d
  have eq := (hp e).mp d
  have lx : x ≠ u := fun h => xB (h.symm ▸ m)
  have ly : y ≠ u := fun h => yB (h.symm ▸ m)
  unfold f at eq
  split_ifs at eq with g k k
  · rcases g with rfl|rfl <;> rcases k with rfl|rfl <;>
      first | exact e.ne rfl | exact n e | exact n e.symm
  · exact ly eq.symm
  · exact lx eq
  exact e.ne eq

theorem Strip.tie [Finite W] (s : Strip H A B z y) (small : Supply H)
    (conn : H.Connected) :
    ∃ p, Vertex.Proper (erase H (· ∈ base B z)) p ∧ p (y 1) = p (z 5) := by
  refine HexLayer.tie small conn (s.right 0).symm (s.cut.rim 5).symm ?_ (.inr ⟨0,by decide,rfl⟩)
  intro h
  exact (by decide : ¬ ((5 : Fin 6) = 1 ∨ (1 : Fin 6) = 5 + 1)) ((s.hits 1 5).mp h.symm)

end
end FourColor.Augment.Local.Port.Dual.Moment.HexLayer
