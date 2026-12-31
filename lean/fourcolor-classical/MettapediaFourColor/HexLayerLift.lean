import MettapediaFourColor.HexLayerDisk

/-!
# Restoring all three sites on a single exterior colouring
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

/-- The suffix of the old rim is retained. The other three names
avoid their neighbours on both the old and new paths. -/
abbrev Fits (t : Word 7) (w : Word 6) :=
  w 3 = t 4 ∧ w 4 = t 5 ∧ w 5 = t 6 ∧
  (∀ i, w i ≠ w (i + 1)) ∧
  w 0 ≠ t 0 ∧ w 0 ≠ t 1 ∧ w 1 ≠ t 1 ∧ w 1 ≠ t 2 ∧ w 2 ≠ t 2 ∧ w 2 ≠ t 3

theorem Strip.lift (s : Strip H A B z y) (t : Three H A z)
    {w : Word 6} {p : W → Ink} (h : Vertex.Proper (erase H (· ∈ base B z)) p)
    (b : Fits (p ∘ seven z y) w) : RingCut.Visits (erase H (· ∈ B)) z w := by
  classical
  obtain ⟨e3,e4,e5,ok,g,h0,h1,h2,h3,h4⟩ := b
  let c v := if m : ∃ i, z i = v then w (Classical.choose m) else p v
  have rim (i) : c (z i) = w i := by
    have m : ∃ j, z j = z i := ⟨_,rfl⟩
    unfold c
    rw [dite_eq_left m,s.cut.dist (Classical.choose_spec m)]
  have out {v} (m : v ∈ A) : c v = p v :=
    dite_eq_right (by rintro ⟨i,rfl⟩; exact (s.cut.outside _).1 m)
  have old {v} (m : v ∉ B) (a : v ∉ base B z) : c v = p v := by
    by_cases f : v ∈ A
    · exact out f
    obtain ⟨i,rfl⟩ := s.cut.all _ f m
    rw [rim]
    have n : ¬ i.val < 3 := fun q => a (.inr ⟨i,q,rfl⟩)
    rcases (show ∀ i : Fin 6, ¬ i.val < 3 → i = 3 ∨ i = 4 ∨ i = 5 by
      decide +kernel) i n with rfl|rfl|rfl
    · exact e3
    · exact e4
    exact e5
  have new {u v} (up : u ∈ base B z) (m : u ∉ B) (n : v ∉ B) (a : H.Adj u v) :
      c u ≠ c v := by
    obtain ⟨i,k,rfl⟩ := up.resolve_left m
    rw [rim]
    by_cases d : v ∈ A
    · rw [out d]
      have opts := s.only (t i k) d a
      rcases (show ∀ i : Fin 6, i.val < 3 → i = 0 ∨ i = 1 ∨ i = 2 by
        decide +kernel) i k with rfl|rfl|rfl <;> rcases opts with rfl|rfl
      · exact g
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      exact h4
    obtain ⟨j,rfl⟩ := s.cut.all _ d n
    rw [rim]
    rcases s.cut.chord i j a with rfl|rfl
    · exact ok i
    exact (ok j).symm
  refine ⟨c,?_,funext rim⟩
  rintro u v ⟨m,n,a⟩
  by_cases i : u ∈ base B z
  · exact new i m n a
  by_cases j : v ∈ base B z
  · exact (new j n m a.symm).symm
  rw [old m i,old n j]
  exact h ⟨i,j,a⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.HexLayer
