import MettapediaFourColor.HexBeltGeometry
import MettapediaFourColor.LocalPortRollingAcross

/-!
# The alternating track has two marked edges at every incident triangle

The input gives only positive adjacencies on twelve distinct vertices.
Faciality of triangles exhausts the two third vertices on a marked edge.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexBelt
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open SimpleGraphDartRotation
variable {W : Type} {H : SimpleGraph W} {K : Set W} {X Y : Fin 6 → W}
structure Track (H : SimpleGraph W) (X Y : Fin 6 → W) : Prop where
  inj : Function.Injective X
  out : Function.Injective Y
  ne : ∀ i j, X i ≠ Y j
  inner : ∀ i, H.Adj (X i) (X (i+1))
  outer : ∀ i, H.Adj (Y i) (Y (i+1))
  left : ∀ i, H.Adj (X i) (Y i)
  right : ∀ i, H.Adj (X (i+1)) (Y i)

def Cross (X Y : Fin 6 → W) (u v : W) :=
  ∃ i, (u = X i ∨ u = X (i+1)) ∧ v = Y i

def Mark (X Y : Fin 6 → W) (u v : W) :=
  Cross X Y u v ∨ Cross X Y v u

theorem reverse (u v : W) : Mark X Y u v ↔ Mark X Y v u := or_comm

variable (s : Track H X Y)
include s

theorem Track.x (i j : Fin 6) : ¬ Mark X Y (X i) (X j) := by
  rintro (⟨k,_,e⟩|⟨k,_,e⟩)
  · exact s.ne j k e
  exact s.ne i k e

theorem Track.y (i j : Fin 6) : ¬ Mark X Y (Y i) (Y j) := by
  rintro (⟨k,e|e,_⟩|⟨k,e|e,_⟩) <;> exact s.ne _ _ e.symm

variable [H.LocallyFinite] {R : Data H} (geo : WheelGeometricDomain.Data R)
include geo

theorem Track.paired {u v z : W} (m : Cross X Y u v)
    (a : H.Adj u z) (b : H.Adj v z) : Mark X Y v z ↔ ¬ Mark X Y z u := by
  obtain ⟨i,h,rfl⟩ := m
  rcases h with rfl|rfl
  · have l : H.Adj (X i) (Y (i-1)) := by simpa using s.right (i-1)
    have r : H.Adj (Y i) (Y (i-1)) := by simpa using (s.outer (i-1)).symm
    by_cases c : X (i+1) = z
    · subst z
      exact iff_of_true (.inr ⟨i,.inr rfl,rfl⟩) (s.x _ _)
    obtain rfl := Rolling.unique_other geo (s.left i) (s.inner i) (s.right i).symm
      l r (s.ne _ _) a b c
    exact iff_of_false (s.y _ _) (not_not.mpr (.inr ⟨i-1,.inr (by simp),rfl⟩))
  by_cases c : X i = z
  · subst z
    exact iff_of_true (.inr ⟨i,.inl rfl,rfl⟩) (s.x _ _)
  obtain rfl := Rolling.unique_other geo (s.right i) (s.inner i).symm (s.left i).symm
    (s.left (i+1)) (s.outer i) (s.ne _ _) a b c
  exact iff_of_false (s.y _ _) (not_not.mpr (.inr ⟨i+1,.inl rfl,rfl⟩))

theorem Track.two {u v z : W} (m : Mark X Y u v)
    (a : H.Adj u z) (b : H.Adj v z) : Mark X Y v z ↔ ¬ Mark X Y z u := by
  rcases m with m|m
  · exact s.paired geo m a b
  rw [reverse v z, reverse z u]
  exact (iff_not_comm.mp (s.paired geo m b a))

end
end FourColor.Augment.Local.Port.Dual.Moment.HexBelt
