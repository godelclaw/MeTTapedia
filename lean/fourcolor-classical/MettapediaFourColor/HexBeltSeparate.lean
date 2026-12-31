import MettapediaFourColor.HexBeltTrack
import MettapediaFourColor.LocalPortContourDisk

/-!
# Recovering the two shores from the track alone

Integrate the marked edges mod two. All left vertices then have one
value, all right vertices the other, and no further edge can cross.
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
open GoertzelV24TwoDefectParity

theorem sides (integral : Contour.Integrates H) (m : W → W → Prop)
    (rev : ∀ i j, m i j ↔ m j i)
    (even : ∀ ⦃i j k⦄, m i j → H.Adj i k → H.Adj j k → (m j k ↔ ¬m k i)) :
    ∃ t : W → F2, ∀ ⦃i j⦄, H.Adj i j → (m i j ↔ t i ≠ t j) := by
  let w : W → W → F2 := fun i j => if m i j then 1 else 0
  have eq : ∀ i j, w i j = w j i := by
    intro i j
    simp only [w,rev i j]
  have sum : (1:F2) + 1 = 0 := by decide
  have flat : Contour.Flat H w := by
    intro i j k a b c
    by_cases h : m i j
    · by_cases g : m k i
      · simp [w,h,g,mt (even h c.symm b).mp (not_not.mpr g),sum]
      simp [w,h,g,(even h c.symm b).mpr g,sum]
    by_cases g : m j k
    · simp [w,h,g,(even g a.symm c).mpr h,sum]
    have off : ¬ m k i := fun f => h ((even f b.symm a).mpr g)
    simp [w,h,g,off]
  obtain ⟨t,l⟩ := integral w eq flat
  refine ⟨t,?_⟩
  intro i j e
  have z : t i + t j = 0 ↔ t i = t j :=
    (by decide : ∀ x y : F2, x+y = 0 ↔ x=y) _ _
  rw [ne_eq,← z,l e]
  simp [w]

theorem Track.separate [H.LocallyFinite] {R : Data H}
    (s : Track H X Y) (geo : WheelGeometricDomain.Data R)
    (integral : Contour.Integrates H) : ∃ K, Belt H K X Y := by
  obtain ⟨t,l⟩ := sides integral (Mark X Y) reverse (fun _ _ _ => s.two geo)
  have link (i : Fin 6) : t (X (i+1)) = t (X i) :=
    (not_not.mp (mt (l (s.inner i)).mpr (s.x _ _))).symm
  have stay (i : Fin 6) : t (X i) = t (X 0) := by
    have chain {i : Fin 6} (e : t (X i) = t (X 0)) : t (X (i+1)) = t (X 0) :=
      (link i).trans e
    have h1 := link 0
    have h2 := chain h1
    have h3 := chain h2
    have h4 := chain h3
    have h5 := chain h4
    fin_cases i <;> first | rfl | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
  have away (i : Fin 6) : t (Y i) ≠ t (X 0) :=
    fun e => (l (s.left i)).mp (.inl ⟨i,.inl rfl,rfl⟩) ((stay i).trans e.symm)
  refine ⟨{v | t v = t (X 0)},stay,away,s.inj,s.out,s.inner,s.outer,?_⟩
  intro u v a b
  constructor
  · intro e
    rcases (l e).mpr (fun eq => b (eq.symm.trans a)) with h|⟨j,_,rfl⟩
    · exact h
    exact (away j a).elim
  rintro ⟨i,(rfl|rfl),rfl⟩
  · exact s.left i
  exact s.right i

end
end FourColor.Augment.Local.Port.Dual.Moment.HexBelt
