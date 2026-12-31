import MettapediaFourColor.HexBeltJoin
import MettapediaFourColor.LocalPortRegionSupply

/-!
# A hexagonal belt is detected by its two rims and their common cut

A right rim vertex sees precisely the two incident left corners
across the cut. In the geometric domain even a single short chord
on the left would create a chordless four-cycle using both sides.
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
structure Belt (H : SimpleGraph W) (K : Set W) (X Y : Fin 6 → W) : Prop where
  l : ∀ i, X i ∈ K
  r : ∀ i, Y i ∉ K
  inj : Function.Injective X
  out : Function.Injective Y
  inner : ∀ i, H.Adj (X i) (X (i+1))
  outer : ∀ i, H.Adj (Y i) (Y (i+1))
  cut : ∀ ⦃u v⦄, u ∈ K → v ∉ K →
    (H.Adj u v ↔ ∃ i, (u = X i ∨ u = X (i+1)) ∧ v = Y i)

variable (s : Belt H K X Y)
include s

theorem Belt.ne (i j : Fin 6) : X i ≠ Y j :=
  fun eq => s.r j (eq ▸ s.l i)

theorem Belt.across (i j : Fin 6) : H.Adj (X i) (Y j) ↔ i = j ∨ i = j+1 := by
  rw [s.cut (s.l _) (s.r _)]
  constructor
  · rintro ⟨k,h,e⟩
    obtain rfl := s.out e
    exact h.imp (fun t => s.inj t) (fun t => s.inj t)
  exact fun h => ⟨j,h.imp (congrArg X) (congrArg X),rfl⟩

theorem Belt.turn : Belt H Kᶜ Y (rot 1 X) := by
  refine ⟨s.r,fun i => not_not.mpr (s.l _),s.out,
    fun _ _ h => add_left_cancel (s.inj h),s.outer,?_,?_⟩
  · intro i
    simpa only [rot,← add_assoc] using s.inner (1+i)
  intro u v l r
  have vK : v ∈ K := by simpa using r
  rw [adj_comm,s.cut vK l]
  constructor
  · rintro ⟨i,(e|e),k⟩
    · exact ⟨i-1,.inr (by simpa [rot] using k),by simpa [rot] using e⟩
    exact ⟨i,.inl k,by simpa only [rot,add_comm 1 i] using e⟩
  rintro ⟨i,(e|e),k⟩
  · exact ⟨i,.inr (by simpa only [rot,add_comm 1 i] using k),e⟩
  exact ⟨i+1,.inl (by simpa only [rot,add_comm 1 i] using k),e⟩

theorem Belt.rotate (j : Fin 6) : Belt H K (rot j X) (rot j Y) := by
  refine ⟨fun _ => s.l _,fun _ => s.r _,fun _ _ h => add_left_cancel (s.inj h),
    fun _ _ h => add_left_cancel (s.out h),?_,?_,?_⟩
  · intro i
    simpa only [rot,← add_assoc] using s.inner (j+i)
  · intro i
    simpa only [rot,← add_assoc] using s.outer (j+i)
  intro u v hu hv
  rw [s.cut hu hv]
  constructor
  · rintro ⟨i,h,k⟩
    exact ⟨i-j,by simpa [rot,← add_assoc] using h,by simpa [rot] using k⟩
  rintro ⟨i,h,k⟩
  exact ⟨j+i,by simpa only [rot,← add_assoc] using h,k⟩

variable [H.LocallyFinite] {R : Data H} (geo : WheelGeometricDomain.Data R)

include geo in
theorem Belt.short : ¬ H.Adj (X 0) (X 2) := by
  intro chord
  have forced := geo.four_cycle_chord _ _ _ _ chord
    ((s.across 2 1).mpr (by decide)) (s.outer 0).symm
    ((s.across 0 0).mpr (by decide)).symm (s.ne 0 1) (s.ne 2 0)
  rw [s.across,s.across] at forced
  exact (by decide : ¬ (((0 : Fin 6) = 1 ∨ (0 : Fin 6) = 1+1) ∨
    ((2 : Fin 6) = 0 ∨ (2 : Fin 6) = 0+1))) forced

include geo in
theorem Belt.long : ¬ H.Adj (X 0) (X 3) := by
  intro chord
  have e := geo.four_cycle_chord _ _ _ _ (s.inner 0)
    (s.inner 1) (s.inner 2) chord.symm
    (s.inj.ne (by decide : (0 : Fin 6) ≠ 2)) (s.inj.ne (by decide : (1 : Fin 6) ≠ 3))
  exact (s.rotate 1).short geo (e.resolve_left (s.short geo))

end
end FourColor.Augment.Local.Port.Dual.Moment.HexBelt
