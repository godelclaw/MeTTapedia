import MettapediaFourColor.LocalPortPushHall
import MettapediaFourColor.LocalPortPushGain

/-!
# An exact cut test for improvement

The sixteen bits belong to one pair of actual fields. Combining
observations of disjoint parts of the cut uses union. Changing
one field generally requires updating the whole table.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Push
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {p q r : W → Ink} {x y u v : W}

theorem shared (A B : Ink → Ink → Prop) :
    (∃ σ : Ink ≃ Ink, (∀ a, ¬A a (σ a)) ∧ ∀ a, ¬B a (σ a)) ↔
      ¬Block (fun a b => A a b ∨ B a b) := by
  rw [← align]
  constructor
  · rintro ⟨σ,l,r⟩
    exact ⟨σ,fun i h => h.elim (l i) (r i)⟩
  rintro ⟨σ,both⟩
  exact ⟨σ,fun i h => both i (.inl h),fun i h => both i (.inr h)⟩

theorem move_table (G : SimpleGraph W) (p q : W → Ink) (S : W → Prop)
    (z : W) (a b : Ink) :
    Table G p q (fun i => S i ∨ i = z) a b ↔
      (∃ i j, S i ∧ ¬ S j ∧ j ≠ z ∧ G.Adj i j ∧ q i = a ∧ p j = b) ∨
      (q z = a ∧ ∃ j, ¬ S j ∧ G.Adj z j ∧ p j = b) := by
  constructor
  · rintro ⟨i,j,h,off,e,w,k⟩
    have away := not_or.mp off
    rcases h with m|rfl
    · exact .inl ⟨i,j,m,away.1,away.2,e,w,k⟩
    exact .inr ⟨w,j,away.1,e,k⟩
  rintro (⟨i,j,m,n,ne,e,w,k⟩|⟨w,j,n,e,k⟩)
  · exact ⟨i,j,.inl m,not_or.mpr ⟨n,ne⟩,e,w,k⟩
  exact ⟨z,j,.inr rfl,not_or.mpr ⟨n,e.ne.symm⟩,e,w,k⟩

open SimpleGraphDartRotation GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {H : SimpleGraph (Face D)} (a : ReadsGraph D H) (g : Geometry K)
  {s : V → F2} {U : Finset V} (state : Narrow K s U)
  {P Q : Face D → Ink} {X Y Z T : Face D}

include sphere a g state in
theorem cut_gain (d : Defect H X Y P) (e : Defect H Z T Q) {S : Face D → Prop}
    (inside : S X) (outside : ¬S Z) (ok : ¬Block (Table H P Q S)) :
    ∃ t, Better K s t := by
  obtain ⟨σ,proper⟩ := (cut_iff d e inside outside).mpr ok
  exact gain_of_tait g state (a.colour sphere g proper)

end
end FourColor.Augment.Local.Port.Dual.Moment.Push
