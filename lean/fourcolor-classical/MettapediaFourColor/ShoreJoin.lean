import MettapediaFourColor.ShoreTable

/-!
# Witnesses on opposite sides of a cut
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Shores
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {K : Set W} {p q r : W → Ink} {a b c d : Ink}

def ColourOn (H : SimpleGraph W) (K : Set W) (q : W → Ink) :=
  ∀ ⦃i j⦄, i ∈ K → j ∈ K → H.Adj i j → q i ≠ q j

structure Side (H : SimpleGraph W) (K : Set W) (q : W → Ink) (a : Ink) : Prop where
  good : ColourOn H K q
  spare : ∀ ⦃i j⦄, i ∈ K → j ∉ K → H.Adj i j → q i ≠ a

abbrev contacts (H : SimpleGraph W) (K : Set W) (p q : W → Ink) :=
  Push.Table H p q (· ∈ K)

theorem Side.matrix (l : Side H K q a) (r : Side H Kᶜ p b) :
    Spare (contacts H K p q) a b where
  row := by
    rintro _ _ ⟨i,j,u,v,h,rfl,_⟩
    exact l.spare u v h
  col := by
    rintro _ _ ⟨i,j,u,v,h,_,rfl⟩
    exact r.spare v (by simpa using u) h.symm

abbrev join (K : Set W) (p q : W → Ink) (σ : Ink ≃ Ink) := Push.splice (· ∈ K) p q σ

theorem join_iff (l : ColourOn H K q) (r : ColourOn H Kᶜ p) (σ : Ink ≃ Ink) :
    Vertex.Proper H (join K p q σ) ↔ ∀ i, ¬ contacts H K p q i (σ i) := by
  constructor
  · rintro ok a ⟨i,j,u,v,h,rfl,t⟩
    exact ok h (by simp [join,Push.splice,u,v,t])
  intro ok i j h
  unfold join Push.splice
  split_ifs with hi hj hj
  · exact σ.injective.ne (l hi hj h)
  · exact fun eq => ok _ ⟨i,j,hi,hj,h,rfl,eq.symm⟩
  · exact fun eq => ok _ ⟨j,i,hj,hi,h.symm,rfl,eq⟩
  exact r hi hj h

theorem pair_iff (l : Side H K q a) (r : Side H Kᶜ p b) :
    (∃ σ, Vertex.Proper H (join K p q σ)) ↔ Escapes (contacts H K p q) a b := by
  simp_rw [join_iff l.good r.good]
  exact (Push.align _).trans (l.matrix r).pairs

theorem stuck_iff (l : Side H K q a) (r : Side H Kᶜ p b) :
    (¬ ∃ σ, Vertex.Proper H (join K p q σ)) ↔
    Crowded (contacts H K p q) b ∨ Crowded (flip (contacts H K p q)) a := by
  simp_rw [join_iff l.good r.good]
  rw [Push.align,not_not]
  exact (l.matrix r).crowded

end
end FourColor.Augment.Local.Port.Dual.Moment.Shores
