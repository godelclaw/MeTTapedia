import MettapediaFourColor.StraightTriadShift

/-!
# Every pentagon in the trimmed set can receive a reserve label
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Singles
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b k x h e c f : W} {S T U : Finset W} {F : W → W}

namespace Flower

variable {f g : ↥T → Place G} {q r : ↥T}

omit [Fintype W] in
theorem Visits.next (visit : Visits G F T f q)
    {v : Σ h : W, Fin (G.degree h - 6)} (slot : f r = .inl v) (can : send G F q.val v.1) :
    Visits G F T f r := by
  classical
  by_contra outside
  obtain ⟨g, path, i, start⟩ := visit
  have same := (untouched r outside path).trans slot
  have one : Shift G F T g (g ∘ Equiv.swap q r) := ⟨q, r, i, v, start, same, can, rfl⟩
  exact outside ⟨_, Relation.ReflTransGen.tail path one, i, by simp [start]⟩

/-- All twelve extra places belong to the reached set. Every place
at a high vertex requested by this set also belongs to it. -/
theorem reachable (s : Tight G F T) (state : Arrangement G F T f)
    (q : ↥T) : Visits G F T f q := by
  classical
  let A := Finset.univ.filter (Visits G F T f)
  let U := A.image Subtype.val
  have same : U.card = A.card := Finset.card_image_of_injective A Subtype.val_injective
  have inside : U ⊆ T := by
    intro x m
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp m
    exact u.property
  have sub : places G F U ⊆ A.image f := by
    intro slot m
    have incl : places G F U ⊆ places G F T := by
      intro y my
      rcases Finset.mem_disjSum.mp my with ⟨v, mv, rfl⟩ | ⟨i, mi, rfl⟩
      · exact Finset.inl_mem_disjSum.mpr (Finset.sigma_mono (active_subset inside)
          (fun _ => Finset.Subset.refl _) mv)
      exact Finset.inr_mem_disjSum.mpr mi
    obtain ⟨r, hr⟩ := state.covers slot (incl m)
    refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hr⟩
    rcases slot with v | i
    · obtain ⟨_, a, ma, can⟩ :=
        is_active.mp (Finset.mem_sigma.mp (Finset.inl_mem_disjSum.mp m)).1
      obtain ⟨u, mu, rfl⟩ := Finset.mem_image.mp ma
      exact Visits.next (Finset.mem_filter.mp mu).2 hr can
    exact ⟨f, .refl, i, hr⟩
  have count := Finset.card_le_card sub
  rw [places, Finset.card_disjSum, seats_card, Finset.card_univ, Fintype.card_fin,
    Finset.card_image_of_injective _ state.inj, ← same] at count
  have all : U = T := by
    refine Finset.eq_of_subset_of_card_le inside ?_
    by_contra! less
    have := s.proper U inside less
    omega
  have here : q.val ∈ U := by rw [all]; exact q.property
  obtain ⟨a, ma, eq⟩ := Finset.mem_image.mp here
  exact Subtype.ext eq ▸ (Finset.mem_filter.mp ma).2

/-- One can prescribe the new owner of any ordinary place. -/
theorem occupy (s : Tight G F T) (state : Arrangement G F T f)
    (q : ↥T) (h : W) (j : Fin (G.degree h - 6)) (req : send G F q.val h) :
    ∃ g, Walk G F T f g ∧ Arrangement G F T g ∧ g q = .inl ⟨h, j⟩ ∧ Walk G F T g f := by
  classical
  obtain ⟨u, path, i, free⟩ := reachable s state q
  have used : Sum.inl ⟨h, j⟩ ∈ places G F T := by
    have hi : 7 ≤ G.degree h := by have := j.isLt; omega
    exact Finset.inl_mem_disjSum.mpr (Finset.mem_sigma.mpr
      ⟨is_active.mpr ⟨hi, _, q.property, req⟩, Finset.mem_univ _⟩)
  obtain ⟨r, owns⟩ := (path.preserve state).covers _ used
  have last : Shift G F T u (u ∘ Equiv.swap q r) := ⟨q, r, i, _, free, owns, req, rfl⟩
  have walk : Walk G F T f (u ∘ Equiv.swap q r) := Relation.ReflTransGen.tail path last
  exact ⟨_, walk, walk.preserve state, by simp [owns], walk.reverse state⟩

end Flower
end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
