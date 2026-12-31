import MettapediaFourColor.StraightTriadQuiet

/-!
# Packing the twelve designated contacts alongside the ordinary requests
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

/-- A high vertex supplies one distinct place for each unit of degree above six.
The twelve extra labels can be used only by direct senders. -/
abbrev Place (G : SimpleGraph W) [G.LocallyFinite] :=
  (Σ h : W, Fin (G.degree h - 6)) ⊕ Fin 12

def seats (G : SimpleGraph W) [G.LocallyFinite] (F : W → W) (S : Finset W) :=
  (active G F S).sigma fun h => (Finset.univ : Finset (Fin (G.degree h - 6)))

def places (G : SimpleGraph W) [G.LocallyFinite] (F : W → W) (S : Finset W) :=
  (seats G F S).disjSum (Finset.univ : Finset (Fin 12))

def permitted (G : SimpleGraph W) [G.LocallyFinite] (F : W → W)
    (T : Finset W) (pin q : W) : Place G → Prop
  | .inl v => q ≠ pin ∧ send G F q v.1
  | .inr _ => Sends G F T q

def Packing (G : SimpleGraph W) [G.LocallyFinite] (F : W → W) (T : Finset W) (pin : W) :=
  ∃ f : ↥T → Place G, Function.Injective f ∧ (∀ q, permitted G F T pin q.val (f q)) ∧
    ∀ x ∈ places G F T, ∃ q, f q = x

theorem seats_card : (seats G F T).card = value G F T := by
  simp [seats, Finset.card_sigma, value]

theorem permitted.mem {y : Place G} (m : permitted G F T p a y) (ma : a ∈ T) :
    y ∈ places G F T := by
  rcases y with ⟨h, i⟩ | j
  · have large : 7 ≤ G.degree h := by have := i.isLt; omega
    exact Finset.inl_mem_disjSum.mpr (Finset.mem_sigma.mpr
      ⟨is_active.mpr ⟨large, a, ma, m.2⟩, Finset.mem_univ _⟩)
  exact Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)

theorem Tight.covered (s : Tight G F T) {f : ↥T → Place G} (inj : Function.Injective f)
    (ok : ∀ q, permitted G F T p q.val (f q)) : Packing G F T p := by
  classical
  have sub : Finset.univ.image f ⊆ places G F T := by
    intro x m
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp m
    exact (ok q).mem q.property
  have count : (places G F T).card ≤ (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_coe,
      places, Finset.card_disjSum, seats_card, Finset.card_univ, Fintype.card_fin]
    exact s.exactSize.ge
  refine ⟨f, inj, ok, ?_⟩
  rw [← Finset.eq_of_subset_of_card_le sub count]
  intro y m
  obtain ⟨q, _, e⟩ := Finset.mem_image.mp m
  exact ⟨_, e⟩

theorem Tight.assign (s : Tight G F T) (mp : p ∈ T) (out : Sends G F T p)
    (paid : ∀ S ⊆ quiet G F T, S.card ≤ value G F S) : Packing G F T p := by
  classical
  let choices (a : ↥T) := Finset.univ.filter (permitted G F T p a.val)
  suffices fit : ∀ u : Finset ↥T, u.card ≤ (u.biUnion choices).card by
    obtain ⟨f, inj, all⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' _).mp fit
    exact s.covered inj (fun a => (Finset.mem_filter.mp (all a)).2)
  intro u
  let A := u.image Subtype.val
  let B := A.erase p
  have same : A.card = u.card := Finset.card_image_of_injective u Subtype.val_injective
  have first : A ⊆ T := by
    intro a m
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp m
    exact q.property
  have sub : B ⊆ T := (Finset.erase_subset _ _).trans first
  have normal {j} (mj : j ∈ seats G F B) : Sum.inl j ∈ u.biUnion choices := by
    obtain ⟨_, q, k, goal⟩ := is_active.mp (Finset.mem_sigma.mp mj).1
    obtain ⟨ne, mq⟩ := Finset.mem_erase.mp k
    obtain ⟨v, mv, rfl⟩ := Finset.mem_image.mp mq
    exact Finset.mem_biUnion.mpr
      ⟨v, mv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne, goal⟩⟩
  by_cases extra : ∃ q ∈ A, Sends G F T q
  · obtain ⟨q, mq, sendq⟩ := extra
    obtain ⟨v, mv, rfl⟩ := Finset.mem_image.mp mq
    have pool : places G F B ⊆ u.biUnion choices := by
      intro y my
      rcases Finset.mem_disjSum.mp my with ⟨j, mj, rfl⟩ | ⟨j, _, rfl⟩
      · exact normal mj
      exact Finset.mem_biUnion.mpr
        ⟨v, mv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, sendq⟩⟩
    have strict : B.card < T.card :=
      Finset.card_lt_card ⟨sub, fun back => Finset.notMem_erase p A (back mp)⟩
    have cut : A.card ≤ B.card + 1 := by
      by_cases has : p ∈ A
      · unfold B
        rw [Finset.card_erase_of_mem has]
        omega
      simp [B, Finset.erase_eq_of_notMem has]
    have := s.proper B sub strict
    refine le_trans ?_ (Finset.card_le_card pool)
    rw [places, Finset.card_disjSum, seats_card, Finset.card_univ, Fintype.card_fin]
    omega
  push Not at extra
  have equal : B = A := Finset.erase_eq_of_notMem fun m => extra p m out
  have inside : B ⊆ quiet G F T := fun q k =>
    Finset.mem_filter.mpr ⟨sub k, extra q ((Finset.erase_subset _ _) k)⟩
  have cap := paid B inside
  have keep : (seats G F B).disjSum (∅ : Finset (Fin 12)) ⊆ u.biUnion choices := by
    intro y my
    rcases Finset.mem_disjSum.mp my with ⟨j, mj, rfl⟩ | ⟨j, mj, _⟩
    · exact normal mj
    exact (Finset.notMem_empty j mj).elim
  refine le_trans ?_ (Finset.card_le_card keep)
  rw [Finset.card_disjSum, seats_card, Finset.card_empty, Nat.add_zero, ← same, ← equal]
  exact cap

end Flower
end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
