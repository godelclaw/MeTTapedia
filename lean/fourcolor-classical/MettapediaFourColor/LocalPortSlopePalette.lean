import MettapediaFourColor.LocalPortSlopeSteps
import MettapediaFourColor.LocalPortPalette

/-!
# Colour names on a common exterior
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Slope
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts PlanarCuts.Measure
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

open Port.Wheel (naming relabel)
variable {V : Type} {H : SimpleGraph V} {r : Fin 8 → V} {P : (V → Ink) → Prop}

abbrev Looks (i : Fin 8) (w v : Rim) :=
  ∀ j, relabel (w 0) (w 1) (w i) (w j) = v j

def Uniform (b : Measure 8) : Prop :=
  ∀ {w v : Rim} {i}, Looks i w v → b.mass w = b.mass v

private theorem names : ∀ a b c x y : Ink,
    relabel a b c x = relabel a b c y ↔ x = y := by decide +kernel

def Invariant (b : Measure 8) : Prop :=
  ∀ (w : Rim) (a c d : Ink), b.mass w = b.mass (relabel a c d ∘ w)

theorem Invariant.uniform {b : Measure 8} (h : Invariant b) : Uniform b := by
  intro w v i same
  have e : relabel (w 0) (w 1) (w i) ∘ w = v := funext same
  rw [← e]
  exact h _ _ _ _

variable [Fintype V] [DecidableEq V]

section
attribute [local instance] Classical.propDecidable

def weight (disk : PlanarCuts H r) (s : Stable H P) : Measure 8 where
  mass := visits H P r
  part := fun a w m => (bucket H P a r w m).card
  proper := by
    intro w h
    obtain ⟨p, hp⟩ := Finset.card_pos.mp h
    obtain ⟨ok, rfl⟩ := Finset.mem_filter.mp hp
    exact fun i => (Finset.mem_filter.mp ok).2.1 (disk.rim i)
  supports := fun h => supported h
  total := fun w a => disk.partition _ w a
  equal := fun nz yes => disk.balanced s nz yes

theorem invariant (disk : PlanarCuts H r) (s : Stable H P) : Invariant (weight disk s) := by
  intro w a c d
  let S := slice H P
  let f := relabel a c d
  let v := f ∘ w
  have inj : Function.Injective f := fun _ _ e => (names _ _ _ _ _).mp e
  let F : (V → Ink) → V → Ink := fun p => f ∘ p
  have lift : Function.Injective F := fun _ _ k => funext fun v => inj (congrFun k v)
  have ok (p) (hp : p ∈ S) : F p ∈ S := by
    obtain ⟨g, u⟩ := (Finset.mem_filter.mp hp).2
    have e := naming g a c d
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Vertex.route_proper g e, (s g e).mpr u⟩
  have covers : S.image F = S :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr ok)
      (Finset.card_image_of_injective S lift).symm.le
  have e : v = f ∘ w := rfl
  have eq (p) : (F p ∘ r = v) = (p ∘ r = w) := by
    rw [e]
    exact propext ⟨fun h => funext fun j => inj (congrFun h j),
      fun h => by rw [← h]; rfl⟩
  change visits H P r w = visits H P r v
  unfold visits
  dsimp only [S] at covers
  conv_rhs => rw [← covers]
  rw [Finset.filter_image, Finset.card_image_of_injective _ lift]
  simp only [eq]

end


end
end FourColor.Augment.Local.Port.Dual.Moment.Slope
