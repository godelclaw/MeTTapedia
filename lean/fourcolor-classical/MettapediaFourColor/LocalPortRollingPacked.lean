import MettapediaFourColor.LocalPortRollingApproach

/-!
# Pairing the two orientations at each terminal face
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {geo : WheelGeometricDomain.Data R} {t u v : Flag G}

open Current
namespace Flag

abbrev Starts (G : SimpleGraph W) [G.LocallyFinite] := {t : Flag G // t.Launch}
abbrev Ends (G : SimpleGraph W) [G.LocallyFinite] := {t : Flag G // t.Receiving}
abbrev Early (G : SimpleGraph W) [G.LocallyFinite] :=
  {u : Flag G // u.Receiving ∧ G.degree u.x ≠ 6}

/-- For a final pair of hexagons use both orientations of the
triangle. For an earlier stop reserve a second copy of its entry. -/
def reserve (u : Ends G) : Ends G ⊕ Early G :=
  if six : G.degree u.val.x = 6 then
    .inl ⟨u.val.flip, u.property.1,
      u.property.2.2.trans_eq six.symm, le_of_eq six⟩
  else .inr ⟨u.val,u.property,six⟩

omit [Finite W] in
theorem reserve_injective : Function.Injective (reserve (G := G)) := by
  intro u v e
  unfold reserve at e
  split at e <;> split at e
  · exact Subtype.ext (flip_injective (congrArg Subtype.val (Sum.inl.inj e)))
  · contradiction
  · contradiction
  exact Subtype.ext (congrArg (fun z : Early G => z.val) (Sum.inr.inj e))

def Packed (G : SimpleGraph W) [G.LocallyFinite] :=
  Nat.card (Starts G) * 2 ≤ Nat.card (Ends G) + Nat.card (Early G)

theorem packed_of_reserve (f : Starts G ↪ Ends G)
    (disjoint : ∀ i j, reserve (f i) ≠ .inl (f j)) : Packed G := by
  let g : Starts G × Bool → Ends G ⊕ Early G :=
    fun p => if p.2 then reserve (f p.1) else .inl (f p.1)
  have one : Function.Injective g := by
    rintro ⟨i,_|_⟩ ⟨j,_|_⟩ e
    · exact Prod.ext (f.injective (Sum.inl.inj e)) rfl
    · exact (disjoint j i e.symm).elim
    · exact (disjoint i j e).elim
    exact Prod.ext (f.injective (reserve_injective e)) rfl
  have bound := Nat.card_le_card_of_injective g one
  rw [Nat.card_prod, Nat.card_sum, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at bound
  exact bound

theorem packed (ends : EndsHigh geo) (pass : Passed) (plane : Plane R) (cuts : Slope.Disks R)
    (atlas : Triple.Atlas R)
    (safe : ∀ a b : Starts G,
      ¬Opportunity G (fun i => visited geo a.val i ∨ visited geo b.val i)) : Packed G := by
  obtain ⟨f,w⟩ := received ends
  apply packed_of_reserve f
  intro i j clash
  unfold reserve at clash
  split at clash
  · rename_i h
    have eq : (f i).val.flip = (f j).val := congrArg Subtype.val (Sum.inl.inj clash)
    have both : G.degree (f i).val.y = 6 :=
      le_antisymm (f i).property.2.2 (h ▸ (f i).property.2.1)
    exact safe i j (opposite (w i) i.property (eq.symm ▸ w j) j.property h both
      pass plane cuts atlas)
  contradiction

end Flag

end
end FourColor.Augment.Local.Port.Dual.Rolling
