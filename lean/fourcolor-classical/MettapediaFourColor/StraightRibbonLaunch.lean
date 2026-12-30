import MettapediaFourColor.LocalPortRollingPort
import MettapediaFourColor.LocalPortPlatePair
import MettapediaFourColor.StraightRelayPairs

/-!
# One launch per oriented edge between pentagons
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port.Dual.Moment Port.Height.Flood Port.Wheel.Parallel
open Port.Dual.Rolling
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}

theorem launch_pair [Finite W] (geo : WheelGeometricDomain.Data R) (no : ∀ i, ¬Plate.Twins G i)
    {x y : W} (dx : G.degree x = 5) (dy : G.degree y = 5) (edge : G.Adj x y) :
    ∃ t : Flag G, t.Launch ∧ t.x = x ∧ t.y = y := by
  obtain ⟨l, row, rfl⟩ := RimAt.around geo dx edge
  have a : G.Adj (l 0) (l 1) := row.edge geo.triangular 0
  have b : G.Adj (l 0) (l 4) := (row.edge geo.triangular 4).symm
  by_cases z : G.degree (l 1) = 5
  · have ne : G.degree (l 4) ≠ 5 :=
      fun w => no _ ⟨dx, l 0, l 1, l 4, edge, row.spoke 1, row.spoke 4,
        a, b, row.dist.ne (by decide), dy, z, w⟩
    exact ⟨⟨x, _, _, edge, row.spoke 4, b⟩, ⟨dx, dy, ne⟩, rfl, rfl⟩
  exact ⟨⟨x, _, _, edge, row.spoke 1, a⟩, ⟨dx, dy, z⟩, rfl, rfl⟩

theorem launches [Fintype W] (geo : WheelGeometricDomain.Data R) (no : ∀ i, ¬Plate.Twins G i) :
    Relay.partners G ≤ Nat.card {t : Flag G // t.Launch} := by
  let A := (Fives G).sigma (rim_fives G)
  have pick (i : A) : ∃ t : Flag G, t.Launch ∧ t.x = i.val.1 ∧ t.y = i.val.2 := by
    obtain ⟨first, second⟩ := Finset.mem_sigma.mp i.property
    obtain ⟨edge, deg⟩ := Finset.mem_filter.mp second
    exact launch_pair geo no (Finset.mem_filter.mp first).2 deg
      ((G.mem_neighborFinset _ _).mp edge)
  let f (i : A) : {t : Flag G // t.Launch} := ⟨(pick i).choose, (pick i).choose_spec.1⟩
  have uniq : Function.Injective f := by
    intro i j e
    have read (k : A) : (Sigma.mk (β := fun _ : W => W) (f k).val.x (f k).val.y) = k.val := by
      change Sigma.mk (β := fun _ : W => W) (pick k).choose.x (pick k).choose.y = _
      rw [(pick k).choose_spec.2.1, (pick k).choose_spec.2.2]
    exact Subtype.ext (by rw [← read i, ← read j, e])
  have le := Nat.card_le_card_of_injective f uniq
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_sigma] at le
  exact le

end
end FourColor.Augment.Local.Straight.Surround
