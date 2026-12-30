import MettapediaFourColor.LocalPortHalfNetwork
/-!
# Directed returns through chains of pentagons
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Slope
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts PlanarCuts.Measure
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {x y h r s : V} {b : Fin 7 → V}


open Triple (dart rate Lead Blocked)
variable {S : V → Prop} {a z u v j : V}

abbrev Five (G : SimpleGraph V) [G.LocallyFinite] (S : V → Prop) (a : V) :=
  S a ∧ G.degree a = 5

def Near (G : SimpleGraph V) [G.LocallyFinite] (S : V → Prop) (a z : V) :=
  Five G S a ∧ Five G S z ∧ G.Adj a z

/-- Move out of y through j. The second pentagon can be *any*
neighbour of j different from y. Its position on the hexagon
is unrestricted. -/
def Link (R : Data G) [G.LocallyFinite] (S : V → Prop) (y z : V) : Prop :=
  ∃ x h j u, Run R x y h j u ∧ S x ∧ S y ∧ S h ∧ S j ∧
    G.Adj j z ∧ z ≠ y ∧ Five G S z

abbrev Reach (R : Data G) [G.LocallyFinite] (S : V → Prop) :=
  Relation.ReflTransGen (fun y z => Near G S y z ∨ Link R S y z)

variable [G.LocallyFinite]

/-- A link uses a specified exit and remembers an actual opening
(the edge opposite hy at h). Changes of the chosen incident dart at
a pentagon do not cost anything. -/
theorem Run.charge [Finite V] {w : V} (run : Run R x y h j u)
    (geo : WheelGeometricDomain.Data R) (sx : S x) (sy : S y) (sh : S h) (sj : S j)
    (sz : Five G S z) (edge : G.Adj j z) (ne : z ≠ y) (a : G.Adj y w) (c : G.Adj z v) :
    ∃ b r s, ∃ f : Rows R x y h b r s, b 4 = j ∧ b 3 = u ∧
      Charge R S (dart a) (dart c) (dart (f.core.c.spoke 4)) := by
  obtain ⟨b, r, s, f, rfl, rfl⟩ := run.chart geo
  refine ⟨b, r, s, f, rfl, rfl, .via f sx sy sh sj edge ne ?_ ?_⟩
  · exact .trans (.five sy run.middle a run.hj.1) (.flip _)
  · exact .trans (.flip (dart edge)) (.five sz.1 sz.2 edge.symm c)

theorem Reach.pass [Finite V] (path : Reach R S y z)
    (geo : WheelGeometricDomain.Data R) (start : Five G S y) (left : G.Adj y u)
    (right : G.Adj z v) : Pass R S (dart left) (dart right) := by
  induction path generalizing v with
  | refl => exact .single (.inl (.five start.1 start.2 left right))
  | tail _ step ih =>
    rcases step with ⟨first, last, e⟩|⟨x, h, j, w, run, sx, sy, sh, sj, e, ne, sz⟩
    · exact .tail (ih e) (.inl (.trans (.flip _) (.five last.1 last.2 e.symm right)))
    · obtain ⟨_, _, _, _, _, _, t⟩ := run.charge geo sx sy sh sj sz e ne run.hj.1 right
      exact .tail (ih run.hj.1) (.inr ⟨_, t⟩)

/-- The selected edge is independent of p. Shared sites and
arbitrarily many returns use one common exterior. -/
theorem Link.returning [Finite V] (step : Link R S y z) (path : Reach R S z y)
    (cuts : Disks R) (atlas : Triple.Atlas R) :
    ∃ x h b r s, Rows R x y h b r s ∧ G.Adj (b 4) z ∧ G.Adj h (b 6) ∧
      S x ∧ S y ∧ S h ∧ S (b 4) ∧
      ∀ p, Defect G h (b 6) p → ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  obtain ⟨x, h, j, u, run, sx, sy, sh, sj, e, ne, sz⟩ := step
  obtain ⟨b, r, s, f, rfl, rfl, t⟩ := run.charge atlas.geo sx sy sh sj sz e ne run.hj.1 e.symm
  exact ⟨x, h, b, r, s, f, e, f.core.c.spoke 4, sx, sy, sh, sj,
    fun _ start => t.repair (path.pass atlas.geo sz e.symm run.hj.1) cuts atlas start⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Slope
