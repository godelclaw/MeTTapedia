import MettapediaFourColor.LocalPortTrinityPaths

/-!
# A single shared edge gives an escape
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Trinity
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {x y h t : V} {b : Fin 7 → V}

variable [G.LocallyFinite] {S : V → Prop} {p : V → Ink}
  {j w u v : V} {c : Fin 7 → V}

open Triple (dart Lead)

/-- At the first six the edge hj is a flank of the pentagonal triangle.
At the second six hj and jw are the two opposite spokes. The site w is
one of the two fives at the first six. -/
theorem contact (f : Triangle.Rows R x y h b) (g : Triangle.Rows R u v j c)
    (z : G.degree (b 2) = 5) (d : G.degree (c 2) = 5)
    (first : ∀ i, patch x y h b i → S i) (second : ∀ i, patch u v j c i → S i)
    (dw : G.degree w = 5) (hw : G.Adj h w) (hj : G.Adj h j) (jw : G.Adj j w)
    (flank : j = b 4 ∨ j = b 0) (foot : w = x ∨ w = y)
    (opp : h = c 5 ∧ w = c 6 ∨ h = c 6 ∧ w = c 5) :
    Compare R S (dart hw) (dart hw) 6 4 := by
  have sw : S w := first _ (.inl (foot.imp_right Or.inl))
  have start : Compare R S (dart hw) (dart hj) 3 2 := by
    rcases foot with rfl|rfl <;> rcases flank with rfl|rfl
    exacts [.triangle f z first 0 2,.triangle f z first 0 5,
      .triangle f z first 1 2,.triangle f z first 1 5]
  have next : Compare R S (dart hj.symm) (dart jw) 2 2 := by
    rcases opp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    exacts [.triangle g d second 3 4,.triangle g d second 4 3]
  have back : Lead R S (dart jw) (dart hw) :=
    .trans (.flip _) (.trans (.five sw dw jw.symm hw.symm) (.flip _))
  exact start.join ((Compare.follow (.flip (dart hj))).join (next.join (.follow back)))

/-- Allow both patches to move while retaining every edge off their union. -/
abbrev union (x y h u v j : V) (b c : Fin 7 → V) (i : V) :=
  patch x y h b i ∨ patch u v j c i

theorem escape [Finite V] (atlas : Triple.Atlas R) (cuts : Disks R) (sevens : Opposite.Cuts R)
    (f : Triangle.Rows R x y h b) (g : Triangle.Rows R u v j c)
    (z : G.degree (b 2) = 5) (d : G.degree (c 2) = 5)
    (dw : G.degree w = 5) (flank : j = b 4 ∨ j = b 0) (foot : w = x ∨ w = y)
    (opp : h = c 5 ∧ w = c 6 ∨ h = c 6 ∧ w = c 5) (start : Defect G h w p) :
    ∃ q, Vertex.Route (erase G (union x y h u v j b c)) p q ∧ Vertex.Proper G q := by
  have hw : G.Adj h w := by rcases foot with rfl|rfl; exacts [f.c.spoke 0,f.c.spoke 1]
  have hj : G.Adj h j := by rcases flank with rfl|rfl; exacts [f.c.spoke 2,f.c.spoke 5]
  have jw : G.Adj j w := by
    rcases opp with ⟨_,rfl⟩|⟨_,rfl⟩
    exacts [g.c.spoke 4,g.c.spoke 3]
  exact (contact (S := union x y h u v j b c) f g z d (fun _ => Or.inl)
    (fun _ => Or.inr) dw hw hj jw flank foot opp).repair (by decide) atlas cuts sevens start

end
end FourColor.Augment.Local.Port.Dual.Moment.Trinity
