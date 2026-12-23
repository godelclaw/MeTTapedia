import MettapediaFourColor.LocalPortMomentRows

/-!
# Distinct boundary vertices from facial triangles

Read the first three slots on the rim of x. The other four cannot
see x, since they are nonconsecutive with x on the rim of y or h.
Among these four, the two positions on y cannot meet the last two,
which do not see y. The three groups are internally injective.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {x y h : W} {k : ℕ} [NeZero k] {z : Fin k → W}

theorem RimAt.no_chord [G.LocallyFinite] (f : RimAt R x z)
    (geo : WheelGeometricDomain.Data R) (i j : Fin k)
    (a : i + 1 ≠ j) (b : j + 1 ≠ i) : ¬ G.Adj (z i) (z j) := by
  intro adj
  rcases geo.triangle_facial _ _ _ (f.spoke i) adj (f.spoke j).symm with e|e
  · exact b (f.dist (corner_left_unique (f.order j) e))
  exact a (f.dist (corner_left_unique (f.order i) e))

namespace Triangle.Rows
variable {b : Fin 7 → W} (f : Rows R x y h b)
include f

theorem distinct [G.LocallyFinite] (geo : WheelGeometricDomain.Data R) :
    Function.Injective b := by
  have one (i : Fin 7) (q : i.val < 3) :
      ∃ j : Fin 5, first y h b j = b i ∧ j.val = i.val + 2 := by
    fin_cases i <;> try contradiction
    exacts [⟨2,rfl,rfl⟩,⟨3,rfl,rfl⟩,⟨4,rfl,rfl⟩]
  have two (i : Fin 7) (a : 3 ≤ i.val) (q : i.val < 5) :
      ∃ j : Fin 5, second h x b j = b i ∧ j.val = i.val := by
    fin_cases i <;> try contradiction
    exacts [⟨3,rfl,rfl⟩,⟨4,rfl,rfl⟩]
  have three (i : Fin 7) (a : 5 ≤ i.val) :
      ∃ j : Fin 6, third x y b j = b i ∧ j.val + 2 = i.val := by
    fin_cases i <;> try contradiction
    exacts [⟨3,rfl,rfl⟩,⟨4,rfl,rfl⟩]
  have off (i : Fin 7) (a : 3 ≤ i.val) : ¬G.Adj x (b i) := by
    fin_cases i <;> try contradiction
    exacts [f.b'.no_chord geo 1 3 (by decide) (by decide),
      f.b'.no_chord geo 1 4 (by decide) (by decide),
      f.c.no_chord geo 0 3 (by decide) (by decide),
      f.c.no_chord geo 0 4 (by decide) (by decide)]
  have out (i : Fin 7) (a : 5 ≤ i.val) : ¬G.Adj y (b i) := by
    fin_cases i <;> try contradiction
    exacts [f.c.no_chord geo 1 3 (by decide) (by decide),
      f.c.no_chord geo 1 4 (by decide) (by decide)]
  have lt (i j : Fin 7) (s : i < j) : b i ≠ b j := by
    intro eq
    by_cases a : i.val < 3
    · obtain ⟨l,el,hl⟩ := one i a
      by_cases c : j.val < 3
      · obtain ⟨r,er,hr⟩ := one j c
        have := f.a.dist (el.trans (eq.trans er.symm))
        omega
      exact off j (by omega) ((el.trans eq) ▸ f.a.spoke l)
    by_cases d : i.val < 5
    · obtain ⟨l,el,hl⟩ := two i (by omega) d
      by_cases c : j.val < 5
      · obtain ⟨r,er,hr⟩ := two j (by omega) c
        have := f.b'.dist (el.trans (eq.trans er.symm))
        omega
      exact out j (by omega) ((el.trans eq) ▸ f.b'.spoke l)
    obtain ⟨l,el,hl⟩ := three i (by omega)
    obtain ⟨r,er,hr⟩ := three j (by omega)
    have := f.c.dist (el.trans (eq.trans er.symm))
    omega
  intro i j e
  exact le_antisymm (not_lt.mp fun h => lt _ _ h e.symm) (not_lt.mp fun h => lt _ _ h e)

theorem frame [G.LocallyFinite] (geo : WheelGeometricDomain.Data R) : Frame G x y h b where
  dist := f.distinct geo
  far := f.far
  rim := by
    intro i
    obtain ⟨_,_,a⟩ := f.sector i
    exact (Corner.rotate _ geo.triangular a).1.symm
  first := by
    intro i
    constructor
    · intro e
      obtain ⟨j,rfl⟩ := f.a.covers e
      fin_cases j <;> simp [first]
    rintro (rfl|rfl|rfl|rfl|rfl)
    exacts [f.a.spoke 0,f.a.spoke 1,f.a.spoke 2,f.a.spoke 3,f.a.spoke 4]
  second := by
    intro i
    constructor
    · intro e
      obtain ⟨j,rfl⟩ := f.b'.covers e
      fin_cases j <;> simp [second]
    rintro (rfl|rfl|rfl|rfl|rfl)
    exacts [f.b'.spoke 0,f.b'.spoke 1,f.b'.spoke 2,f.b'.spoke 3,f.b'.spoke 4]
  third := by
    intro i
    constructor
    · intro e
      obtain ⟨j,rfl⟩ := f.c.covers e
      fin_cases j <;> simp [third]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl)
    exacts [f.c.spoke 0,f.c.spoke 1,f.c.spoke 2,f.c.spoke 3,f.c.spoke 4,f.c.spoke 5]

end Triangle.Rows
end
end FourColor.Augment.Local.Port.Dual.Moment
