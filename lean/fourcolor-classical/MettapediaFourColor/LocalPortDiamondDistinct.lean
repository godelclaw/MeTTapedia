import MettapediaFourColor.LocalPortDiamondSector

/-!
# Short cycles separate the eight outer positions
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Diamond

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {x y h t : W} {b : Fin 8 → W} {p q : W → Ink}

namespace Rows
variable (f : Rows R x t y h b)
include f
variable [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
include geo

theorem distinct : Function.Injective b := by
  have two : ¬ G.Adj h (b 2) := f.right.no_chord geo 0 3 (by decide) (by decide)
  have six : ¬ G.Adj h (b 6) := f.left.no_chord geo 1 3 (by decide) (by decide)
  have gap : b 2 ≠ b 6 := by
    intro e
    have d : G.Adj x (b 2) := e.symm ▸ (show G.Adj x (b 6) from f.left.spoke 3)
    have c := geo.four_cycle_chord x h y (b 2) (f.left.spoke 1)
      (f.top.spoke 2) (f.right.spoke 3) d.symm f.sep.2.1
      (fun a => f.far geo 2 (.inr (.inr (.inr a.symm))))
    exact c.elim (f.xy geo) two
  have high (i : Fin 8) (a : G.Adj h (b i)) :
      ∃ j : Fin 6, hubs x t y b j = b i ∧ j.val = i.val := by
    have n (j : Fin 6) (u : j + 1 ≠ 1) (v : (1:Fin 6) + 1 ≠ j) :
        ¬ G.Adj h (across y h x b j) := f.bottom.no_chord geo 1 j v u
    fin_cases i
    exacts [(n 4 (by decide) (by decide) a).elim,(n 5 (by decide) (by decide) a).elim,
      (two a).elim,⟨3,rfl,rfl⟩,⟨4,rfl,rfl⟩,⟨5,rfl,rfl⟩,(six a).elim,
      (n 3 (by decide) (by decide) a).elim]
  have low (i : Fin 8) (a : G.Adj t (b i)) :
      ∃ j : Fin 6, across y h x b j = b i ∧ i.val = (j.val + 4) % 8 := by
    have n (j : Fin 6) (u : j + 1 ≠ 1) (v : (1:Fin 6) + 1 ≠ j) :
        ¬ G.Adj t (hubs x t y b j) := f.top.no_chord geo 1 j v u
    have u : ¬ G.Adj t (b 2) := f.right.no_chord geo 1 3 (by decide) (by decide)
    have v : ¬ G.Adj t (b 6) := f.left.no_chord geo 0 3 (by decide) (by decide)
    fin_cases i
    exacts [⟨4,rfl,rfl⟩,⟨5,rfl,rfl⟩,(u a).elim,(n 3 (by decide) (by decide) a).elim,
      (n 4 (by decide) (by decide) a).elim,(n 5 (by decide) (by decide) a).elim,(v a).elim,
      ⟨3,rfl,rfl⟩]
  have side (i : Fin 8) (a : ¬ G.Adj h (b i)) (d : ¬ G.Adj t (b i)) :
      i = 2 ∨ i = 6 := by
    fin_cases i
    exacts [(d (f.bottom.spoke 4)).elim,(d (f.bottom.spoke 5)).elim,.inl rfl,
      (a (f.top.spoke 3)).elim,(a (f.top.spoke 4)).elim,(a (f.top.spoke 5)).elim,.inr rfl,
      (d (f.bottom.spoke 3)).elim]
  intro i j e
  by_cases a : G.Adj h (b i)
  · obtain ⟨m,m1,m2⟩ := high i a
    obtain ⟨n,n1,n2⟩ := high j (e ▸ a)
    exact Fin.ext (m2.symm.trans ((congrArg Fin.val (f.top.dist
      (m1.trans (e.trans n1.symm)))).trans n2))
  by_cases d : G.Adj t (b i)
  · obtain ⟨m,m1,m2⟩ := low i d
    obtain ⟨n,n1,n2⟩ := low j (e ▸ d)
    have u := f.bottom.dist (m1.trans (e.trans n1.symm))
    exact Fin.ext (m2.trans (u.symm ▸ n2.symm))
  have g := side j (e ▸ a) (e ▸ d)
  rcases side i a d with rfl|rfl <;> rcases g with rfl|rfl
  exacts [rfl,(gap e).elim,(gap e.symm).elim,rfl]

end Rows

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
