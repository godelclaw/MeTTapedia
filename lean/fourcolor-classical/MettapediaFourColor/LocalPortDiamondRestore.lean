import MettapediaFourColor.LocalPortDiamondDistinct
import MettapediaFourColor.LocalPortDiamondTransfer

/-!
# Refilling the four free coordinates in one exterior class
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
variable {P : (W → Ink) → Prop}

theorem edit [DecidableEq W] {I : W → Prop} {u : W} (s : Stable (erase G I) P)
    (ok : Vertex.Proper (erase G I) p ∧ P p) (e : I u) (c : Ink) :
    Vertex.Proper (erase G I) (Function.update p u c) ∧ P (Function.update p u c) :=
  ⟨Vertex.route_proper ok.1 (isolated e p c),(s.edit ok.1 e c).mpr ok.2⟩

namespace Rows
variable (f : Rows R x t y h b)
include f

theorem restore (ok : Vertex.Proper (erase G (Core x t y h)) q)
    (a : Allows (q ∘ b) (q t) (q h) (q x) (q y)) : Vertex.Proper G q := by
  obtain ⟨d,e,l,r,u,c,v,k,w⟩ := a
  have clear (i j) (a : G.Adj i j) (inside : Core x t y h i) : q i ≠ q j := by
    rcases inside with rfl|rfl|rfl|rfl
    · obtain ⟨m,rfl⟩ := f.left.covers a
      fin_cases m
      exacts [c,v,l.1,l.2.1,l.2.2]
    · obtain ⟨m,rfl⟩ := f.bottom.covers a
      fin_cases m
      exacts [k.symm,u,c.symm,d.1,d.2.1,d.2.2]
    · obtain ⟨m,rfl⟩ := f.right.covers a
      fin_cases m
      exacts [w,k,r.1,r.2.1,r.2.2]
    obtain ⟨m,rfl⟩ := f.top.covers a
    fin_cases m
    exacts [v.symm,u.symm,w.symm,e.1,e.2.1,e.2.2]
  intro i j ij
  by_cases a : Core x t y h i
  · exact clear _ _ ij a
  by_cases a' : Core x t y h j
  · exact (clear _ _ ij.symm a').symm
  exact ok ⟨a,a',ij⟩

theorem exterior (ok : Vertex.Proper (erase G (· = h)) p) :
    Outside (p ∘ b) (p t) (p x) (p y) := by
  have a : x ≠ h := f.sep.2.2.1
  have d : t ≠ h := f.sep.2.2.2.2.1
  have c : y ≠ h := f.sep.2.2.2.2.2
  have l (k : Fin 5) (g : k ≠ 1) : p x ≠ p (leftRow t h b k) :=
    ok ⟨a,fun e => g (f.left.dist (a₂ := 1) e),f.left.spoke _⟩
  have r (k : Fin 5) (g : k ≠ 0) : p y ≠ p (rightRow h t b k) :=
    ok ⟨c,fun e => g (f.right.dist (a₂ := 0) e),f.right.spoke _⟩
  have u (k : Fin 6) (g : k ≠ 1) : p t ≠ p (across y h x b k) :=
    ok ⟨d,fun e => g (f.bottom.dist (a₂ := 1) e),f.bottom.spoke _⟩
  exact ⟨⟨u 3 (by decide),u 4 (by decide),u 5 (by decide)⟩,
    ⟨l 2 (by decide),l 3 (by decide),l 4 (by decide)⟩,
    ⟨r 2 (by decide),r 3 (by decide),r 4 (by decide)⟩,l 0 (by decide),r 1 (by decide)⟩

theorem empty [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
    (s : Stable (erase G (Core x t y h)) P) (no : ∀ q, P q → ¬ Vertex.Proper G q)
    (ok : Vertex.Proper (erase G (Core x t y h)) p ∧ P p) : ¬ Fill (p ∘ b) := by
  classical
  intro fill
  obtain ⟨T,D,X,Y,g⟩ := fill_iff.mp fill
  have v := edit s ok (show Core x t y h t from .inr (.inl rfl)) T
  have d := edit s v (show Core x t y h h from .inr (.inr (.inr rfl))) D
  have l := edit s d (show Core x t y h x from .inl rfl) X
  have r := edit s l (show Core x t y h y from .inr (.inr (.inl rfl))) Y
  let q := Function.update (Function.update (Function.update (Function.update p t T) h D) x X) y Y
  have e : q ∘ b = p ∘ b := by
    funext j
    have a := f.far geo j
    simp only [Core,not_or] at a
    simp only [q,Function.comp_apply,Function.update_of_ne a.1,Function.update_of_ne a.2.1,
      Function.update_of_ne a.2.2.1,Function.update_of_ne a.2.2.2]
  obtain ⟨xt,xy,xh,ty,th,yh⟩ := f.sep
  apply no _ r.2 (f.restore r.1 ?_)
  change Allows (q ∘ b) (q t) (q h) (q x) (q y)
  rw [e]
  simpa only [q,Function.update_of_ne ty,Function.update_of_ne xt.symm,
    Function.update_of_ne th,Function.update_of_ne yh.symm,Function.update_of_ne xh.symm,
    Function.update_of_ne xy,Function.update_self] using g

end Rows

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
