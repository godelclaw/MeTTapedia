import MettapediaFourColor.LocalPortSlopeDisk
import MettapediaFourColor.LocalPortSlopeProjection
import MettapediaFourColor.LocalPortMomentStar
import MettapediaFourColor.LocalPortMomentGrowth

/-!
# Restoring either hexagon in the same exterior class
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

abbrev flat (G : SimpleGraph V) (x y h : V) (b : Fin 7 → V) :=
  erase (erase G (· = b 4)) (Triangle.inside x y h)

theorem flat_eq : flat G x y h b = erase G (patch x y h b) := by
  ext i j
  change _ ∧ _ ∧ (_ ∧ _ ∧ _) ↔ _
  simp only [erase, patch, not_or]
  tauto

namespace Rows

variable (f : Rows R x y h b r s) [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
include f geo

local notation "O" => flat G x y h b
local notation "T" => rim b r s
local notation "J" => b 4

theorem readJ (p : V → Ink) :
    Vertex.Proper (erase G (· = J)) p ↔
      Vertex.Proper O p ∧ exceptJ (p ∘ T) (p x) (p y) (p h) := by
  have g := f.core.frame geo
  have sep := f.core.distinct geo
  have zx := (g.freeX 4).symm
  have zy := (g.freeY 4).symm
  have zh := (g.freeH 4).symm
  constructor
  · intro ok
    have e {i k} (a : i ≠ J) (c : k ≠ 4) (m : G.Adj i (b k)) : p i ≠ p (b k) :=
      ok ⟨a, sep.ne c, m⟩
    refine ⟨fun _ _ q => ok q.2.2, ⟨ok ⟨zx, zy, g.xy⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
      ok ⟨zx, zh, g.xh⟩, ok ⟨zy, zh, g.yh⟩⟩
    exacts [e zx (k := 2) (by decide) (f.core.a.spoke 4),
      e zx (k := 1) (by decide) (f.core.a.spoke 3),
      e zx (k := 0) (by decide) (f.core.a.spoke 2),
      e zy (k := 3) (by decide) (f.core.b'.spoke 3),
      e zy (k := 2) (by decide) (f.core.b'.spoke 2),
      e zh (k := 6) (by decide) (f.core.c.spoke 4),
      e zh (k := 5) (by decide) (f.core.c.spoke 3),
      e zh (k := 0) (by decide) (f.core.c.spoke 5)]
  rintro ⟨ok, ⟨xy, xv, xn, xm, yu, yv⟩, hl, hk, hm, xh, yh⟩
  have atCentre {i j} (hi : Triangle.inside x y h i)
      (e : (erase G (· = J)).Adj i j) : p i ≠ p j := by
    rcases hi with rfl|rfl|rfl
    · rcases (g.first _).mp e.2.2 with rfl|rfl|rfl|rfl|rfl
      exacts [xy, xh, xm, xn, xv]
    · rcases (g.second _).mp e.2.2 with rfl|rfl|rfl|rfl|rfl
      exacts [yh, xy.symm, yv, yu, (e.2.1 rfl).elim]
    rcases (g.third _).mp e.2.2 with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [xh.symm, yh.symm, (e.2.1 rfl).elim, hk, hl, hm]
  intro i j e
  by_cases a : Triangle.inside x y h i
  · exact atCentre a e
  by_cases c : Triangle.inside x y h j
  · exact (atCentre c e.symm).symm
  exact ok ⟨a, c, e⟩

theorem readH (p : V → Ink) (ok : Vertex.Proper (erase G (· = h)) p) :
    Vertex.Proper O p ∧ exceptH (p ∘ T) (p x) (p y) (p J) := by
  have g := f.core.frame geo
  have xh := g.xh.ne
  have yh := g.yh.ne
  have e {i k} (a : i ≠ h) (m : G.Adj i (b k)) : p i ≠ p (b k) :=
    ok ⟨a, g.freeH _, m⟩
  have a (k : Fin 6) (ne : k ≠ 5) : p J ≠ p (tail y h b r s k) :=
    ok ⟨g.freeH _, fun u => ne (f.cap.dist u), f.cap.spoke k⟩
  refine ⟨fun _ _ m => ok ⟨fun q => m.1 (.inr (.inr q)), fun q => m.2.1 (.inr (.inr q)),
    m.2.2.2.2⟩, ⟨ok ⟨xh, yh, g.xy⟩, ?_, ?_, ?_, ?_, ?_⟩, a 4 (by decide), a 3 (by decide),
      a 2 (by decide), a 1 (by decide), (a 0 (by decide)).symm⟩
  exacts [e (k := 2) xh (f.core.a.spoke 4), e (k := 1) xh (f.core.a.spoke 3),
    e (k := 0) xh (f.core.a.spoke 2), e (k := 3) yh (f.core.b'.spoke 3),
    e (k := 2) yh (f.core.b'.spoke 2)]

open Triangle.Frame (write restore)

theorem write_out [DecidableEq V] (p : V → Ink) (a c d : Ink) :
    let q := write p x y h a c d
    (Vertex.Proper O q ↔ Vertex.Proper O p) ∧
      q ∘ T = p ∘ T ∧ q x = a ∧ q y = c ∧ q h = d := by
  let q := write p x y h a c d
  have same {i} (s : ¬Triangle.inside x y h i) : q i = p i := by
    simp only [Triangle.inside, not_or] at s
    simp [q, write, s.1, s.2.1, s.2.2]
  refine ⟨⟨fun ok i j e => ?_, fun ok i j e => ?_⟩,
    funext fun i => same ?_, ?_⟩
  · rw [← same e.1, ← same e.2.1]
    exact ok e
  · exact (same e.1).trans_ne ((ok e).trans_eq (same e.2.1).symm)
  · rw [turn]
    exact fun m => f.outside geo (-i) (.inl m)
  have g := f.core.frame geo
  simp [write, g.xy.ne, g.xh.ne, g.yh.ne]

end Rows


end
end FourColor.Augment.Local.Port.Dual.Moment.Slope
