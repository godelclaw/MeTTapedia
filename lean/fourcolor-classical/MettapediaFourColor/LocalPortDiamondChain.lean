import MettapediaFourColor.LocalPortDiamondAtlas

/-!
# Transferring an opening through any finite chain of diamonds
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Diamond

open Triple (Lead rate)
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {x y h t : W} {b : Fin 8 → W} {p q : W → Ink}
variable [G.LocallyFinite] {S : W → Prop} {P : (W → Ink) → Prop}
  {r : Fin 6 → W} {e a d : G.Dart}

abbrev Input (k : Fin 6) := k = 0 ∨ k = 2
abbrev Exit (j : Fin 6) := j ≠ 0 ∧ j ≠ 2

/-- All the links refer to one common set of free vertices.
The two successors at a fork may use different continuations. -/
inductive Toward (R : Data G) (S : W → Prop) : G.Dart → G.Dart → Prop
  | old {e a : G.Dart} : Lead R S e a → Toward R S e a
  | split {e a d f : G.Dart} : Triple.Fork R S e a d →
      Toward R S a f → Toward R S d f → Toward R S e f
  | chain {e a d : G.Dart} : Toward R S e a → Toward R S a d → Toward R S e d
  | through {h : W} {r : Fin 6 → W} {k j : Fin 6} (l : Site R S h r)
      (src : Input k) (dst : Exit j) :
      Toward R S (l.wire k) (l.wire j)

variable {j k : Fin 6} (atlas : Atlas R)

include atlas

theorem Toward.compare [Fintype W] [DecidableEq W] (path : Toward R S e a)
    (stall : Triple.Blocked R S P) : rate P e ≤ rate P a := by
  induction path with
  | old c => exact c.compare stall
  | chain _ _ u v => exact le_trans u v
  | @split e a d f g _ _ u v =>
    have eq := g.grow stall
    have pos : 0 ≤ rate P e := nonneg
    omega
  | through l src dst =>
    have bound := l.exits atlas stall dst
    have a : 0 ≤ rate P (l.wire 0) := nonneg
    have b : 0 ≤ rate P (l.wire 2) := nonneg
    rcases src with rfl|rfl <;> omega

/-- Transport the chosen conflict or obtain a full field along the way. -/
theorem Toward.carry [Finite W] (path : Toward R S e a) (start : Defect G e.fst e.snd p) :
    ∃ q, Vertex.Route (erase G S) p q ∧ (Vertex.Proper G q ∨ Defect G a.fst a.snd q) := by
  classical
  let _ := Fintype.ofFinite W
  let P := Vertex.Route (erase G S) p
  by_cases done : ∃ q, P q ∧ Vertex.Proper G q
  · obtain ⟨q,h,g⟩ := done
    exact ⟨q,h,.inl g⟩
  have stop : Triple.Blocked R S P :=
    ⟨atlas.basic,Stable.orbit _ _,fun q h g => done ⟨q,h,g⟩⟩
  have pos : 0 < rate P e := counted.mpr ⟨_,start,.refl⟩
  obtain ⟨q,good,r⟩ := counted.mp (lt_of_lt_of_le pos (path.compare atlas stop))
  exact ⟨q,r,.inr good⟩

/-- Start at the other input. A comparison back to the first
input would then leave no room for this actual opening. -/
theorem Site.returns [Finite W] (l : Site R S h r) (exit : Exit j) (port : Input k)
    (back : Toward R S (l.wire j) (l.wire k))
    (start : Defect G h (r (2 - k)) p) :
    ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  classical
  let _ := Fintype.ofFinite W
  let P := Vertex.Route (erase G S) p
  by_contra no
  have stop : Triple.Blocked R S P :=
    ⟨atlas.basic,Stable.orbit _ _,fun q h g => no ⟨q,h,g⟩⟩
  have extra : 0 < rate P (l.wire (2 - k)) := counted.mpr ⟨_,start,.refl⟩
  have bound := le_trans (l.exits atlas stop exit) (back.compare atlas stop)
  rcases port with rfl|rfl
  · change 0 < rate P (l.wire 2) at extra
    omega
  change 0 < rate P (l.wire 0) at extra
  omega

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
