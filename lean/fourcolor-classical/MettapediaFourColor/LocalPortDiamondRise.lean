import MettapediaFourColor.LocalPortDiamondCap

/-!
# Comparing both pentagon counts via a third hexagon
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
variable [G.LocallyFinite] {S : W → Prop} {P : (W → Ink) → Prop}
  {r : Fin 6 → W}
open Triple (rate)
variable {e f : G.Dart}

/-- A cap at either outer flank forces growth towards that cap.
A cap at the middle spoke already forces the other input to vanish. -/
inductive Rise (R : Data G) (S : W → Prop) : G.Dart → G.Dart → Prop
  | right {h : W} {r : Fin 6 → W} (l : Site R S h r)
      (cap : Cap G S (r 3) (r 2)) :
      Rise R S (l.wire 0) (l.wire 2)
  | left {h : W} {r : Fin 6 → W} (l : Site R S h r)
      (cap : Cap G S (r 5) (r 0)) :
      Rise R S (l.wire 2) (l.wire 0)
  | spine {h : W} {r : Fin 6 → W} {k : Fin 6} (l : Site R S h r) (src : Input k)
      (cap : Cap G S (r 1) (r k)) :
      Rise R S (l.wire (2 - k)) (l.wire k)

theorem circumference {n : ℕ} [NeZero n] {z : Fin n → W} (row : RimAt R h z) :
    G.degree h = n := by
  let f : Fin n → G.neighborSet h := fun i => ⟨z i,row.spoke i⟩
  have eq : Function.Bijective f := by
    refine ⟨fun _ _ g => row.dist (congrArg Subtype.val g),?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨i,rfl⟩ := row.covers hy
    exact ⟨i,rfl⟩
  rw [← G.card_neighborSet_eq_degree,← Fintype.card_congr (Equiv.ofBijective f eq),
    Fintype.card_fin]

variable (atlas : Atlas R)
include atlas

theorem Rise.double [Fintype W] [DecidableEq W] (step : Rise R S e f)
    (d : Triple.Blocked R S P) : 2 * rate P e ≤ rate P f := by
  cases step with
  | @right h z l c =>
    have dh : G.degree h = 6 := circumference l.row
    have e := c.bound d l.right l.y5 dh (l.row.spoke 3).symm
      (l.row.spoke 2).symm (l.row.edge d.atlas.geo.triangular 2)
    have m := (l.identity atlas d).2.2.1
    change 2 * count P G h (z 0) ≤ count P G h (z 2)
    dsimp only at m
    omega
  | @left h z l c =>
    have dh : G.degree h = 6 := circumference l.row
    have e := c.bound d l.left l.x5 dh (l.row.spoke 5).symm
      (l.row.spoke 0).symm (l.row.edge d.atlas.geo.triangular 5).symm
    have m := (l.identity atlas d).2.2.2
    change 2 * count P G h (z 2) ≤ count P G h (z 0)
    dsimp only at m
    omega
  | @spine h z k l src c =>
    have dh : G.degree h = 6 := circumference l.row
    have m := (l.identity atlas d).1
    dsimp only at m
    rcases src with rfl|rfl
    · have e := c.bound d l.left l.x5 dh (l.row.spoke 1).symm
        (l.row.spoke 0).symm (l.row.edge d.atlas.geo.triangular 0)
      have u : 0 ≤ count P G h (z 0) := nonneg
      change 2 * count P G h (z 2) ≤ count P G h (z 0)
      omega
    have e := c.bound d l.right l.y5 dh (l.row.spoke 1).symm
      (l.row.spoke 2).symm (l.row.edge d.atlas.geo.triangular 1).symm
    have u : 0 ≤ count P G h (z 2) := nonneg
    change 2 * count P G h (z 0) ≤ count P G h (z 2)
    omega

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
