import MettapediaFourColor.LocalPortRollingAmplify
import MettapediaFourColor.LocalPortSlopeSix

/-!
# Two neighbours control all the opening counts at a hexagon
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

namespace Passage
open Triple (Blocked dart rate Lead)
variable {W : Type} {G : SimpleGraph W} {R : Data G} [G.LocallyFinite]
  {P : (W → Ink) → Prop} {S : W → Prop} {e a b : G.Dart} {n : ℕ}


variable {h x y z : W}

/-- The two sums in the six-spoke distribution have the same size.
No entry exceeds twice this size (in units of three), and any two
entries cover it. Consecutive entries cover it twice. -/
theorem six_sizes {a b c d e : ℤ} (na : 0 ≤ a) (nb : 0 ≤ b) (nc : 0 ≤ c)
    (nd : 0 ≤ d) (ne : 0 ≤ e) (sum : a + b + c = d + e) (i j : Fin 6) (nz : j ≠ 0) :
    let V := Six.values a b c d e
    V i ≤ 6 * (a + b + c) ∧ 3 * (a + b + c) ≤ V 0 + V j ∧
      (j = 1 ∨ j = 5 → 6 * (a + b + c) ≤ V 0 + V j) := by
  dsimp only
  constructor
  · fin_cases i <;> simp [Six.values] <;> omega
  fin_cases j <;> simp [Six.values] at * <;> omega

/-- Adjacent neighbours have unit price. Other pairs cost at most twice as much. -/
def toll (G : SimpleGraph W) (y z : W) : ℚ := if G.Adj y z then 1 else 2

theorem two_spokes [Fintype W] [DecidableEq W] (d : Blocked R S P)
    (sh : S h) (six : G.degree h = 6)
    (hx : G.Adj h x) (hy : G.Adj h y) (hz : G.Adj h z) (ne : y ≠ z) :
    (Moment.count P G h x : ℚ) ≤ toll G y z *
      (Moment.count P G h y + (Moment.count P G h z : ℚ)) := by
  obtain ⟨l,r,rfl⟩ := RimAt.around d.atlas.geo six hy
  obtain ⟨i,rfl⟩ := r.covers hx
  obtain ⟨j,rfl⟩ := r.covers hz
  obtain ⟨a,b,c,u,v,nc,nv,sum,eq,atSpoke⟩ :=
    Slope.readings r d.atlas.geo (d.atlas.six r) (d.at_one sh) d.no
  have pos (k : Fin 20) : 0 ≤ Six.counts a b c u v k := by
    rw [← eq]
    exact Six.frequency_nonneg _ _ _
  have nz : j ≠ 0 := by rintro rfl; exact ne rfl
  obtain ⟨upper,lower,both⟩ := six_sizes (a := a) (b := b) (d := u)
    (pos 0) (pos 2) nc (pos 3) nv sum i j nz
  have ci := atSpoke i
  have c₀ := atSpoke 0
  have cj := atSpoke j
  unfold toll
  split
  · rename_i adj
    have low := both (by
      by_contra ng
      exact r.no_chord d.atlas.geo 0 j (fun e => ng (.inl e.symm))
        (fun e => ng (.inr (by revert e; fin_cases j <;> decide))) adj)
    rw [one_mul]
    exact_mod_cast (show Moment.count P G h (l i) ≤
      Moment.count P G h (l 0) + Moment.count P G h (l j) by
      omega)
  exact_mod_cast (show Moment.count P G h (l i) ≤ 2 *
    (Moment.count P G h (l 0) + Moment.count P G h (l j)) by
    omega)

end Passage

end
end FourColor.Augment.Local.Port.Dual.Rolling
