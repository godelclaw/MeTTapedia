import MettapediaFourColor.LocalPortTriadStar

/-!
# Counting the two failures through each triangle of a pentagonal opening
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Triad
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
namespace Gram
variable {W : Type} {G : SimpleGraph W} {x y u v l : W} {z : Fin 5 → W}
  {p : W → Ink} {P Q : Fin 5 → W → Ink} {t : Fin 5}
variable {a b : W → Trit} {r : Fin 5 → W}

theorem squared : ∀ a : Trit, a ≠ 0 → a^2 = 1 := by decide +kernel

theorem swap_sign {f : W → W → Trit} (m : ∀ i j, f i j = f j i) :
    orientation f u v l = -orientation f l v u := by
  rw [orientation,orientation,m u v,m v l,neg_sub]

theorem slide {f : W → W → Trit} (s : Conserves G f)
    (e : G.Adj u v) (b : G.Adj v l) (g : G.Adj l u) :
    orientation f v l u = orientation f u v l := (turn_value _ _ _ (s e b g)).1

def ledger (x : W) (P : Fin 5 → W → Ink) (u v l : W) :=
  ∑ i, (orientation (extend x (P i)) u v l)^2

theorem case_wedge : ∀ i t : Fin 5, window (i-t) = 0 ↔ i = t+1 ∨ i+1 = t+1 := by
  decide +kernel

theorem first_wedge (d : Blink.Disk G x z) (m : Input G x z t p)
    (e : G.Adj x v) (b : G.Adj v l) (g : G.Adj l x) :
    orientation (extend x p) x v l = 0 ↔ v = z (t+1) ∨ l = z (t+1) := by
  obtain ⟨i,rfl⟩ := d.full _ e
  obtain ⟨j,rfl⟩ := d.full _ g.symm
  have rw0 (s) := (window_at d.toRing m.row s).2
  rw [(rim_injective d).eq_iff,(rim_injective d).eq_iff]
  rcases d.cycle _ _ b with rfl|rfl
  · rw [rw0,case_wedge]
  rw [← slide (m.sums d.toRing d.cycle) e b g,swap_sign (mirrored x p),
    neg_eq_zero,rw0,case_wedge,or_comm]

theorem first_ledger (d : Blink.Disk G x z) (m : ∀ i, Input G x z i (P i))
    (e : G.Adj x v) (b : G.Adj v l) (g : G.Adj l x) : ledger x P x v l = 0 := by
  have tot : ∀ j : Fin 5, ∑ i, window (j-i) ^ 2 = 0 := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    decide +kernel
  obtain ⟨i,rfl⟩ := d.full _ e
  obtain ⟨j,rfl⟩ := d.full _ g.symm
  unfold ledger
  rcases d.cycle _ _ b with rfl|rfl
  · exact (Finset.sum_congr rfl fun s _ =>
      congrArg (· ^ 2) (window_at d.toRing (m s).row i).2).trans
      (tot i)
  refine Eq.trans ?_ (tot j)
  apply Finset.sum_congr rfl
  intro s _
  have cs := (m s).sums d.toRing d.cycle
  rw [← slide cs e b g,swap_sign (mirrored x (P s)),neg_sq,
    (window_at d.toRing (m s).row j).2]

end Gram

end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
