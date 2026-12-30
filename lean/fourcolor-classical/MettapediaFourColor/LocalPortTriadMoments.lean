import MettapediaFourColor.LocalPortTriadLedger

/-!
# Why two adjacent pentagons escape every weighted square obstruction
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

structure Spot (G : SimpleGraph W) where
  i : W
  j : W
  k : W
  ij : G.Adj i j
  jk : G.Adj j k
  ki : G.Adj k i

def sample (d : Spot G) (f : W → W → Trit) := orientation f d.i d.j d.k

theorem pointwise (dx : Blink.Disk G x z) (dy : Blink.Disk G y r) (h : Bridge G x y a b)
    (linking : z (t + 1) = y) (m : ∀ i, Input G x z i (P i)) (n : ∀ i, Input G y r i (Q i))
    (d : Spot G) :
    (sample d (joint x y a b))^2 -
      ledger x P d.i d.j d.k - ledger y Q d.i d.j d.k - (sample d (extend x (P t)))^2 = 1 := by
  have act := (h.read d.ij d.jk d.ki).2
  have both := adjacent_zero dx (m t) d.ij d.jk d.ki
  rw [linking] at both
  rw [ledger_value dx m d.ij d.jk d.ki,ledger_value dy n d.ij d.jk d.ki]
  unfold sample
  by_cases hx : hit x d.i d.j d.k <;> by_cases hy : hit y d.i d.j d.k
  · rw [ite_eq_left hx,ite_eq_left hy,squared _ (act.mpr (.inl hx)),both.mpr ⟨hx,hy⟩]
    decide +kernel
  · rw [ite_eq_left hx,ite_eq_right hy,squared _ (act.mpr (.inl hx)),
      squared _ (fun h => hy (both.mp h).2)]
    decide +kernel
  · rw [ite_eq_right hx,ite_eq_left hy,squared _ (act.mpr (.inr hy)),
      squared _ (fun h => hx (both.mp h).1)]
    decide +kernel
  · have away := not_ne_iff.mp (mt act.mp (not_or.mpr ⟨hx,hy⟩))
    rw [ite_eq_right hx,ite_eq_right hy,away,squared _ (fun h => hx (both.mp h).1)]
    decide +kernel

variable {X I : Type} [Fintype X] {w : X → Trit} {d : X → Spot G} {F : I → W → W → Trit}

def moment (d : X → Spot G) (w : X → Trit) (f : W → W → Trit) :=
  ∑ j, w j * (sample (d j) f)^2

theorem Barrier.annihilates {i : I} (h : Barrier w (fun x i => sample (d x) (F i))) :
    moment d w (F i) = 0 := by
  simpa only [moment,pow_two,← mul_assoc] using h.cancel i i

theorem five_moments (d : X → Spot G) (w : X → Trit) (x : W) (P : Fin 5 → W → Ink) :
    ∑ i, moment d w (extend x (P i)) =
      ∑ j, w j * ledger x P (d j).i (d j).j (d j).k := by
  unfold moment
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm

theorem balance (dx : Blink.Disk G x z) (dy : Blink.Disk G y r) (h : Bridge G x y a b)
    (linking : z (t + 1) = y) (m : ∀ i, Input G x z i (P i)) (n : ∀ i, Input G y r i (Q i))
    (d : X → Spot G) (w : X → Trit) :
    moment d w (joint x y a b) - (∑ i, moment d w (extend x (P i))) -
      (∑ i, moment d w (extend y (Q i))) - moment d w (extend x (P t)) = ∑ j, w j := by
  rw [five_moments,five_moments]
  unfold moment
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_sub,← mul_sub,← mul_sub,pointwise dx dy h linking m n,mul_one]

end Gram

end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
