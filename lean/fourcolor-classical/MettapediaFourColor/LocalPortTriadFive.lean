import MettapediaFourColor.LocalPortTriadMixture
import MettapediaFourColor.LocalPortTriadSupply

/-!
# Five alternating positions and the four-against-one obstruction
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
variable {W : Type} {G : SimpleGraph W} {x u v w : W} {p : W → Ink} {z : Fin 5 → W}
  {k : Fin 5}
  {P : Fin 5 → W → Ink}

def alternating (i : Fin 5) : Trit := ![1,2,1,2,1] i

def Dissent (a : Fin 5 → Trit) := ∃ i, ∀ j, j ≠ i → a j = -a i

def votes (P : Fin 5 → W → Ink) (u v w : W) (s : Fin 5) := alternating s * spin (P s) u v w

def Margin (H : SimpleGraph W) (P : Fin 5 → W → Ink) :=
  ∀ ⦃u v w⦄, H.Adj u v → H.Adj v w → H.Adj w u → ¬ Dissent (votes P u v w)

theorem signs_five (a : Fin 5 → Trit) (b : ∀ i, a i ≠ 0) :
    ∑ i, a i = 0 ↔ Dissent a := by
  have t : ∀ j k l m n : Trit, j ≠ 0 → k ≠ 0 → l ≠ 0 → m ≠ 0 → n ≠ 0 →
      (j + (k + (l + (m + n))) = 0 ↔ Dissent ![j,k,l,m,n]) := by unfold Dissent; decide +kernel
  have r : ![a 0,a 1,a 2,a 3,a 4] = a := by funext i; fin_cases i <;> rfl
  have h := t _ _ _ _ _ (b 0) (b 1) (b 2) (b 3) (b 4)
  rw [r] at h
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  exact h

theorem five_rim : RimTest id alternating := by
  unfold RimTest
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  decide +kernel

theorem nonzero (u : Vertex.Proper G p) (e : G.Adj x v) (f : G.Adj v w) (g : G.Adj w x) :
    spin p x v w ≠ 0 := (same_three _ _ _ (u e) (u f) (u g)).2

theorem signs_at (t : ∀ i, Vertex.Proper G (P i))
    (e : G.Adj u v) (f : G.Adj v w) (g : G.Adj w u) :
    ∑ i, alternating i * spin (P i) u v w = 0 ↔ Dissent (votes P u v w) :=
  signs_five _ fun i => mul_ne_zero ((show ∀ j, alternating j ≠ 0 by decide +kernel) i)
    (nonzero (t i) e f g)

theorem full_margin (h : ∀ i, Vertex.Proper G (P i)) :
    Safe G P alternating ↔ Margin G P := by
  constructor
  · intro m u v w a b c
    exact (signs_at h a b c).not.mp (m a b c)
  intro m u v w a b c
  exact (signs_at h a b c).not.mpr (m a b c)

theorem select_five [Finite W] (d : Blink.Disk G x z) (v : Vertex.Proper (holeAt G x) p)
    (no : Cannot G x p) : ∃ P : Fin 5 → W → Ink, ∀ i, Vertex.Route (holeAt G x) p (P i) ∧
      Input G x z i (P i) := by
  choose q b using cover d v no
  exact ⟨q,fun i => ⟨(b i).1,Vertex.route_proper v (b i).1,(b i).2⟩⟩


end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
