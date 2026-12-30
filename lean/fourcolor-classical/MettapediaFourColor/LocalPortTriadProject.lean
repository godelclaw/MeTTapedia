import MettapediaFourColor.LocalPortTriadExtend

/-!
# Two tests for any number of colourings of one opening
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
  {I : Type} [Fintype I] {P : I → W → Ink} {c : I → Trit} {K : I → Fin 5}

def fieldSum (x : W) (P : I → W → Ink) (c : I → Trit) :=
  combine (fun s => extend x (P s)) c

def RimTest (K : I → Fin 5) (c : I → Trit) :=
  ∀ i, ∑ s, c s * window (i - K s) ≠ 0

def Safe (H : SimpleGraph W) (P : I → W → Ink) (c : I → Trit) :=
  ∀ ⦃i j k⦄, H.Adj i j → H.Adj j k → H.Adj k i →
    ∑ s, c s * spin (P s) i j k ≠ 0

theorem preserves (k : Ring G x z) (cyc : Blink.Cyclic G z)
    (t : ∀ s, Input G x z (K s) (P s)) (c : I → Trit) :
    Conserves G (fieldSum x P c) := weighted (fun s => (t s).sums k cyc) c

theorem field_symm (x : W) (P : I → W → Ink) (c : I → Trit) (i j : W) :
    fieldSum x P c i j = fieldSum x P c j i :=
  reflect (fun s => mirrored x (P s)) c i j

theorem rim_read (k : Ring G x z) (t : ∀ s, Input G x z (K s) (P s))
    (c : I → Trit) (i : Fin 5) :
    orientation (fieldSum x P c) x (z i) (z (i+1)) = ∑ s, c s * window (i-K s) := by
  unfold fieldSum
  rw [weighted_spin]
  exact Finset.sum_congr rfl fun s _ => congrArg (c s * ·) (window_at k (t s).row i).2

theorem outer_read (P : I → W → Ink) (c : I → Trit) (a : u ≠ x) (b : v ≠ x) (d : w ≠ x) :
    orientation (fieldSum x P c) u v w = ∑ s, c s * spin (P s) u v w := by
  unfold fieldSum
  rw [weighted_spin]
  simp only [orientation,extend,ite_eq_right a,ite_eq_right b,ite_eq_right d,spin]

theorem rim_pass (k : Ring G x z) (cyc : Blink.Cyclic G z)
    (t : ∀ s, Input G x z (K s) (P s)) (m : RimTest K c)
    (a : G.Adj x u) (b : G.Adj u v) (d : G.Adj v x) :
    orientation (fieldSum x P c) x u v ≠ 0 := by
  have h (i : Fin 5) := (rim_read k t c i).trans_ne (m i)
  obtain ⟨i,rfl⟩ := k.full _ a
  obtain ⟨j,rfl⟩ := k.full _ d.symm
  rcases cyc i j b with rfl|rfl
  · exact h i
  have e := preserves k cyc t c d.symm b.symm a.symm
  have y := (trace _ _ _ e).mpr (h j)
  apply (trace _ _ _ (preserves k cyc t c a b d)).mp
  rw [field_symm x P c x _,field_symm x P c (z (j+1)) (z j),field_symm x P c (z j) x]
  convert y using 1
  ac_rfl


end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
