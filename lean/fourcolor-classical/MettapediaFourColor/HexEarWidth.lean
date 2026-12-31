import MettapediaFourColor.HexEarPoles
import MettapediaFourColor.ShoreRibbon
import MettapediaFourColor.LocalPortFloodPentagon
import MettapediaFourColor.LocalPortRollingAcross

/-!
# Wide sites prohibit short connections across the interior
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexEar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region RimWord RingCut
open SimpleGraphDartRotation
variable {W : Type} {H : SimpleGraph W} {A B L R : Set W} {z z' : Fin 6 → W} {x y : W} {ρ : Data H}

def Wide (H : SimpleGraph W) (A : Set W) (z : Fin 6 → W) (i : Fin 6) :=
  ∃ x ∈ near H A (z i), ∃ y ∈ near H A (z i), x ≠ y

variable (s : Fence H A B z)
include s

theorem short_chord {i j : Fin 6} (a : j ≠ i + 1) (b : i ≠ j + 1) :
    ¬ H.Adj (z i) (z j) := fun e => (s.chord _ _ e).elim a b

variable [H.LocallyFinite] (geo : WheelGeometricDomain.Data ρ)
include geo

theorem span {i : Fin 6} (w : Wide H A z i) (r : Ribbon H A z)
    (n : x ∈ A) (a : H.Adj (z (i - 1)) x) (b : H.Adj (z (i + 1)) x) : False := by
  have e : H.Adj (z i) (z (i - 1)) := by simpa using (s.rim (i - 1)).symm
  have ne : z i ≠ x := fun k => (s.outside i).1 (k.symm ▸ n)
  have sep : z (i - 1) ≠ z (i + 1) :=
    s.dist.ne ((show ∀ i : Fin 6, i - 1 ≠ i + 1 by decide +kernel) i)
  have far : ¬ H.Adj (z (i - 1)) (z (i + 1)) :=
    short_chord s ((show ∀ i : Fin 6, i + 1 ≠ i - 1 + 1 by decide +kernel) i)
      ((show ∀ i : Fin 6, i - 1 ≠ i + 1 + 1 by decide +kernel) i)
  have q := (geo.four_cycle_chord _ _ _ _ e a b.symm (s.rim i).symm ne sep).resolve_right far
  have lone {v} (h : v ∈ near H A (z i)) : v = x := by
    by_contra off
    obtain ⟨u,l,g⟩ := (r.arc i).edge (x := x) ⟨n,q⟩ h (Ne.symm off)
    have same := Rolling.unique_other geo q e a.symm (s.rim i) b.symm sep l.2 g
      (fun t => (s.outside _).1 (t.symm ▸ l.1))
    exact (s.outside _).1 (same.symm ▸ l.1)
  obtain ⟨u,t,v,k,d⟩ := w
  exact d ((lone t).trans (lone k).symm)

/-- If two opposite sites share an interior neighbour, either a chord
is present or the induced pentagon is filled. In either case four
successive sites share an interior neighbour. -/
theorem diametric (i : Fin 6) (n : x ∈ A) (a : H.Adj (z i) x)
    (b : H.Adj (z (i + 3)) x) :
    ∃ t ∈ A, H.Adj (z i) t ∧ H.Adj (z (i + 1)) t ∧
      H.Adj (z (i + 2)) t ∧ H.Adj (z (i + 3)) t := by
  have no (j : Fin 6) : z j ≠ x := fun e => (s.outside j).1 (e.symm ▸ n)
  have p := s.rim i
  have q : H.Adj (z (i + 1)) (z (i + 2)) := by
    rw [← (show ∀ i : Fin 6, i + 1 + 1 = i + 2 by decide +kernel) i]
    exact s.rim _
  have f : H.Adj (z (i + 2)) (z (i + 3)) := by
    rw [← (show ∀ i : Fin 6, i + 2 + 1 = i + 3 by decide +kernel) i]
    exact s.rim _
  have apart := s.dist.ne ((show ∀ i : Fin 6, i ≠ i + 3 by decide +kernel) i)
  have far : ¬ H.Adj (z i) (z (i + 3)) :=
    short_chord s ((show ∀ i : Fin 6, i + 3 ≠ i + 1 by decide +kernel) i)
      ((show ∀ i : Fin 6, i ≠ i + 3 + 1 by decide +kernel) i)
  obtain ⟨t,t1,t2,t0,t3⟩ := Height.Flood.across geo p.symm q f a b (no _) (no _) apart far
    (short_chord s ((show ∀ i : Fin 6, i + 3 ≠ i + 1 + 1 by decide +kernel) i)
      ((show ∀ i : Fin 6, i + 1 ≠ i + 3 + 1 by decide +kernel) i))
    (short_chord s ((show ∀ i : Fin 6, i ≠ i + 2 + 1 by decide +kernel) i)
      ((show ∀ i : Fin 6, i + 2 ≠ i + 1 by decide +kernel) i))
  refine ⟨t,?_,t0,t1,t2,t3⟩
  by_contra h
  have adj := (geo.four_cycle_chord _ _ _ _ a b.symm t3 t0.symm apart
    (fun e => h (e ▸ n))).resolve_left far
  obtain ⟨j,rfl⟩ := s.all _ h (fun k => s.cut n k adj)
  exact (show ∀ i j : Fin 6, (j = i + 1 ∨ i = j + 1) →
    ¬ (j = i + 3 + 1 ∨ i + 3 = j + 1) by decide +kernel) i j (s.chord _ _ t0) (s.chord _ _ t3)

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
