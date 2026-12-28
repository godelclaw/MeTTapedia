import MettapediaFourColor.LocalPortOddRim

/-!
# The same target on an odd bipyramid for all but one start
-/
namespace FourColor.Augment.Local.Port.Dual.OddRim
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Moment.Chamber Moment.Chamber.Layer Moment.Chamber.Layer.Batch
open FiniteBipyramid
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

def initial (i : Index k) : Site k → Ink
  | .inl x => (if x = i then 1 else 0, seam i x)
  | .inr _ => (1,1)

def finish (i : Index k) (v : Site k) : Ink := ((initial i v).2,(initial i v).1)

theorem proper_next (i x : Index k) : initial i (rim x) ≠ initial i (rim (x+1)) := by
  intro eq
  have same := (one_seam i x).mp (congrArg Prod.snd eq)
  subst x
  have ne : i+1 ≠ i := by
    simpa only [cycle,finRotate_apply] using no_fixed (2 * k) i
  have val := congrArg Prod.fst eq
  simp [initial,ne] at val

theorem initial_full (i : Index k) :
    Vertex.Proper (FiniteBipyramid.graph (2 * k)) (initial i) := by
  have off (x : Index k) (a : Bool) : initial i (rim x) ≠ initial i (.inr a) := by
    by_cases h : x = i
    · subst x
      have zero : seam i (i+1) = 0 := by simp [seam]
      have key := ((one_seam i i).mpr rfl).trans zero
      simp [initial,key]
    simp [initial,h]
  rintro (x|x) (y|y) h
  · rcases consecutive h with rfl|rfl
    · exact proper_next i _
    exact (proper_next i _).symm
  · exact off x y
  · exact (off y x).symm
  · exact (BipyramidDarts.poles_not_adj (cycle (2 * k)) 0 (no_fixed _) x y h).elim

theorem final_full (i : Index k) :
    Vertex.Proper (FiniteBipyramid.graph (2 * k)) (finish i) := by
  intro x y h eq
  exact initial_full i h (Prod.ext (congrArg Prod.snd eq) (congrArg Prod.fst eq))

theorem start (i : Index k) : Vertex.Proper (polesOff k) (initial i) :=
  fun _ _ h => initial_full i h.1

theorem restrict {p : Site k → Ink} (h : Vertex.Proper (FiniteBipyramid.graph (2 * k)) p) :
    Vertex.Proper (polesOff k) p := fun _ _ e => h e.1

open Crown (ink)

theorem fixed_pair {p : Site k → Ink} (i j : Index k) (good : Vertex.Proper (polesOff k) p)
    (readout : ∀ x, (p (rim x)).2 = seam i x) :
    ToTarget (polesOff k) p (finish j) (ink 2) (ink 1) ↔ i ≠ j := by
  rw [target_iff good (restrict (final_full j)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)]
  have l (x : Index k) : Batch.cut (ink 2) p (rim x) = seam i x := by
    rw [Batch.cut,Layer.bit_eq,readout]
  have r (x : Index k) : Batch.cut (ink 1) (finish j) (rim x) = seam j x := by
    have eq : ∀ a : Ink, bit (ink 1) a = a.1 := by decide +kernel
    rw [Batch.cut,eq]; rfl
  constructor
  · intro t h
    subst j
    have w := (one_seam i i).mpr rfl
    exact t (next i) (by rw [l,l,w]) (by rw [r,r,w])
  rintro ne _ _ ⟨adj,⟨x,rfl⟩,⟨y,rfl⟩⟩ s t
  rw [l,l] at s
  rw [r,r] at t
  rcases consecutive adj with rfl|rfl
  · exact ne (((one_seam i x).mp s).symm.trans ((one_seam j x).mp t))
  exact ne (((one_seam i y).mp s.symm).symm.trans ((one_seam j y).mp t.symm))

end
end FourColor.Augment.Local.Port.Dual.OddRim
