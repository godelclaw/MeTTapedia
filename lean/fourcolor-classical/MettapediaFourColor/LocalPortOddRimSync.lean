import MettapediaFourColor.LocalPortOddRimObstruction

/-!
# One movable seam synchronizes arbitrary legal starts
-/
namespace FourColor.Augment.Local.Port.Dual.OddRim
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Moment.Chamber Moment.Chamber.Layer Moment.Chamber.Layer.Batch
open FiniteBipyramid
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

open Crown (ink)

variable {p q : Site k → Ink}

theorem another (hp : Vertex.Proper (polesOff k) p) (j : Index k) :
    ∃ i, i ≠ j ∧ (p (rim i)).2 ≠ (p (rim (i+1))).2 := by
  by_contra! h
  let a := fun i => (p (rim i)).2
  have rot : ∑ i, a (i+1) = ∑ i, a i := Equiv.sum_comp (Equiv.addRight (1 : Index k)) a
  have zero : ∑ i, (a i - a (i+1)) = 0 := by rw [Finset.sum_sub_distrib,rot,sub_self]
  rw [Finset.sum_eq_single j (fun i _ ne => sub_eq_zero.mpr (h i ne)) (by simp)] at zero
  have same (i) : a i = a (i+1) := by
    by_cases ne : i = j
    · subst i; exact sub_eq_zero.mp zero
    exact h i ne
  have count := Layer.even_ring (fun i => (p (rim i)).1)
    (fun i r => hp (next i) (Prod.ext r (same i)))
  obtain ⟨_,eq⟩ := count
  omega

theorem join_at (hp : Vertex.Proper (polesOff k) p) (j : Index k) :
    ToTarget (polesOff k) p (finish j) (ink 2) (ink 1) ↔
      (p (rim j)).2 ≠ (p (rim (j+1))).2 := by
  rw [target_iff hp (restrict (final_full j)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)]
  have l (x : Index k) : Batch.cut (ink 2) p (rim x) = (p (rim x)).2 := Layer.bit_eq _
  have r (x : Index k) : Batch.cut (ink 1) (finish j) (rim x) = seam j x := by
    have eq : ∀ a : Ink, bit (ink 1) a = a.1 := by decide +kernel
    rw [Batch.cut,eq]; rfl
  constructor
  · intro h bad
    exact h (next j) (by rw [l,l,bad]) (by rw [r,r]; exact (one_seam j j).mpr rfl)
  rintro ne _ _ ⟨adj,⟨x,rfl⟩,⟨y,rfl⟩⟩ s t
  rw [l,l] at s
  rw [r,r] at t
  rcases consecutive adj with rfl|rfl
  · obtain rfl := (one_seam j x).mp t
    exact ne s
  obtain rfl := (one_seam j y).mp t.symm
  exact ne s.symm

def Three (p q : Site k → Ink) :=
  ∃ r s, Round (polesOff k) p r (ink 2) ∧ Round (polesOff k) r s (ink 1) ∧
    Round (polesOff k) s q (ink 2)

/-- The target seam may be fixed even before the initial field is known. -/
theorem synchronize (hp : Vertex.Proper (polesOff k) p) (j : Index k) :
    Three p (initial j) := by
  obtain ⟨i,ne,diff⟩ := another hp j
  obtain ⟨r,s,t⟩ := (join_at hp i).mpr diff
  obtain ⟨u,v,w⟩ := (fixed_pair j i (start j) (fun _ => rfl)).mpr ne.symm
  have back {a b : Site k → Ink} {d : Ink} (h : Round (polesOff k) a b d) :
      Round (polesOff k) b a d :=
    (Batch.round_iff h.nz).mpr ⟨h.last,h.start,fun x => (h.fixed x).symm⟩
  exact ⟨r,u,s,t.merge (back w),back v⟩

end
end FourColor.Augment.Local.Port.Dual.OddRim
