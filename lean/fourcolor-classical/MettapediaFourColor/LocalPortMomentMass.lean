import MettapediaFourColor.LocalPortMomentTriangle

/-!
# Counting defects on the same vertex set

An opening at an edge is a colouring with exactly that conflict. The
colour at each removed vertex remains as a free coordinate when the
exterior is counted. Averaging over a replacement colour costs precisely
a factor of four, even when the exterior has isolated vertices.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {G H : SimpleGraph W} {p : W → Ink} {u v : W}

def Defect (G : SimpleGraph W) (u v : W) (p : W → Ink) :=
  p u = p v ∧ ∀ ⦃i j⦄, G.Adj i j → p i = p j → (i = u ∧ j = v) ∨ (i = v ∧ j = u)

def erase (G : SimpleGraph W) (I : W → Prop) : SimpleGraph W where
  Adj i j := ¬I i ∧ ¬I j ∧ G.Adj i j
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

theorem Defect.outside {q : W → Ink} {I : W → Prop} (d : Defect G u v q)
    (hu : I u) (same : ∀ i, ¬I i → q i = p i) : Vertex.Proper (erase G I) p := by
  intro i j h e
  have eq := d.2 h.2.2 ((same i h.1).trans (e.trans (same j h.2.1).symm))
  rcases eq with ⟨rfl,_⟩|⟨_,rfl⟩
  · exact h.1 hu
  exact h.2.1 hu

variable [Fintype W] [DecidableEq W]

def mass (G : SimpleGraph W) (u v : W) : ℤ :=
  ∑ p : W → Ink, if Defect G u v p then (1:ℤ) else 0

theorem positive (d : Defect G u v p) : 0 < mass G u v := by
  apply Finset.sum_pos'
  · intro q _
    split <;> decide
  exact ⟨p,Finset.mem_univ _,by rw [ite_eq_left d]; decide⟩

theorem symmetry (G : SimpleGraph W) (u v : W) : mass G u v = mass G v u := by
  refine Finset.sum_congr rfl fun p _ => ?_
  have eq : Defect G u v p ↔ Defect G v u p :=
    ⟨fun h => ⟨h.1.symm,fun _ _ e t => (h.2 e t).symm⟩,
     fun h => ⟨h.1.symm,fun _ _ e t => (h.2 e t).symm⟩⟩
  simp only [eq]

theorem fourfold (x : W) (f : (W → Ink) → ℤ) :
    ∑ p : W → Ink, ∑ a : Ink, f (Function.update p x a) = 4 * ∑ p, f p := by
  let t (r : (W → Ink) × Ink) := (Function.update r.1 x r.2,r.1 x)
  have inv : Function.Involutive t := by
    rintro ⟨p,a⟩
    simp [t]
  let e : (W → Ink) × Ink ≃ (W → Ink) × Ink := ⟨t,t,inv,inv⟩
  have h := Equiv.sum_comp e (fun r => f r.1)
  conv_lhs at h => rw [Fintype.sum_prod_type]
  conv_rhs at h => rw [Fintype.sum_prod_type]
  change (∑ p : W → Ink, ∑ a : Ink, f (Function.update p x a)) =
    ∑ p, ∑ _ : Ink, f p at h
  rw [h,Finset.sum_comm,← Triangle.four_eq]
  unfold Triangle.four
  ring


end
end FourColor.Augment.Local.Port.Dual.Moment
