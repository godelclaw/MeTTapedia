import MettapediaFourColor.LocalPortBatchHole

/-!
# Single-site extension without keeping a chosen start fixed
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)

namespace Batch
variable {W : Type} {G H : SimpleGraph W} {p q r : W → Ink} {d e : Ink} {b : W → F2}

variable {x : W} {s : F2} {c : W → F2}

theorem side_iff (h : Viable (Hole G x) b) :
    Viable G (moveBit x s b) ↔ ¬OddPair G x b s := by
  refine ⟨?_,restore_side h⟩
  rintro ok ⟨i,j,hi,hj,t,odd⟩
  obtain ⟨a,pair⟩ := viable_iff.mp ok
  have r : ∀ ⦃u v⦄, (graph (Hole G x) b).Adj u v → a u ≠ a v := by
    rintro u v ⟨⟨e,left,right⟩,eq⟩
    exact pair ⟨e,by simp only [moveBit,ite_eq_right left,ite_eq_right right,eq]⟩
  have far (u) (e : Target G x b s u) : a x ≠ a u :=
    pair ⟨e.1,by simp [moveBit,e.1.ne.symm,e.2]⟩
  have even := (parity t a r).mpr
    ((show ∀ x y z : F2, x ≠ y → x ≠ z → y = z by decide +kernel)
      _ _ _ (far i hi) (far j hj))
  omega

theorem reassign (h : Viable (Hole G x) b) (s : F2) :
    Path (Hole G x) b (moveBit x s b) := by
  obtain ⟨a,r⟩ := viable_iff.mp h
  have u : Together (Hole G x) b a := fun _ _ e eq => r ⟨e,eq⟩
  refine (Relation.ReflTransGen.single u).tail (Together.symm ?_)
  intro i j e eq
  rw [moveBit,moveBit,ite_eq_right e.2.1,ite_eq_right e.2.2] at eq
  exact u e eq

theorem single_site_iff [Finite W] (hp : Vertex.Proper (Hole G x) p) (u : d ≠ 0) :
    (¬∃ r, Vertex.Route (Hole G x) p r ∧ Vertex.Proper G r) ↔
      ∀ b, Path (Hole G x) (cut d p) b → ∀ s, OddPair G x b s := by
  rw [route_iff outside_le hp u]
  constructor
  · intro no b h s
    have old := viable_path (cut_viable hp u) h
    exact Classical.byContradiction fun fail =>
      no ⟨_,h.trans (reassign old s),restore_side old fail⟩
  rintro all ⟨b,h,g⟩
  have keep : moveBit x (b x) b = b := by
    funext i
    unfold moveBit
    split <;> simp_all
  exact (side_iff (viable_path (cut_viable hp u) h)).mp (keep.symm ▸ g) (all b h (b x))

theorem site_repair [Finite W] (hp : Vertex.Proper (Hole G x) p) (u : d ≠ 0)
    (w : Path (Hole G x) (cut d p) b) (free : ¬OddPair G x b s) :
    ∃ r, Vertex.Route (Hole G x) p r ∧ Vertex.Proper G r := by
  have old := viable_path (cut_viable hp u) w
  exact from_path outside_le hp u (w.trans (reassign old s)) (restore_side old free)

end Batch
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
