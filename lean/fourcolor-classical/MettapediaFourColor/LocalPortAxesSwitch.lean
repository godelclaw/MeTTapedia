import MettapediaFourColor.LocalPortAxesPalette

/-!
# Realizing the chosen part of a cut with one whole-component switch
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Axes

variable {W : Type} {H : SimpleGraph W} {p : W → Ink} {a : Ink}
  {z : Fin 6 → W} {i j r : Fin 6}

abbrev Edges (H : SimpleGraph W) (z : Fin 6 → W) := ∀ i, H.Adj (z i) (z (i+1))

theorem reach (edges : Edges H z) (ok : Vertex.Proper H p) (nz : a ≠ 0)
    (cut : Separates H p a z i j) (small : Short (p ∘ z) a i j r) (k) :
    (Vertex.chains H p a).Reachable (z r) (z k) ↔ Touch (p ∘ z) a i j r k := by
  constructor
  · intro step
    refine ⟨cut.fixed step,?_⟩
    change bit a (p (z k)) = _
    rcases Vertex.two_colours step with h|h
    · rw [h]; rfl
    rw [h,same_bit]; rfl
  have join (l m) (e : H.Adj (z l) (z m)) (b : bit a (p (z m)) = bit a (p (z l))) :
      (Vertex.chains H p a).Reachable (z l) (z m) := by
    refine (show (Vertex.chains H p a).Adj (z l) (z m) from ⟨e,?_⟩).reachable
    exact (show ∀ x y d : Ink, x ≠ y → d ≠ 0 → bit d y = bit d x → x + y = d
      by decide +kernel) _ _ _ (ok e) nz b
  intro t
  rcases small k t with eq|eq|eq
  · exact eq ▸ Reachable.rfl
  · subst k
    exact join _ _ (edges r) t.2
  subst r
  exact join _ _ (edges k).symm t.2

theorem perform (edges : Edges H z) (ok : Vertex.Proper H p) (nz : a ≠ 0)
    (cut : Separates H p a z i j) (small : Short (p ∘ z) a i j r) :
    Vertex.flip H p a (z r) ∘ z = change (p ∘ z) a i j r := by
  funext k
  simp only [Function.comp_apply,Vertex.flip,change,reach edges ok nz cut small]

theorem descend (disk : Divides H z) (edges : Edges H z) (ok : Vertex.Proper H p)
    (need : ¬Done (p ∘ z)) :
    ∃ q, Vertex.Step H p q ∧ cost (q ∘ z) < cost (p ∘ z) := by
  obtain ⟨a,i,nz,t,h⟩ := choose (fun i => ok (edges i)) need
  obtain ⟨j,ne,u,c⟩ := disk p a i t
  obtain ⟨r,m,l⟩ := h j ne u
  refine ⟨_,⟨a,nz,z r,rfl⟩,?_⟩
  rwa [perform edges ok nz c m]

end Axes

end
end FourColor.Augment.Local.Port.Dual.Moment
