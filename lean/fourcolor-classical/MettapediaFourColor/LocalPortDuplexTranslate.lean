import MettapediaFourColor.LocalPortDuplexChoice

/-!
# Transporting a shared difference between boundary words
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Duplex
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore RimWord Port.Dual.Moment
variable {W : Type} {G H : SimpleGraph W} {x y i j : W} {p q r : W → Ink}
  {a b c d e f t : Ink} {z : Fin 6 → W} {S : Finset (W → Ink)}
  {w : Word 6}

open PlanarCuts
def mask (p q : W → Ink) := fun i => if p i = q i then (0 : F2) else 1

theorem mask_read (l : Line p q e) (h : Vertex.Proper H p) (j : Vertex.Proper H q)
    (u : e ≠ 0) : Flat H p e (mask p q) := by
  intro i k adj b
  have v : p i + e = p k :=
    (show ∀ x y e : Ink, e ≠ 0 → x ≠ y → bit e x = bit e y → x+e = y by
      decide +kernel) _ _ _ u (h adj) b
  have t : p k + e = p i := by
    rw [← v,add_comm (p i),add_comm _ e,finish]
  unfold mask
  rcases l i with g|g <;> rcases l k with r|r
  · rw [ite_eq_left g,ite_eq_left r]
  · exact (j adj (g.symm.trans (t.symm.trans r))).elim
  · exact (j adj (g.symm.trans (v.trans r))).elim
  have s := h adj
  rw [ite_eq_right (fun k => s (k.trans (g.symm.trans v))),
    ite_eq_right (fun k => s.symm (k.trans (r.symm.trans t)))]

/-- At fixed unused labels a change vanishing on the six contacts
can be applied to every field on the same line. -/
theorem parallel [Finite W] (cl : Moment.Closed (away2 G x y) S)
    {w' : Word 6} (hp : p ∈ fibre S x y z w t t) (hq : q ∈ fibre S x y z w t t)
    (hr : r ∈ fibre S x y z w' t t) (u : e ≠ 0)
    (l : Line p q e) (k : Line p r e) (ne : p ≠ q) :
    ∃ s ∈ fibre S x y z w' t t, r ≠ s ∧ Line r s e := by
  obtain ⟨p₀,i,j,v⟩ := at_fibre.mp hp
  obtain ⟨p₁,i',j',v'⟩ := at_fibre.mp hq
  obtain ⟨p₂,i'',j'',v''⟩ := at_fibre.mp hr
  have g := k.same (mask_read l (cl.good _ p₀) (cl.good _ p₁) u)
  have f := Binary.Restore.along cl p₂ ((g.run (cl.good r p₂) u).route u)
  have a (i) (eq : p i = q i) : paint r e (mask p q) i = r i :=
    ite_eq_left (show mask p q i = 0 from ite_eq_left eq)
  refine ⟨_,at_fibre.mpr ⟨f,(a _ (i.trans i'.symm)).trans i'',
    (a _ (j.trans j'.symm)).trans j'',?_⟩,?_,track _ _ _⟩
  · funext i
    exact (a _ (congrFun (v.trans v'.symm) i)).trans (congrFun v'' i)
  intro j
  apply ne
  funext i
  by_contra b
  have c := congrFun j i
  simp [mask,paint,b,u] at c

end
end FourColor.Augment.Local.Port.Vertex.Tally.Duplex
