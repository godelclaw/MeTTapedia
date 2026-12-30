import MettapediaFourColor.LocalPortTriadStrandCut

/-!
# Vertex cuts and whole-component selections coincide on every side
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Triad
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore Gram
namespace Strand
variable {W : Type} {G : SimpleGraph W} {i j k : W} {s t : Spot G}
  {a b c : W → W → Trit} {U V : Spot G → Prop}

variable {x : W} {z : Fin 5 → W} {m : Fin 5} {p q l : W → Ink}
variable {L R : W → Bool}

theorem Cut.triangle (h : Cut G a L) (thin : Thin G a) (t : Spot G) :
    (a t.i t.j ≠ 0 → (Crosses L t ↔ L t.i ≠ L t.j)) ∧
    (a t.j t.k ≠ 0 → (Crosses L t ↔ L t.j ≠ L t.k)) ∧
    (a t.k t.i ≠ 0 → (Crosses L t ↔ L t.k ≠ L t.i)) := by
  have x := h t.ij
  have y := h t.jk
  have z := h t.ki
  have u := thin.gap t.ij t.jk t.ki
  unfold Crosses
  grind

theorem Cut.edge (h : Cut G a L) (thin : Thin G a) (e : side t i j) (v : a i j ≠ 0) :
    Crosses L t ↔ L i ≠ L j := by
  obtain ⟨x,y,z⟩ := h.triangle thin t
  rcases e with ⟨ne,b|b|b,c|c|c⟩ <;> subst i <;> subst j
  · exact (ne rfl).elim
  · exact x v
  · rw [ne_comm]
    exact z ((thin.sym _ _).trans_ne v)
  · rw [ne_comm]
    exact x ((thin.sym _ _).trans_ne v)
  · exact (ne rfl).elim
  · exact y v
  · exact z v
  · rw [ne_comm]
    exact y ((thin.sym _ _).trans_ne v)
  · exact (ne rfl).elim

theorem Cut.whole (h : Cut G a L) (thin : Thin G a) : Whole a (Crosses L : Spot G → Prop) := by
  rintro s t ⟨i,j,u,v,w⟩ b
  exact (h.edge thin v w).mpr ((h.edge thin u w).mp b)

theorem Cut.value (h : Cut G a L) (thin : Thin G a) (e : side t i j) :
    part a (Crosses L : Spot G → Prop) i j = trim a L i j := by
  rw [(h.whole thin).apply e]
  by_cases v : a i j = 0
  · simp [v,keep,trim]
  simp only [keep,h.edge thin e v,trim,ite_not]

def splice (a b c : W → W → Trit) (L R : W → Bool) (i j : W) :=
  b i j + trim a L i j + trim c R i j

theorem cuts_resolved (x : Thin G a) (z : Thin G c)
    (l : Cut G a L) (r : Cut G c R) (ok : Regular G (splice a b c L R)) :
    Resolved a b c (Crosses L : Spot G → Prop) (Crosses R) := by
  refine exact_rules.mpr ⟨l.whole x,r.whole z,?_⟩
  intro i j k d e f
  let t : Spot G := ⟨i,j,k,d,e,f⟩
  unfold orientation merge
  rw [l.value x (side.ij t),r.value z (side.ij t),l.value x (side.jk t),r.value z (side.jk t)]
  exact ok d e f

end Strand

end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
