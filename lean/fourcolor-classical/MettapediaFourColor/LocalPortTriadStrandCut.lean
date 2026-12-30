import MettapediaFourColor.LocalPortTriadStrandAnchor

/-!
# Conserving a choice of cycles specified by a vertex cut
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

/-- The nonzero sides have degree zero or two at every triangle. -/
structure Thin (G : SimpleGraph W) (a : W → W → Trit) : Prop where
  sym : ∀ i j, a i j = a j i
  sum : Conserves G a
  gap : ∀ ⦃i j k⦄, G.Adj i j → G.Adj j k → G.Adj k i →
    a i j = 0 ∨ a j k = 0 ∨ a k i = 0

theorem thin_spoke (d : Ring G x z) (h : Input G x z m p)
    (e : G.Adj x i) (f : G.Adj i j) (g : G.Adj j x) :
    shifts x p x i ≠ 0 → shifts x p j x ≠ 0 → shifts x p x i ≠ shifts x p j x := by
  obtain ⟨u,rfl⟩ := d.full _ e
  obtain ⟨v,rfl⟩ := d.full _ g.symm
  have ne : u ≠ v := fun q => f.ne (congrArg z q)
  have test : ∀ u v m : Fin 5, u ≠ v →
      spoke (letter (u-m)) + 1 ≠ 0 → spoke (letter (v-m)) + 1 ≠ 0 →
      spoke (letter (u-m)) + 1 ≠ spoke (letter (v-m)) + 1 := by decide +kernel
  simpa only [shifts,offset,extend,ite_true,ite_eq_right g.ne,h.row _] using test u v m ne

theorem thin_shifts (d : Ring G x z) (cy : Blink.Cyclic G z) (h : Input G x z m p) :
    Thin G (shifts x p) := by
  have s := offset_sum (h.sums d cy)
  refine ⟨offset_symm (mirrored _ _),s,?_⟩
  intro i j k e f g
  by_contra! a
  obtain ⟨l,r⟩ := (tri_eq _ _ _ a.1 a.2.1 a.2.2).mp (s e f g)
  by_cases u : i = x
  · subst i
    exact thin_spoke d h e f g a.1 a.2.2 (l.trans r)
  by_cases v : j = x
  · subst j
    exact thin_spoke d h f g e a.2.1 a.1 l.symm
  by_cases w : k = x
  · subst k
    exact thin_spoke d h g e f a.2.2 a.2.1 r.symm
  have m := nonzero h.outer ⟨u,v,e⟩ ⟨v,w,f⟩ ⟨w,u,g⟩
  simp only [shifts,offset,extend,ite_eq_right u,ite_eq_right v,ite_eq_right w,add_left_inj] at l
  exact m (sub_eq_zero.mpr l)

variable {L R : W → Bool}

def Crosses (L : W → Bool) (t : Spot G) := L t.i ≠ L t.j ∨ L t.j ≠ L t.k

def Cut (G : SimpleGraph W) (a : W → W → Trit) (L : W → Bool) :=
  ∀ ⦃i j⦄, G.Adj i j → a i j = 0 → L i = L j

def trim (a : W → W → Trit) (L : W → Bool) (i j : W) :=
  if L i = L j then 0 else a i j

theorem trim_symm (e : ∀ i j, a i j = a j i) (L : W → Bool) (i j) :
    trim a L i j = trim a L j i := by
  simp only [trim,eq_comm (a := L i) (b := L j),e i j]

end Strand

end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
