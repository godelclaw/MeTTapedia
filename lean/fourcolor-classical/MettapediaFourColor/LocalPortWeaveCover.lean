import MettapediaFourColor.LocalPortWeaveInterface

/-!
# Gluing any family of overlapping regions with actual witnesses
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Weave
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor Push
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {A : W → Ink → Prop}
  {i j k : W} {S T : Finset W} {n : ℕ}
variable {I : Type} {D : I → W → Prop} {B : W → Prop}

/-- Regions may branch or overlap. The shared sites are ports.
Each edge belongs to at least one of the regions. -/
structure Cover (H : SimpleGraph W) (D : I → W → Prop) (B : W → Prop) : Prop where
  sites : ∀ i, ∃ d, D d i
  edges : ∀ ⦃i j⦄, H.Adj i j → ∃ d, D d i ∧ D d j
  shared : ∀ ⦃d e i⦄, D d i → D e i → d ≠ e → B i

abbrev part (H : SimpleGraph W) (L : W → Prop) := Moment.erase H (fun x => ¬L x)

abbrev law (A : W → Ink → Prop) (L : W → Prop) (i : W) (c : Ink) := L i → A i c

def Fits (H : SimpleGraph W) (p q : W → Ink) (A : W → Ink → Prop)
    (D : I → W → Prop) (B : W → Prop) (t : W → Ink) :=
  ∀ d, Compatible (part H (D d)) p q (law A (D d)) (fun i => B i ∧ D d i) t

theorem piece {C : W → Prop} (a : Vertex.Proper H p) :
    Vertex.Proper (part H C) p := fun _ _ e => a e.2.2

/-- A common boundary assignment reconstructs one complete field.
The choice of a region at an overlap has no effect on the colour. -/
theorem Cover.assemble (c : Cover H D B) (a : Vertex.Proper H p)
    (b : Vertex.Proper H q) {t : W → Ink} (ok : Fits H p q A D B t) :
    ∃ r, Vertex.Proper H r ∧ Mix p q r ∧ (∀ i, A i (r i)) ∧ ∀ i, B i → r i = t i := by
  choose v h m w using fun d => (pin_iff (piece a) (piece b)).mp (ok d)
  choose home own using c.sites
  let field := fun i => v (home i) i
  have same (d : I) (i : W) (inside : D d i) : field i = v d i := by
    by_cases eq : home i = d
    · exact congrArg (fun r => v r i) eq
    have port := c.shared (own i) inside eq
    exact ((w _ i).2 ⟨port,own i⟩).trans ((w d i).2 ⟨port,inside⟩).symm
  refine ⟨field,?_,fun i => m (home i) i,fun i => (w _ i).1 (own i),
    fun i p => (w _ i).2 ⟨p,own i⟩⟩
  intro i j e
  obtain ⟨d,x,y⟩ := c.edges e
  rw [same d i x,same d j y]
  exact h d (show (part H (D d)).Adj i j from ⟨not_not.mpr x,not_not.mpr y,e⟩)

theorem Cover.exact (c : Cover H D B) (a : Vertex.Proper H p) (b : Vertex.Proper H q) :
    Within H p q A 0 ↔ ∃ t, Fits H p q A D B t := by
  constructor
  · intro h
    have no := (zero_iff a b).mp h
    exact ⟨least H p q A,fun d => compatible_of_mix (piece (least_proper a b)) least_mix
      (fun i _ => least_ok no i) (fun _ _ => rfl)⟩
  rintro ⟨t,ok⟩
  obtain ⟨r,h,m,v,_⟩ := c.assemble a b ok
  refine ⟨r,h,v,∅,le_rfl,?_⟩
  intro i s
  exact ((m i).elim s.1 s.2).elim

end
end FourColor.Augment.Local.Port.Dual.Moment.Weave
