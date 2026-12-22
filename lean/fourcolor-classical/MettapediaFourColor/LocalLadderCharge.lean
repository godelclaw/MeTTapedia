import MettapediaFourColor.LocalLadderSockets

/-! Each split along either rail and between the rails uses a distinct cut edge. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

abbrev Bill (k : ℕ) := (Bool × Bool × Y k) ⊕ Y k

def debit (b : Bool) : Bill k → Sym2 (V k)
  | .inl (q,p,y) => s(tie b q y,post b q (side p y))
  | .inr y => s(tie b false y,tie b true y)

theorem side_unique (y : Y k) {p q : Bool} (s : side p y = side q y) : p = q := by
  cases p <;> cases q <;> simp [side,lo,hi,Fin.ext_iff] at s ⊢

theorem debit_inj (b : Bool) : Function.Injective (debit (k := k) b) := by
  rintro (⟨q,p,y⟩|y) (⟨r,s,z⟩|z) <;> simp [debit,tie,post]
  grind [side_unique]

def invoice (S : Finset (V k)) (b : Bool) : Finset (Bill k) :=
  Finset.disjSum (Finset.univ.filter fun p : Bool × Bool × Y k =>
    p.2.2 ∈ xorSet (spread (posts S b p.1) p.2.1) (ties S b p.1))
    (xorSet (ties S b false) (ties S b true))

def fee (S : Finset (V k)) (b q : Bool) := railCost (posts S b q) (ties S b q)

theorem amount (S : Finset (V k)) (b : Bool) :
    (invoice S b).card = fee S b false + fee S b true +
      (xorSet (ties S b false) (ties S b true)).card := by
  rw [invoice,Finset.card_disjSum,Finset.card_filter]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [← Finset.card_filter,fee,railCost]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
  omega

theorem Border.charge {S : Finset (V k)} {C : Edges k} (p : Border S C) (b : Bool) :
    (invoice S b).card ≤ (interior C b 0).card := by
  apply Finset.card_le_card_of_injOn (debit b) _ (debit_inj b).injOn
  rintro (⟨q,d,y⟩|y) e
  · have a : (graph k).Adj (tie b q y) (post b q (side d y)) := by
      cases d
      · exact near_lo _ _ _
      exact near_hi _ _ _
    refine Finset.mem_filter.mpr ⟨?_,by simp [debit,tie,post,level]⟩
    apply (p a).resolve_left
    intro w
    simp [invoice,xorSet,posts,spread,ties,w] at e
  refine Finset.mem_filter.mpr ⟨?_,by simp [debit,tie,level]⟩
  apply (p (crossbar b false y)).resolve_left
  intro w
  change tie b false y ∈ S ↔ tie b true y ∈ S at w
  simp [invoice,xorSet,ties,w] at e

end
end FourColor.Augment.Local.Ladder
