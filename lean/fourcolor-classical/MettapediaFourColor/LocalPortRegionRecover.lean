import MettapediaFourColor.LocalPortRegionShoreParity

/-!
# Recover any one omitted port

For a fixed starting matching, two valid rows that agree on all
crossing edges except one agree on that edge too. This holds even
when they come from opposite shores.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Cut
open SimpleGraph
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V : Type} {K F H M N L J : SimpleGraph V} {S : V → Prop} {x y : V} {b : Bool}

open Mettapedia.GraphTheory.FourColor
attribute [local instance] Classical.propDecidable
variable {c : Bool} {p : PortEdge K S}

def drop (p : PortEdge K S) (m : Mask K S) : {q // q ≠ p} → Prop := fun q => m q.val

theorem elsewhere (l : Covers K S b L) (r : Covers K S c J)
    (eq : drop p (read L) = drop p (read J))
    (other : x ≠ p.src ∨ y ≠ p.dst) : bit S L x y = bit S J x y := by
  by_cases a : S x ∧ ¬ S y
  · have sub {b : Bool} {A : SimpleGraph V} (h : Covers K S b A)
        (e : A.Adj x y) : K.Adj x y := by
      cases b
      · exact (h.sub (by simpa [Here] using a.2) e.symm).symm
      exact h.sub (by simpa [Here] using a.1) e
    by_cases e : K.Adj x y
    · let q : PortEdge K S := ⟨x,y,e,a.1,a.2⟩
      have n : q ≠ p := fun d => other.elim (fun h => h (congrArg PortEdge.src d))
        (fun h => h (congrArg PortEdge.dst d))
      have t : L.Adj x y = J.Adj x y := congrFun eq ⟨q,n⟩
      simp [bit,t]
    simp [bit,mt (sub l) e,mt (sub r) e]
  have z : ¬ (S x ∧ ¬ S y ∧ L.Adj x y) := fun h => a ⟨h.1,h.2.1⟩
  have t : ¬ (S x ∧ ¬ S y ∧ J.Adj x y) := fun h => a ⟨h.1,h.2.1⟩
  rw [bit,bit,ite_eq_right z,ite_eq_right t]

variable [Fintype V]

theorem recover (f : Local.Full K F) (l : Covers K S b L) (r : Covers K S c J)
    (eq : drop p (read L) = drop p (read J)) : (read L : Mask K S) = read J := by
  classical
  have e := (l.parity_eq f).trans (r.parity_eq f).symm
  unfold parity at e
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.src),
      ← Finset.add_sum_erase Finset.univ (fun i => ∑ j, bit S J i j) (Finset.mem_univ p.src)] at e
  have z : ∑ i ∈ Finset.univ.erase p.src, ∑ j, bit S L i j =
      ∑ i ∈ Finset.univ.erase p.src, ∑ j, bit S J i j :=
    Finset.sum_congr rfl fun i h => Finset.sum_congr rfl fun j _ =>
      elsewhere l r eq (.inl (Finset.mem_erase.mp h).1)
  rw [z] at e
  have t := add_right_cancel e
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.dst),
      ← Finset.add_sum_erase Finset.univ (bit S J p.src) (Finset.mem_univ p.dst)] at t
  have v : ∑ j ∈ Finset.univ.erase p.dst, bit S L p.src j =
      ∑ j ∈ Finset.univ.erase p.dst, bit S J p.src j :=
    Finset.sum_congr rfl fun j h => elsewhere l r eq (.inr (Finset.mem_erase.mp h).1)
  rw [v] at t
  have u := add_right_cancel t
  funext q
  by_cases w : q = p
  · subst q
    by_cases a : L.Adj p.src p.dst <;> by_cases d : J.Adj p.src p.dst <;>
      simp [read,bit,p.left,p.right,a,d] at u ⊢
  exact congrFun eq ⟨q,w⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Cut
