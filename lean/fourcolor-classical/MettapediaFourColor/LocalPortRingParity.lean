import MettapediaFourColor.LocalPortRingList

/-!
# A single lost name cannot obstruct a path

In a set of maximum degree two start with lists of at least two
names. If one vertex loses one name and the set becomes critical,
the internal degree sum would have to be odd.
-/
namespace FourColor.Augment.Local.Port.Ring
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
local instance (V : Type) : DecidableEq V := Classical.typeDecidableEq V

variable {V : Type} {G : SimpleGraph V} {S T : Finset V} {L : V → Finset Ink} {x y : V}

theorem even_sum (G : SimpleGraph V) (S : Finset V) :
    ∃ k : ℕ, (∑ v ∈ S, (near G S v).card) = 2 * k := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨k,eq⟩ := ih
    have grow (v : V) : (near G (insert x S) v).card =
        (near G S v).card + if G.Adj x v then 1 else 0 := by
      have off : x ∉ S.filter (fun y => G.Adj v y) := fun h =>
        hx (Finset.mem_filter.mp h).1
      unfold near
      rw [Finset.filter_insert]
      by_cases a : G.Adj x v
      · rw [ite_eq_left a.symm,Finset.card_insert_of_notMem off,ite_eq_left a]
      rw [ite_eq_right (mt Adj.symm a),ite_eq_right a,add_zero]
    refine ⟨k + (near G S x).card,?_⟩
    rw [Finset.sum_insert hx]
    have loop : ¬ G.Adj x x := fun e => e.ne rfl
    simp only [grow,Finset.sum_add_distrib,eq,← Finset.card_filter,loop,↓reduceIte]
    unfold near
    omega

def Thin (G : SimpleGraph V) (S : Finset V) :=
  ∀ v ∈ S, (near G S v).card ≤ 2

def Plenty (L : V → Finset Ink) (S : Finset V) :=
  ∀ v ∈ S, 2 ≤ (L v).card

theorem Thin.smaller (h : Thin G S) (sub : T ⊆ S) : Thin G T :=
  fun x m => (Finset.card_le_card (near_mono sub x)).trans (h _ (sub m))

theorem Critical.full (bad : Critical G S L) (thin : Thin G S)
    (plenty : Plenty L S) (hx : x ∈ S) :
    (near G S x).card = 2 ∧ (L x).card = 2 := by
  have := thin _ hx
  have := plenty _ hx
  have := bad.tight hx
  omega

theorem even_drop (thin : Thin G S) (b : S → Prop)
    (noTwo : ∀ i j : S, b i → b j → i = j)
    (enough : ∀ v : S, ¬ b v → 2 ≤ (near G S v.val).card)
    (one : ∀ v ∈ S, 1 ≤ (near G S v).card) (hx : x ∈ S) :
    (near G S x).card = 2 := by
  by_contra ne
  have low := one x hx
  have up := thin x hx
  have here : b ⟨x,hx⟩ := Classical.byContradiction fun h => ne (le_antisymm up (enough _ h))
  have rest : (∑ v ∈ S.erase x, (near G S v).card) = ∑ _v ∈ S.erase x, 2 := by
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨diff,m⟩ := Finset.mem_erase.mp hv
    exact le_antisymm (thin v m) (enough ⟨v,m⟩
      (fun h => diff (congrArg Subtype.val (noTwo _ _ h here))))
  rw [Finset.sum_const,smul_eq_mul] at rest
  obtain ⟨k,e⟩ := even_sum G S
  rw [← Finset.add_sum_erase _ _ hx,rest] at e
  omega

end
end FourColor.Augment.Local.Port.Ring
