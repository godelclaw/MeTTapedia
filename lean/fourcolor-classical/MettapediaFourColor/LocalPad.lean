import MettapediaFourColor.LocalCooling
import MettapediaFourColor.LocalOpt

/-! # From sign defects relative to a perfect matching to genuine partial solutions -/

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] {G P : SimpleGraph V} {q : V → F2}

structure Full (G P : SimpleGraph V) : Prop extends PairingChange G P where
  hit : ∀ i, ∃ j, P.Adj i j

theorem Full.two [DecidableRel G.Adj] (m : Full G P) (g : Geometry G) (i : V) :
    (G \ P).degree i = 2 := by
  classical
  obtain ⟨j,e⟩ := m.hit i
  have n : (G \ P).neighborFinset i = (G.neighborFinset i).erase j := by
    ext x
    have eq : P.Adj i x ↔ x = j := ⟨fun h => m.unique h e,fun h => h.symm ▸ e⟩
    simp [eq,and_comm]
  rw [← card_neighborFinset_eq_degree,n,Finset.card_erase_of_mem
    ((G.mem_neighborFinset i j).mpr (m.sub e)),card_neighborFinset_eq_degree]
  have c : G.degree i = 3 := g.cubic i
  rw [c]

omit [Fintype V] in
theorem pad_state (s : Good G q) (m : PairingChange G P) :
    State G (pad (req G q) P) q := by
  constructor
  · rintro x y (a|a)
    · exact s.sub a
    · exact m.sub a.1
  · rintro x y z (a|a) (b|b)
    · exact s.unique a b
    · exact Classical.byContradiction fun n => b.2 (.inl ⟨y,a,n⟩)
    · exact Classical.byContradiction fun n => a.2 (.inl ⟨z,b,Ne.symm n⟩)
    · exact m.unique a.1 b.1
  · exact fun _ _ e n h => n (.inl ⟨e,h⟩)

theorem pad_bound {E : Finset (Sym2 V)} (m : Full G P) (h : Exceptions P E G q) :
    rank (pad (req G q) P) ≤ 2 * E.card := by
  classical
  choose t ht using m.hit
  let D := E.biUnion Sym2.toFinset
  have d : D.card ≤ E.card * 2 := by
    refine Finset.card_biUnion_le.trans ?_
    simpa using Finset.sum_le_sum (s := E)
      (f := fun z => z.toFinset.card) (g := fun _ => 2)
      (fun i _ => by rw [Sym2.card_toFinset]; split <;> decide)
  rw [mul_comm]
  refine le_trans ?_ d
  apply Finset.card_le_card_of_injOn t
  · intro x a
    have f := (Finset.mem_filter.mp a).2
    have r : Reject (req G q) x (t x) :=
      Classical.byContradiction fun n => f _ (.inr ⟨ht x,n⟩)
    rcases r with ⟨z,k,_⟩ | ⟨z,k,l⟩
    · exact (f z (.inl k)).elim
    exact Finset.mem_biUnion.mpr ⟨_,(h _ _ k).resolve_left (fun u =>
      l (m.unique u (ht x).symm)),Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩
  intro x _ y _ e
  exact m.unique (ht x).symm (e.symm ▸ (ht y).symm)

theorem near_perfect [DecidableRel G.Adj] {E : Finset (Sym2 V)} (g : Geometry G)
    (m : Full G P) (h : Exceptions P E G q) :
    ∃ r, Good G r ∧ deficit G r ≤ 2 * E.card := by
  obtain ⟨r,k⟩ := settle g q
  obtain ⟨F,c,a⟩ := cool_hold g m.toPairingChange h k
  exact ⟨r.val,r.property,(minimum (pad_state r.property m.toPairingChange)).trans
    ((pad_bound m a).trans (Nat.mul_le_mul_left _ c))⟩

end
end FourColor.Augment.Local
