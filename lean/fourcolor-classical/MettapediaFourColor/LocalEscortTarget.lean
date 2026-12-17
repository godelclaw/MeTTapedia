import MettapediaFourColor.LocalEscortWalk
import MettapediaFourColor.LocalReversal

/-!
# Choosing the terminal matching, with no restriction on the maximum cut

At least a third of the original edges have one common Tait colour.
This is enough to start the strict construction for every legal
matching of at most three tenths the number of vertices. In particular
the four-fifths bound supplies it at all bare maximum cuts.
-/
namespace FourColor.Augment.Local.Escort
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G M N A B D H : SimpleGraph V} {p q : V → F2} {x y : V}
open MatchingParity GoertzelV24TaitMatchingPair

variable [Fintype V] [DecidableRel G.Adj]

theorem third (g : Geometry G) (a : Full G A) (b : Full G B)
    (apart : ∀ i j, A.Adj i j → ¬ B.Adj i j) :
    Full G (G \ (A ⊔ B)) := by
  refine ⟨⟨fun _ _ h => h.1,?_⟩,?_⟩
  · intro i j k e f
    obtain ⟨x,l⟩ := a.hit i
    obtain ⟨y,r⟩ := b.hit i
    have d : x ≠ y := fun n => apart i x l (n.symm ▸ r)
    have row := list_three g (a.sub l) (b.sub r) e.1 d
      (fun h => e.2 (.inl (h ▸ l))) (fun h => e.2 (.inr (h ▸ r))) k f.1
    rcases row with rfl|rfl|rfl
    · exact (f.2 (.inl l)).elim
    · exact (f.2 (.inr r)).elim
    rfl
  intro i
  obtain ⟨x,l⟩ := a.hit i
  obtain ⟨y,r⟩ := b.hit i
  have d : x ≠ y := fun n => apart i x l (n.symm ▸ r)
  obtain ⟨z,u,v,t⟩ := last_neighbor g (a.sub l) (b.sub r) d
  exact ⟨z,(t z).mpr (.inr (.inl rfl)),fun e => e.elim
    (fun h => u (a.unique h l)) (fun h => v (b.unique h r))⟩

omit [DecidableRel G.Adj] in
theorem capacity (a : Full G N) (few : 10 * size M ≤ 3 * Fintype.card V)
    (common : size M ≤ 3 * size (M ⊓ N)) :
    size M + size (M \ N) ≤ size N := by
  have z : rank N = 0 := by
    have none : ∀ i, ¬Free N i := fun i f => (a.hit i).elim fun _ e => f _ e
    simp [rank,none]
  have := count a.toPairingChange
  have := divide M N
  omega

omit [DecidableRel G.Adj] in
theorem coverage (m : M ≤ G) (A B : SimpleGraph V) :
    size M ≤ size (M ⊓ A) + size (M ⊓ B) + size (M ⊓ (G \ (A ⊔ B))) := by
  classical
  rw [weight,weight,weight,weight]
  refine le_trans (Finset.card_le_card ?_) ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  rintro ⟨i,j⟩ h
  have e : M.Adj i j := mem_edgeFinset.mp h
  by_cases a : A.Adj i j
  · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl (mem_edgeFinset.mpr ⟨e,a⟩))))
  by_cases b : B.Adj i j
  · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr (mem_edgeFinset.mpr ⟨e,b⟩))))
  exact Finset.mem_union.mpr (.inr (mem_edgeFinset.mpr ⟨e,m e,fun t => t.elim a b⟩))

theorem target (g : Geometry G) (a : TaitColorable G) (m : M ≤ G)
    (few : 10 * size M ≤ 3 * Fintype.card V) :
    ∃ N q, Full G N ∧ State G N q ∧ size M + size (M \ N) ≤ size N := by
  classical
  obtain ⟨p,q,u,v,t⟩ := (taitColorable_iff_hasTwoDisjointSupportedPairings
    (hasCubicIncidentEdgeTriples_of_degree_eq_three g.cubic)).mp a
  let R := fromPair p
  let S := fromPair q
  let T := G \ (R ⊔ S)
  have r : Full G R := cover_pair p u
  have s : Full G S := cover_pair q v
  have dis : ∀ i j, R.Adj i j → ¬ S.Adj i j := fun i j l h => t i (Eq.trans l (Eq.symm h))
  have z : Full G T := third g r s dis
  by_cases l : size M ≤ 3 * size (M ⊓ R)
  · obtain ⟨x,h,_⟩ := state_of_disjoint g r s dis
    exact ⟨R,x,r,h,capacity r few l⟩
  by_cases k : size M ≤ 3 * size (M ⊓ S)
  · obtain ⟨x,h,_⟩ := state_of_disjoint g s r (fun i j a b => dis i j b a)
    exact ⟨S,x,s,h,capacity s few k⟩
  obtain ⟨x,h,_⟩ := state_of_disjoint g z r (fun _ _ e l => e.2 (.inl l))
  have c := coverage m R S
  exact ⟨T,x,z,h,capacity z few (by unfold T; omega)⟩

end
end FourColor.Augment.Local.Escort
