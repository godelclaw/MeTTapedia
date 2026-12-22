import MettapediaFourColor.LocalParityPartition
import MettapediaFourColor.LocalHistory

/-!
# Exact strict completion with one unmatched pair

A strict walk from rank two has only one possible decrease. The two
parity tests thus decide existence of the entire walk for any specified
family of editable regions, even if the second matching has to use some
edges of the first matching.
-/
namespace FourColor.Augment.Local.Route
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G M A : SimpleGraph V} [DecidableRel G.Adj]

theorem rank_zero_iff : rank M = 0 ↔ ∀ i, ¬Free M i := by
  simp [rank,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]

theorem terminal_iff_split (g : Geometry G) (m : PairingChange G M) (sub : A ≤ G) :
    (∃ K q, State G K q ∧ rank K = 0 ∧ fixes A M K) ↔ ∃ T, Split G M A T := by
  rw [split_iff g m sub]
  constructor
  · rintro ⟨K,q,s,r,f⟩
    have h := rank_zero_iff.mp r
    obtain ⟨B,b⟩ := complementary_of_cap
      (fun i => (degree_instance_independent i _ _).trans (g.cubic i)) s
      (fun a => by simp [h])
    exact ⟨B,K,⟨⟨b.sub.trans sdiff_le,b.unique⟩,b.hit⟩,
      ⟨⟨fun _ _ e => ⟨s.sub e,fun z => (b.sub z).2 e⟩,s.unique⟩,
        fun i => not_forall_not.mp (h i)⟩,f⟩
  rintro ⟨B,K,b,k,f⟩
  have v : Full G K := ⟨⟨k.sub.trans sdiff_le,k.unique⟩,k.hit⟩
  obtain ⟨q,s,h⟩ := state_of_disjoint g v b fun _ _ e => (k.sub e).2
  exact ⟨K,q,s,rank_zero_iff.mpr h,f⟩

theorem strict_pair_iff (g : Geometry G) (a : Actual G) (two : value a = 2)
    (ok : Region V) :
    (∃ b, StrictPath ok a b ∧ value b = 0) ↔
      ∃ A T, A ≤ G ∧ Fits ok A.Adj ∧ Split G a.val.1 A T := by
  have m : PairingChange G a.val.1 := ⟨a.property.sub,a.property.unique⟩
  constructor
  · rintro ⟨b,p,z⟩
    rcases p.cases_head with rfl|⟨t,⟨⟨E,k,h⟩,lt⟩,_⟩
    · omega
    let A : SimpleGraph V := {
      Adj := fun i j => G.Adj i j ∧ s(i,j) ∈ E
      symm := ⟨fun i j e => ⟨e.1.symm,by rw [Sym2.eq_swap]; exact e.2⟩⟩
      loopless := ⟨fun _ e => e.1.ne rfl⟩ }
    have sub : A ≤ G := fun _ _ e => e.1
    have r : rank t.val.1 = 0 := by
      have u := count m
      have v := count (G := G) (M := t.val.1) ⟨t.property.sub,t.property.unique⟩
      unfold value at two lt
      omega
    have f : fixes A a.val.1 t.val.1 := by
      intro i j out
      exact ⟨fun e => Classical.byContradiction fun n => out
          ⟨t.property.sub e,h _ _ (.inr ⟨e,n⟩)⟩,
        fun e => Classical.byContradiction fun n => out ⟨m.sub e,h _ _ (.inl ⟨e,n⟩)⟩⟩
    obtain ⟨T,e⟩ := (terminal_iff_split g m sub).mp ⟨_,_,t.property,r,f⟩
    exact ⟨A,T,sub,⟨E,k,fun _ _ u => u.2⟩,e⟩
  rintro ⟨A,T,sub,⟨E,k,h⟩,c⟩
  obtain ⟨K,q,s,r,f⟩ := (terminal_iff_split g m sub).mpr ⟨T,c⟩
  have d : Leg ok a (now s) := by
    refine ⟨E,k,fun i j e => h i j ?_⟩
    by_contra n
    exact e.elim (fun u => u.2 ((f n).mpr u.1)) (fun u => u.2 ((f n).mp u.1))
  have z : value (now s) = 0 := r
  exact ⟨_,.single ⟨d,by omega⟩,z⟩

end
end FourColor.Augment.Local.Route
