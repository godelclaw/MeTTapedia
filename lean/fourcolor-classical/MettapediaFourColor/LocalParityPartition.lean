import MettapediaFourColor.LocalPairRelease

/-!
# Choosing both matchings by two parity tests

Fix the old matching outside an editable region. Give some editable
edges to the first repair and leave every other unprotected edge to the
second. The first graph has to pair the vertices left uncovered by the
fixed edges. The second graph has to pair all vertices. Both tests are
component parity tests. The two graphs may contain unused edges.

The proof needs no initial signs or bound on the number of free pairs.
-/
namespace FourColor.Augment.Local.Route
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G M B A T : SimpleGraph V} {w : V → V → F2}

theorem Runs.hit (u : Runs T w (fun _ => 1)) (i : V) : ∃ j, T.Adj i j := by
  by_contra! h
  have t := u.sum i
  rw [Finset.sum_eq_zero (fun j _ => u.off (h j))] at t
  exact zero_ne_one t

/-- An odd incidence with one forbidden neighbour is exactly one edge. -/
theorem full_of_spare [DecidableRel G.Adj] (g : Geometry G)
    (sub : T ≤ G) (spare : ∀ i, ∃ l, G.Adj i l ∧ ¬T.Adj i l)
    (h : evenOn T (fun _ => 1)) : ∃ B, Full T B := by
  obtain ⟨v,u⟩ := fill h
  let B : SimpleGraph V :=
    { Adj := fun i j => v i j ≠ 0
      symm := ⟨fun i j a b => a ((u.sym i j).trans b)⟩
      loopless := ⟨fun _ a => a (u.off (fun e => e.ne rfl))⟩ }
  have le : B ≤ T := fun i j e => Classical.byContradiction fun n => e (u.off n)
  refine ⟨B,⟨le,?_⟩,?_⟩
  · intro i j k ij ik
    by_contra ne
    obtain ⟨l,e,b⟩ := spare i
    have choices := list_three g (sub (le ij)) (sub (le ik)) e ne
      (fun r => b (r ▸ le ij)) (fun r => b (r ▸ le ik))
    have z : ∑ t ∈ ({j,k} : Finset V), v i t = 1 := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).trans (u.sum i)
      intro t _ nt
      apply u.off
      intro r
      rcases choices t (sub r) with rfl|rfl|rfl
      · exact nt (by simp)
      · exact nt (by simp)
      exact b r
    have val : ∀ a : F2, a ≠ 0 → a = 1 := by decide
    simp [ne,val _ ij,val _ ik] at z
  intro i
  by_contra! n
  have t := u.sum i
  rw [Finset.sum_eq_zero (fun j _ => not_ne_iff.mp (n j))] at t
  exact zero_ne_one t

/-- T receives the editable edges allocated to the first repair.
Every edge in M outside A is fixed in that repair. -/
def Split (G M A T : SimpleGraph V) : Prop :=
  T ≤ A ∧ evenOn T (need (M \ A)) ∧ evenOn (G \ (T ⊔ (M \ A))) (fun _ => 1)

theorem odd_all {P : SimpleGraph V} (p : PairingChange G P)
    (h : evenOn T (need P)) : evenOn (T ⊔ P) (fun _ => 1) := by
  obtain ⟨v,u⟩ := fill h
  have r : Runs (T ⊔ P) (v + bit P) (fun _ => 1) := by
    refine ⟨fun i j => congrArg₂ (·+·) (u.sym i j) (bit_sym P i j),?_,?_⟩
    · intro i j n
      simp only [Pi.add_apply, u.off (fun e => n (.inl e)), zero_add, bit,
        ite_eq_right (show ¬P.Adj i j from fun e => n (.inr e))]
    intro i
    simp only [Pi.add_apply,Finset.sum_add_distrib,bit_sum p,u.sum,add_left_comm _ (1:F2),
      twice,add_zero]
  exact r.even

variable [DecidableRel G.Adj]

theorem Split.reconstruct (c : Split G M A T) (g : Geometry G)
    (m : PairingChange G M) (sub : A ≤ G) :
    ∃ B K, Full G B ∧ Full (G \ B) K ∧ fixes A M K := by
  let P := M \ A
  have p : PairingChange G P :=
    ⟨fun _ _ e => m.sub e.1,fun _ _ _ a b => m.unique a.1 b.1⟩
  have inside : T ⊔ P ≤ G := sup_le (c.1.trans sub) p.sub
  obtain ⟨_,u⟩ := fill (odd_all p c.2.1)
  have spare (i : V) : ∃ j, G.Adj i j ∧ ¬(G \ (T ⊔ P)).Adj i j := by
    obtain ⟨j,e⟩ := u.hit i
    exact ⟨j,inside e,fun f => f.2 e⟩
  obtain ⟨B,b⟩ := full_of_spare g sdiff_le spare c.2.2
  have full : Full G B := ⟨⟨b.sub.trans sdiff_le,b.unique⟩,b.hit⟩
  have ok : T ⊔ P ≤ G \ B := fun _ _ e => ⟨inside e,fun r => (b.sub r).2 e⟩
  have prot : PairingChange (G \ B) P := ⟨le_sup_right.trans ok,p.unique⟩
  obtain ⟨K,k,f⟩ := (repair_iff (fun i => (degree_instance_independent i _ _).trans
    (full.two g i)) prot (le_sup_left.trans ok)).mpr c.2.1
  refine ⟨B,K,full,k,?_⟩
  intro i j n
  exact (f (fun e => n (c.1 e))).trans ⟨fun e => e.1,fun e => ⟨e,n⟩⟩

theorem split_iff (g : Geometry G) (m : PairingChange G M) (sub : A ≤ G) :
    (∃ T, Split G M A T) ↔ ∃ B K, Full G B ∧ Full (G \ B) K ∧ fixes A M K := by
  refine ⟨fun ⟨_,c⟩ => c.reconstruct g m sub,?_⟩
  rintro ⟨B,K,b,k,f⟩
  have p : PairingChange G (M \ A) :=
    ⟨fun _ _ e => m.sub e.1,fun _ _ _ a r => m.unique a.1 r.1⟩
  have v : Full G K := ⟨⟨k.sub.trans sdiff_le,k.unique⟩,k.hit⟩
  have fix : fixes (K ⊓ A) (M \ A) K := by
    intro i j n
    exact ⟨fun e => ⟨(f (fun a => n ⟨e,a⟩)).mp e,fun a => n ⟨e,a⟩⟩,
      fun e => (f e.2).mpr e.1⟩
  refine ⟨K ⊓ A,inf_le_right,(difference p v fix).even,?_⟩
  have keep : (K ⊓ A) ⊔ (M \ A) ≤ K :=
    sup_le inf_le_left (fun _ _ e => (f e.2).mpr e.1)
  have r : Runs (G \ ((K ⊓ A) ⊔ (M \ A))) (bit B) (fun _ => 1) := by
    refine ⟨bit_sym B,?_,full_sum b⟩
    intro i j n
    exact ite_eq_right fun e => n ⟨b.sub e,fun a => (k.sub (keep a)).2 e⟩
  exact r.even

end
end FourColor.Augment.Local.Route
