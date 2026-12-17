import MettapediaFourColor.LocalPartner

/-!
# Detecting the sites of every possible pivot

In each component of the complement of the first matching, the second
matching pairs all vertices except the ends of the common edge. Hence
if the ends lie in different components these are the two odd components,
and every new common edge must join those very same two components.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G F H K : SimpleGraph V} {x y i j : V}

/-- Endpoints can lie on either side of the common edge. -/
def Link (G F : SimpleGraph V) (x y i j : V) :=
  F.Adj i j ∧ (((G \ F).Reachable x i ∧ (G \ F).Reachable y j) ∨
    ((G \ F).Reachable x j ∧ (G \ F).Reachable y i))

def Site (G F : SimpleGraph V) (i j : V) := ∃ H, Partner G F H i j

variable [Fintype V]

def weight (S : V → Prop) : F2 := ∑ _ ∈ Finset.univ.filter S, (1 : F2)

theorem weight_pair {P : SimpleGraph V} (h : PairingChange G P)
    (S : V → Prop) (paired : ∀ i, S i → ∃ j, P.Adj i j ∧ S j) :
    weight S = 0 := by
  choose! t e f using paired
  apply Finset.sum_involution (fun i _ => t i)
  · intro _ _; decide +kernel
  · intro i u _
    exact (e i (Finset.mem_filter.mp u).2).ne.symm
  · intro i u
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,f i (Finset.mem_filter.mp u).2⟩
  intro i u
  have b := (Finset.mem_filter.mp u).2
  exact h.unique (e _ (f i b)) (e i b).symm

theorem Partner.weight_iff (p : Partner G F H x y) (S : V → Prop)
    (closed : ∀ i j, S i → (G \ F).Adj i j → S j) :
    weight S = (if S x then 1 else 0) + (if S y then 1 else 0) := by
  let T := fun i => S i ∧ i ≠ x ∧ i ≠ y
  have z : weight T = 0 := by
    apply weight_pair p.second.toPairingChange
    rintro i ⟨a,b,c⟩
    obtain ⟨j,e⟩ := p.second.hit i
    have d : ¬ F.Adj i j := fun r => ((Sym2.eq_iff.mp ((p.shared _ _).mp ⟨r,e⟩))).elim
      (fun h => b h.1) (fun h => c h.1)
    refine ⟨j,e,closed _ _ a ⟨p.second.sub e,d⟩,?_,?_⟩
    · rintro rfl; exact c (p.second.unique e.symm p.mark.2)
    rintro rfl; exact b (p.second.unique e.symm p.mark.2.symm)
  rw [← zero_add ((if S x then (1:F2) else 0) + _)]
  nth_rw 1 [← z]
  simp only [weight,Finset.sum_filter]
  have eq (i : V) : (if S i then (1:F2) else 0) =
      (@ite F2 (T i) (Classical.propDecidable _) 1 0) +
      ((if i = x then if S x then 1 else 0 else 0) +
        (if i = y then if S y then 1 else 0 else 0)) := by
    by_cases b : i = x
    · subst i; simp [T,p.edge.ne]
    by_cases c : i = y
    · subst i; simp [T,b]
    simp [T,b,c]
  simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using!
    Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => eq i)

omit [Fintype V] in
theorem Partner.touch [Finite V] (p : Partner G F H x y) (a : ¬(G \ F).Reachable x y)
    (q : Partner G F K i j) :
    (G \ F).Reachable x i ∨ (G \ F).Reachable x j := by
  let := Fintype.ofFinite V
  let S := (G \ F).Reachable x
  have k : ∀ i j, S i → (G \ F).Adj i j → S j := fun _ _ h e => h.trans e.reachable
  have t := (p.weight_iff S k).symm.trans (q.weight_iff S k)
  by_contra! e
  have b : S x := .refl x
  have n : ¬S y := a
  have c : ¬S i := e.1
  have d : ¬S j := e.2
  simp [b,n,c,d] at t

omit [Fintype V] in
theorem Partner.link [Finite V] (p : Partner G F H x y) (a : ¬(G \ F).Reachable x y)
    (q : Partner G F K i j) : Link G F x y i j := by
  refine ⟨q.mark.1,?_⟩
  rcases p.touch a q with e|e <;>
    rcases p.rev.touch (fun b => a b.symm) q with d|d
  · exact (a (e.trans d.symm)).elim
  · exact .inl ⟨e,d⟩
  · exact .inr ⟨e,d⟩
  exact (a (e.trans d.symm)).elim

end
end FourColor.Augment.Local
