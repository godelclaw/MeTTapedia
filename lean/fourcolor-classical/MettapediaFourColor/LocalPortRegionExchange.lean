import MettapediaFourColor.LocalPortRegionCompact

/-!
# Changing both matchings along whole components

Colour the union of two perfect matchings by its two owners. The common
mark is isolated in the union. On any collection of other components
interchange the owners. This gives another pair at exactly the same
mark. An edge request to spare a subgraph is feasible precisely when
no component receives opposite requests.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Cut
open SimpleGraph
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V : Type} {K F H M N L J : SimpleGraph V} {S : V → Prop} {x y : V} {b : Bool}

variable {P : SimpleGraph V}

def Whole (F H : SimpleGraph V) (S : V → Prop) : Prop :=
  ∀ ⦃i j⦄, (F ⊔ H).Reachable i j → S i → S j

theorem Whole.empty (h : Whole F H S) : (read H : Mask K S) = read F := by
  funext e
  apply propext
  exact iff_of_false
    (fun z => e.right (h (Adj.reachable (G := F ⊔ H) (Or.inr z)) e.left))
    (fun z => e.right (h (Adj.reachable (G := F ⊔ H) (Or.inl z)) e.left))

theorem exchange (p : Partner K F H x y) (h : Whole F H S) :
    Partner K (sew S H F) (sew S F H) x y := by
  have eq : (read H : Mask K S) = read F := h.empty
  refine ⟨join (covers p.second) (covers p.first) eq,
    join (covers p.first) (covers p.second) eq.symm,p.edge,?_⟩
  intro i j
  rw [← p.shared]
  simp only [sew]
  tauto

def Separate (F H P : SimpleGraph V) : Prop :=
  ∀ ⦃i j k l⦄, P.Adj i j → F.Adj i j → P.Adj k l → H.Adj k l →
    ¬ (F ⊔ H).Reachable i k

theorem avoid_iff (sub : P ≤ K) :
    (∃ S, Whole F H S ∧ P ≤ K \ sew S H F) ↔ Separate F H P := by
  constructor
  · rintro ⟨S,h,off⟩ i j k l a f b t link
    have r : S i ∨ S j := Classical.byContradiction fun n => (off a).2 (Or.inr ⟨n,f⟩)
    have z : S i := r.elim id fun e => h (Adj.reachable (G := F ⊔ H) (Or.inl f.symm)) e
    exact (off b).2 (Or.inl ⟨Or.inl (h link z),t⟩)
  intro h
  let S := fun k => ∃ i j, P.Adj i j ∧ F.Adj i j ∧ (F ⊔ H).Reachable i k
  have whole : Whole F H S := by
    rintro k l e ⟨i,j,a,f,r⟩
    exact ⟨_,_,a,f,r.trans e⟩
  refine ⟨S,whole,fun i j a => ⟨sub a,?_⟩⟩
  rintro (⟨b,t⟩|⟨b,f⟩)
  · have z : S i := b.elim id fun e => whole (Adj.reachable (G := F ⊔ H) (Or.inr t.symm)) e
    obtain ⟨_,_,u,v,w⟩ := z
    exact h u v a t w
  exact b (.inl ⟨_,_,a,f,.refl _⟩)

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Cut
