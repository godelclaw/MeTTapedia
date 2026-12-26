import MettapediaFourColor.LocalPortBridgeSupply
import MettapediaFourColor.LocalPortBarrierContacts

/-!
# An alternating circuit crossing a matched set needs two exits

If the old matching closes a set and the new one crosses to b,
the new matching must have another exit. Otherwise the same set
and its extension by b would both have even size.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
open SimpleGraph Barrier
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Finite V] {K A B C : SimpleGraph V} {W : Finset V}
  {S T : V → Prop} {x y i j k b q : V}

omit [Finite V] in
theorem preserve (path : (diff A B).Reachable x y) (start : S x)
    (a : ∀ ⦃i j⦄, S i → A.Adj i j → S j) (c : ∀ ⦃i j⦄, S i → B.Adj i j → S j) :
    S y := by
  rw [reachable_iff_reflTransGen] at path
  induction path with
  | refl => exact start
  | @tail j k _ e ih => exact e.elim (fun h => a ih h.1) (fun h => c ih h.1)

theorem second_exit (a : OutsidePair K A W) (c : OutsidePair K B W)
    (off : ∀ i, S i → i ∉ W)
    (prior : ∀ ⦃i j⦄, S i → A.Adj i j → S j)
    (si : S i) (nb : ¬ S b) (ib : B.Adj i b) :
    ∃ j k, S j ∧ B.Adj j k ∧ ¬ S k ∧ k ≠ b := by
  let := Fintype.ofFinite V
  have even : Local.weight S = 0 := by
    apply weight_pair a.toPairingChange
    intro v h
    obtain ⟨z,e⟩ := a.meet _ (off v h)
    exact ⟨z,e,prior h e⟩
  let R := fun v => S v ∨ v = b
  by_contra! h
  have odd : Local.weight R = 0 := by
    apply weight_pair c.toPairingChange
    rintro j (s|rfl)
    · obtain ⟨k,e⟩ := c.meet _ (off j s)
      exact ⟨k,e,or_iff_not_imp_left.mpr (h j k s e)⟩
    exact ⟨i,ib.symm,.inl si⟩
  have eq : @Finset.filter V R (fun _ => Classical.propDecidable _) Finset.univ =
      insert b (Finset.univ.filter S) := by
    ext t
    simp [R,or_comm]
  unfold Local.weight at odd even
  erw [eq,Finset.sum_insert (by simpa using nb),even,add_zero] at odd
  exact one_ne_zero odd

theorem pair_gate {E : V → V → Prop} (a : OutsidePair K A W) (c : OutsidePair K B W)
    (off : ∀ i, S i → i ∉ W)
    (prior : ∀ ⦃i j⦄, S i → A.Adj i j → S j)
    (front : ∀ ⦃i j⦄, S i → K.Adj i j → j ∉ W → ¬ S j → j = b ∨ j = q ∨ E i j)
    (pair : A.Adj b q) (path : (diff A B).Reachable x y) (start : S x)
    (stop : ¬ S y) (yb : y ≠ b) (yq : y ≠ q) :
    ∃ i j, S i ∧ B.Adj i j ∧ ¬ S j ∧ E i j := by
  by_contra! no
  have endpt : ∀ ⦃i j⦄, S i → B.Adj i j → ¬ S j → j = b ∨ j = q := by
    intro i j s e n
    exact (front s (c.sub e) (c.out e.symm) n).imp_right
      (fun h => h.resolve_right (no i j s e n))
  have leave : ∃ i j, S i ∧ B.Adj i j ∧ ¬ S j := by
    by_contra! h
    exact stop (preserve path start prior (fun i j => h i j))
  obtain ⟨i,j,hi,e,nj⟩ := leave
  obtain ⟨k,l,hk,d,nl,lj⟩ := second_exit a c off prior hi nj e
  have hit : (∃ i, S i ∧ B.Adj i b) ∧ (∃ i, S i ∧ B.Adj i q) := by
    rcases endpt hi e nj with rfl|rfl <;> rcases endpt hk d nl with rfl|rfl
    · exact (lj rfl).elim
    · exact ⟨⟨i,hi,e⟩,k,hk,d⟩
    · exact ⟨⟨k,hk,d⟩,i,hi,e⟩
    exact (lj rfl).elim
  obtain ⟨⟨u,su,ub⟩,v,sv,vq⟩ := hit
  apply (show ¬ (S y ∨ y = b ∨ y = q) by tauto)
  apply preserve path (S := fun t => S t ∨ t = b ∨ t = q) (.inl start)
  · rintro i j (s|rfl|rfl) h
    · exact .inl (prior s h)
    · exact .inr (.inr (a.unique h pair))
    exact .inr (.inl (a.unique h pair.symm))
  rintro i j (s|rfl|rfl) h
  · exact or_iff_not_imp_left.mpr (endpt s h)
  · exact .inl ((c.unique h ub.symm).symm ▸ su)
  exact .inl ((c.unique h vq.symm).symm ▸ sv)

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
