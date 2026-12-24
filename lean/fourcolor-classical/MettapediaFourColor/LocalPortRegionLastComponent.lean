import MettapediaFourColor.LocalPortRegionHexExchange

/-!
# One possible odd circuit is harmless

In a cubic graph the complement of a spanning two-factor pairs the
vertices. Thus their total number is even. If all the components of
the factor except one have even order, the last does too.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {Z L M : SimpleGraph V} {x y a b c d : V}

def EvenAt (L : SimpleGraph V) (x : V) : Prop :=
  Even (Finset.univ.filter (L.Reachable x)).card

theorem weight_even (L : SimpleGraph V) (v : V) :
    EvenAt L v ↔ (∑ _ ∈ Finset.univ.filter (L.Reachable v), (1 : F2)) = 0 := by
  rw [EvenAt,Finset.sum_const]
  generalize (Finset.univ.filter (L.Reachable v)).card = n
  rcases Nat.even_or_odd n with e|e
  · obtain ⟨k,rfl⟩ := e
    simp
  obtain ⟨k,rfl⟩ := e
  simp [two_mul]

omit [DecidableRel K.Adj] in
theorem last_component (m : Local.Full K M)
    (away : ∀ i, ¬ L.Reachable x i → EvenAt L i) (v : V) : EvenAt L v := by
  by_cases r : L.Reachable x v
  · have total : (∑ _ : V, (1 : F2)) = 0 := by
      have h := weight_pair m.toPairingChange (fun _ => True) (by
        intro i _
        obtain ⟨j,e⟩ := m.hit i
        exact ⟨j,e,trivial⟩)
      simpa [Local.weight] using h
    rw [← Finset.sum_fiberwise Finset.univ (base L) (fun _ => (1 : F2)),
      Finset.sum_eq_single (base L v)] at total
    · have eq : (Finset.univ.filter (fun i => base L i = base L v)) =
          Finset.univ.filter (L.Reachable v) := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨fun h => (to_base L v).trans (h ▸ (to_base L i).symm),
          fun h => (same_base h).symm⟩
      rw [eq] at total
      exact (weight_even L v).mpr total
    · intro u _ ne
      by_cases fix : base L u = u
      · have eq : Finset.univ.filter (fun i => base L i = u) =
            Finset.univ.filter (L.Reachable u) := by
          ext i
          simp only [Finset.mem_filter,Finset.mem_univ,true_and]
          exact ⟨fun h => h ▸ (to_base L i).symm,fun h => (same_base h).symm.trans fix⟩
        rw [eq]
        exact (weight_even L u).mp (away u fun t =>
          ne (fix.symm.trans (same_base (t.symm.trans r))))
      apply Finset.sum_eq_zero
      intro i h
      have e := (Finset.mem_filter.mp h).2
      exact (fix (by rw [← e]; exact (same_base (to_base L i)).symm)).elim
    · simp
  exact away v r

theorem spare (g : Geometry K) (sub : L ≤ K) (two : ∀ i, L.degree i = 2) :
    Local.Full K (K \ L) := by
  have one (i : V) : ∃ v, ∀ j, (K \ L).Adj i j ↔ j = v := by
    have le : L.neighborFinset i ⊆ K.neighborFinset i :=
      fun j h => (K.mem_neighborFinset i j).mpr (sub ((L.mem_neighborFinset i j).mp h))
    have cub : K.degree i = 3 := (degree_instance_independent i _ _).trans (g.cubic i)
    have c : ((K \ L).neighborFinset i).card = 1 := by
      rw [neighborFinset_sdiff,Finset.card_sdiff_of_subset le,
        card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,
        two,cub]
    obtain ⟨v,e⟩ := Finset.card_eq_one.mp c
    exact ⟨v,fun j => by rw [← mem_neighborFinset,e,Finset.mem_singleton]⟩
  refine ⟨⟨fun _ _ h => h.1,?_⟩,?_⟩
  · intro i j k ij ik
    obtain ⟨v,p⟩ := one i
    exact ((p j).mp ij).trans ((p k).mp ik).symm
  intro i
  obtain ⟨v,p⟩ := one i
  exact ⟨v,(p v).mpr rfl⟩

theorem ready_iff (g : Geometry K) (sub : L ≤ K) (two : ∀ i, L.degree i = 2) (x : V) :
    Ready K (K \ L) ↔ ∀ i, ¬ L.Reachable x i → EvenAt L i := by
  have m := spare g sub two
  have diff : K \ (K \ L) = L := by
    ext i j
    simp only [sdiff_adj]
    exact ⟨fun h => Classical.byContradiction fun n => h.2 ⟨h.1,n⟩,
      fun h => ⟨sub h,fun p => p.2 h⟩⟩
  rw [even_complement g m (a := (1,0)) (b := (0,1))
    (by decide) (by decide) (by decide),diff,balance_order (by decide)]
  exact ⟨fun h i _ => h i,fun h => last_component m h⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice
