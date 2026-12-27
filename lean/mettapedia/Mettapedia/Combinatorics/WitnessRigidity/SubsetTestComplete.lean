import Mettapedia.Combinatorics.WitnessRigidity.SubsetTestCount

/-!
# The exact multiplicity of a partial permutation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SubsetTest
open Matrix Finset EdgeRank Equiv
open scoped Classical

variable {K V : Type*} [Field K] [Fintype V] [DecidableEq V] {t d : ℕ}

variable {U : Type*} [Fintype U]
open Sum

omit [DecidableEq V] in
theorem complete (e : U ⊕ Fin d ≃ V) (f : U → V) (inj : Function.Injective f) :
    ∃ b : U ⊕ Fin d ≃ V, ∀ i, b (inl i) = f i := by
  let a := Equiv.ofInjective f inj
  have eq : Fintype.card V = Fintype.card U + d := by
    rw [← Fintype.card_congr e,Fintype.card_sum,Fintype.card_fin]
  let r : Fin d ≃ {v // v ∉ Set.range f} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin,Fintype.card_subtype_compl,← Fintype.card_congr a,eq,Nat.add_sub_cancel_left])
  exact ⟨(Equiv.sumCongr a r).trans (Equiv.sumCompl (fun v => v ∈ Set.range f)),fun _ => rfl⟩

omit [Fintype V] [DecidableEq V] [Fintype U] in
theorem residual (e b : U ⊕ Fin d ≃ V) (p : Perm V)
    (h : ∀ i, p (e (inl i)) = b (inl i)) :
    ∃ q : Perm (Fin d), ∀ j, p (e (inr j)) = b (inr (q j)) := by
  have existsQ (j : Fin d) : ∃ k : Fin d, p (e (inr j)) = b (inr k) := by
    obtain ⟨i,hi⟩ := b.surjective (p (e (inr j)))
    cases i with
    | inr k => exact ⟨k,hi.symm⟩
    | inl i => exact False.elim (Sum.inl_ne_inr
        (e.injective (p.injective ((h i).trans hi))))
  choose f hf using existsQ
  have inj : Function.Injective f := by
    intro i j he
    exact Sum.inr_injective (e.injective (p.injective
      ((hf i).trans (by rw [he,hf j]))))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),hf⟩

theorem permutations (e b : U ⊕ Fin d ≃ V) :
    #{p : Perm V | ∀ i, p (e (inl i)) = b (inl i)} = d.factorial := by
  let w (q : Perm (Fin d)) := e.symm.trans ((Equiv.sumCongr (Equiv.refl U) q).trans b)
  have wL (q : Perm (Fin d)) (i : U) : w q (e (inl i)) = b (inl i) := by simp [w]
  have wR (q : Perm (Fin d)) (j : Fin d) : w q (e (inr j)) = b (inr (q j)) := by simp [w]
  have eq : (univ : Finset (Perm (Fin d))).card = d.factorial := by
    rw [card_univ,Fintype.card_perm,Fintype.card_fin]
  rw [← eq,eq_comm]
  refine Finset.card_bij (fun q _ => w q) (fun q _ => mem_filter.mpr ⟨mem_univ _,wL q⟩) ?_ ?_
  · intro q _ r _ he
    apply Equiv.ext
    intro j
    exact Sum.inr_injective (b.injective ((wR q j).symm.trans
      ((congrArg (fun z : Perm V => z (e (inr j))) he).trans (wR r j))))
  intro p hp
  have h := (mem_filter.mp hp).2
  obtain ⟨q,hq⟩ := residual e b p h
  refine ⟨q,mem_univ _,Equiv.ext fun v => ?_⟩
  obtain ⟨i,rfl⟩ := e.surjective v
  cases i with
  | inl i => exact (wL q i).trans (h i).symm
  | inr j => exact (wR q j).trans (hq j).symm

end Mettapedia.Combinatorics.WitnessRigidity.SubsetTest
