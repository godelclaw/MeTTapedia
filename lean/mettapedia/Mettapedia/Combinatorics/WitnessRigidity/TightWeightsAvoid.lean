import Mettapedia.Combinatorics.WitnessRigidity.TightWeightsSupport

/-!
# Avoiding sparse rows and equal entries

An assignment can use up all columns visible to a sparse constant
row. Two distinct assignments can also be equal in weight when a free
row repeats an entry. Both phenomena force a strict inequality.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TightWeights
open Finset Matrix MvPolynomial PrimitiveRows MonomialChart
open scoped Classical

variable {r : ℕ} {σ K I J : Type*}

theorem hit (t v : Finset (Fin r)) (le : v.card ≤ t.card) :
    ∃ u : t ↪ Fin r, ∀ j ∈ v, ∃ i, u i = j := by
  obtain ⟨w,sub,card⟩ := exists_superset_card_eq le (card_le_univ t)
  let e : t ≃ w := Fintype.equivOfCardEq (by simp [card])
  refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _),fun j hj => ?_⟩
  obtain ⟨i,hi⟩ := e.surjective ⟨j,sub hj⟩
  exact ⟨i,congrArg Subtype.val hi⟩

theorem pair {i j a b : Fin r} (ij : i ≠ j) (ab : a ≠ b) :
    ∃ p : Equiv.Perm (Fin r), p i = a ∧ p j = b := by
  let q := Equiv.swap i a
  have qi : q i = a := Equiv.swap_apply_left _ _
  have ne : a ≠ q j := qi ▸ q.injective.ne ij
  refine ⟨q.trans (Equiv.swap (q j) b),?_,?_⟩
  · rw [Equiv.trans_apply,qi,Equiv.swap_apply_of_ne_of_ne ne ab]
  · rw [Equiv.trans_apply,Equiv.swap_apply_left]

variable [Field K] {M : Square r σ K} {s : Finset (Fin r)}

theorem Sharp.visible (sharp : Sharp M s) (h : Terms M s) {i : Fin r} (hi : i ∈ s)
    {v : Finset (Fin r)} (zero : ∀ j ∉ v, M i j = 0) : r - s.card < v.card := by
  by_contra! le
  have lt : v.card ≤ sᶜ.card := by simpa [card_compl] using le
  obtain ⟨u,hu⟩ := hit sᶜ v lt
  obtain ⟨p,hp,live⟩ := sharp.complete h u
  have mem : p i ∈ v := by
    by_contra out
    exact live i (zero _ out)
  obtain ⟨j,hj⟩ := hu (p i) mem
  rw [← hp] at hj
  have eq : j.val = i := p.injective hj
  exact mem_compl.mp j.property (eq.symm ▸ hi)

theorem Sharp.separates (sharp : Sharp M s) (h : Terms M s)
    (ne : s.Nonempty) {i : Fin r} (out : i ∉ s) (live : ∀ j, M i j ≠ 0) :
    Function.Injective (M i) := by
  intro a b same
  by_contra ab
  obtain ⟨j,hj⟩ := ne
  obtain ⟨p,pa,pb⟩ := pair (show i ≠ j from fun e => out (e.symm ▸ hj)) ab
  let q := (Equiv.swap i j).trans p
  have qi : q i = b := by simp [q,pb]
  have equal : h.power i a = h.power i b := by
    rw [h.form,h.form,monomial_eq_monomial_iff] at same
    rcases same with eq | ⟨z,_⟩
    · exact eq.1
    · exact (live a (by simp [h.form,z])).elim
  have wt : h.weight (assign sᶜ p) = h.weight (assign sᶜ q) := by
    apply sum_congr rfl
    intro k _
    change h.power k.val (p k.val) = h.power k.val (q k.val)
    by_cases ki : k.val = i
    · rw [ki,pa,qi,equal]
    have kj : k.val ≠ j := fun e => mem_compl.mp k.property (e.symm ▸ hj)
    simp [q,Equiv.swap_apply_of_ne_of_ne ki kj]
  have bad : p i = q i := congrArg (fun u => u ⟨i,mem_compl.mpr out⟩) ((sharp.full h).2 wt)
  exact ab (pa.symm.trans (bad.trans qi))

end Mettapedia.Combinatorics.WitnessRigidity.TightWeights
