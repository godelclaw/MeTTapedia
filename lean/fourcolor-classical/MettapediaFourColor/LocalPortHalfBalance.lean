import MettapediaFourColor.LocalPortHalfTally
import MettapediaFourColor.LocalPortHalfPair
import MettapediaFourColor.LocalPortDuplexWords
/-!
# Cancellation on every class of the shared eight-cycle
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Slope
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts PlanarCuts.Measure
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

namespace Half

attribute [local instance] Classical.propDecidable
open Port.Wheel (naming relabel)
variable {V : Type} {H : SimpleGraph V} {r : Fin 8 → V} {P : (V → Ink) → Prop}

theorem tally_perm (f : Ink → Ink) (inj : Function.Injective f) (w : Rim) :
    tally (f ∘ w) = tally w := by
  let e := Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩
  rw [tally_eq, tally_eq]
  symm
  refine Fintype.sum_equiv e _ _ fun x => Fintype.sum_equiv e _ _ fun y =>
    Fintype.sum_equiv e _ _ fun z => ?_
  have h : far (f ∘ w) (f y) (f z) = f ∘ far w y z := by
    funext j
    fin_cases j <;> rfl
  change (if exceptJ w x y z then diff (far w y z) else 0) =
    (if exceptJ (f ∘ w) (f x) (f y) (f z) then diff (far (f ∘ w) (f y) (f z)) else 0)
  simp only [exceptJ, common, h, diff, Six.entry, Vertex.Tally.Duplex.formula,
    Function.comp_apply, ne_eq, inj.eq_iff]


variable [Fintype V] [DecidableEq V]

theorem named (disk : PlanarCuts H r) (s : Stable H P) (q : Quiet (weight disk s)) :
    ∑ p ∈ slice H P, score (p ∘ r) = 0 := by
  let b := weight disk s
  have read (u : Rim) : ∑ p ∈ slice H P, flag (p ∘ r) u = (b.mass u : ℤ) := by
    simp only [flag, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  simp only [score, Finset.sum_sub_distrib, Finset.sum_add_distrib, read, sub_eq_zero]
  have rename : Uniform b := q.colors
  rw [rename (i := 3) (w := ![A, 0, A, B, 0, A, C, B]) (v := ![0, A, 0, B, A, 0, C, B])
    (by decide +kernel)]
  rw [rename (i := 3) (w := ![A, 0, A, B, 0, C, 0, B]) (v := ![0, A, 0, B, A, C, A, B])
    (by decide +kernel)]
  rw [rename (i := 3) (w := ![A, 0, A, B, 0, C, B, 0]) (v := ![0, A, 0, B, A, C, B, A])
    (by decide +kernel)]
  rw [rename (i := 2) (w := ![B, 0, A, B, 0, A, B, A]) (v := ![0, A, B, 0, A, B, 0, B])
    (by decide +kernel)]
  rw [rename (i := 2) (w := ![B, 0, A, B, 0, A, C, A]) (v := ![0, A, B, 0, A, B, C, B])
    (by decide +kernel)]
  rw [rename (i := 2) (w := ![B, 0, A, B, 0, C, B, 0]) (v := ![0, A, B, 0, A, C, 0, A])
    (by decide +kernel)]
  rw [rename (i := 3) (w := ![A, 0, A, B, 0, B, A, B]) (v := ![0, A, 0, B, A, B, 0, B])
    (by decide +kernel)]
  rw [rename (i := 3) (w := ![A, 0, A, B, 0, B, C, B]) (v := ![0, A, 0, B, A, B, C, B])
    (by decide +kernel)]
  rw [rename (i := 3) (w := ![A, 0, A, B, 0, C, A, 0]) (v := ![0, A, 0, B, A, C, 0, A])
    (by decide +kernel)]
  rw [rename (i := 2) (w := ![B, 0, A, B, 0, B, C, A]) (v := ![0, A, B, 0, A, 0, C, B])
    (by decide +kernel)]
  rw [rename (i := 2) (w := ![B, 0, A, B, 0, C, 0, A]) (v := ![0, A, B, 0, A, C, A, B])
    (by decide +kernel)]
  rw [rename (i := 2) (w := ![B, 0, A, B, 0, C, A, 0]) (v := ![0, A, B, 0, A, C, B, A])
    (by decide +kernel)]
  have a : b.mass ![0, A, B, 0, A, B, 0, B] = 0 := q.ban7
  have c : b.mass ![0, A, 0, B, A, B, 0, B] = 0 := q.ban6
  rw [a, c]
  have m := q.pair1.trans (q.pair2.trans q.pair3)
  dsimp only [b]
  rw [q.pair0, m, q.pair4, q.pair5, q.pair6]
  omega

private theorem names : ∀ a b c : Ink,
    (∀ i j, relabel a b c i = relabel a b c j ↔ i = j) ∧
    relabel a b c a = 0 ∧
    (a ≠ b → relabel a b c b = A) ∧ (a ≠ c → b ≠ c → a ≠ b → relabel a b c c = B) := by
  decide +kernel


set_option maxHeartbeats 600000 in
-- Relabelling each of the three coordinates also relabels the whole field.
theorem balance (disk : PlanarCuts H r) (s : Stable H P)
    (q : Quiet (weight disk s)) :
    ∑ p ∈ slice H P, tally (p ∘ r) = 0 := by
  have avoid (p) (hp : p ∈ slice H P) : ¬ fill (p ∘ r) :=
    q.avoid _ (Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩)
  let S := slice H P
  have proper (p) (hp : p ∈ S) : RimWord.Proper (p ∘ r) :=
    fun i => (Finset.mem_filter.mp hp).2.1 (disk.rim i)
  rw [← Finset.sum_fiberwise S (fun p => key (p ∘ r)) (fun p => tally (p ∘ r))]
  apply Finset.sum_eq_zero
  rintro ⟨a, b, c⟩ _
  let f := relabel a b c
  obtain ⟨eq, af, bf, cf⟩ := names a b c
  have inj : Function.Injective f := fun _ _ h => (eq _ _).mp h
  let F : (V → Ink) → V → Ink := fun p => f ∘ p
  have lift : Function.Injective F := fun _ _ k => funext fun v => inj (congrFun k v)
  have ok (p) (hp : p ∈ S) : F p ∈ S := by
    obtain ⟨g, u⟩ := (Finset.mem_filter.mp hp).2
    have e := naming g a b c
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Vertex.route_proper g e, (s g e).mpr u⟩
  have covers : S.image F = S :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr ok)
      (Finset.card_image_of_injective S lift).symm.le
  rw [Finset.sum_filter]
  by_cases distinct : a ≠ b ∧ b ≠ c ∧ a ≠ c
  · have eqn : ∑ p ∈ S, score (F p ∘ r) = 0 := by
      rw [← Finset.sum_image (f := fun p => score (p ∘ r)) lift.injOn, covers]
      exact named disk s q
    refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) eqn
    split_ifs with k
    · obtain ⟨x, y, z⟩ := Prod.mk.inj k |>.imp_right Prod.mk.inj
      rw [← tally_perm f inj]
      exact score_eq _ (proper _ (ok p hp)) (avoid _ (ok p hp))
        ((congrArg f x).trans af) ((congrArg f y).trans (bf distinct.1))
        ((congrArg f z).trans (cf distinct.2.2 distinct.2.1 distinct.1))
    symm
    apply silent
    left
    intro e
    obtain ⟨x, y, z⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
    exact k (Prod.ext (inj (x.trans af.symm)) (Prod.ext
      (inj (y.trans (bf distinct.1).symm))
      (inj (z.trans (cf distinct.2.2 distinct.2.1 distinct.1).symm))))
  apply Finset.sum_eq_zero
  intro p hp
  split_ifs with k
  · obtain ⟨x, y, z⟩ := Prod.mk.inj k |>.imp_right Prod.mk.inj
    have ac : a ≠ c → False := fun g => distinct ⟨
      fun t => proper p hp 1 (x.trans (t.trans y.symm)),
      fun t => proper p hp 2 (y.trans (t.trans z.symm)), g⟩
    exact ite_eq_right (fun k => ac (x.symm.trans_ne (k.2.trans_eq z)))
  rfl

end Half
end
end FourColor.Augment.Local.Port.Dual.Moment.Slope
