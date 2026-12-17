import MettapediaFourColor.AugmentBatch

/-!
# Paired crossings and parity obstructions

Index the cut edges themselves. The first ends are distinct free tips.
The other ends are paired to one another by the old matching. This is
the lifted cut after choosing an end on each crossing strand. No
condition on the embedding or the size of the cut is required.
-/
namespace FourColor.Augment
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V I : Type} {G M N : SimpleGraph V} {q : V → F2}

def residual (G N : SimpleGraph V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬N.Adj x y
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun e => h.2 e.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem failed_iff [Fintype V] (s : State G M q) (m : PairingChange G N) :
    ¬Compatible G M N q ↔ ∃ x, ∃ w : (residual G N).Walk x x, Odd w.length := by
  let e : F2 ≃ Fin 2 := Fintype.equivOfCardEq (by decide +kernel)
  have f : (∃ r, State G N r) ↔ (residual G N).Colorable 2 := by
    constructor
    · rintro ⟨r,h⟩
      exact ⟨Coloring.mk (fun v => e (r v)) fun {x y} k eq =>
        h.signs k.1 k.2 (e.injective eq)⟩
    rintro ⟨c⟩
    exact ⟨fun v => e.symm (c v),m.sub,m.unique,fun {x y} g h eq =>
      c.valid (show (residual G N).Adj x y from ⟨g,h⟩) (e.symm.injective eq)⟩
  rw [exact_repair s m,f,two_colorable_iff_forall_loop_even]
  simp only [not_forall,Nat.not_even_iff_odd]

theorem off_cut (s : State G M q) {x y : V} (h : G.Adj x y) (old : ¬ M.Adj x y)
    (flip : V → F2) : q x + flip x ≠ q y + flip y ↔ flip x = flip y := by
  have bit : ∀ a b c d : F2, a ≠ b → (a+c ≠ b+d ↔ c = d) := by decide +kernel
  exact bit _ _ _ _ (s.signs h old)

structure Crossing (G M : SimpleGraph V) (q : V → F2) (I : Type) where
  tip : I → V
  mid : I → V
  mate : I → I
  mask : V → F2
  tip_inj : Function.Injective tip
  mid_inj : Function.Injective mid
  free : ∀ i, Free M (tip i)
  old : ∀ i, M.Adj (mid i) (mid (mate i))
  same : ∀ i, q (mid i) = q (mid (mate i))
  split : ∀ i, mask (mid i) ≠ mask (mid (mate i))
  edge : ∀ i, G.Adj (tip i) (mid i)
  crosses : ∀ i, mask (tip i) ≠ mask (mid i)
  cover : ∀ x y, G.Adj x y → ¬M.Adj x y → mask x ≠ mask y →
    ∃ i, tip i = x ∧ mid i = y ∨ mid i = x ∧ tip i = y

namespace Crossing
variable (c : Crossing G M q I)

include c in
theorem paired (s : State G M q) : Function.Involutive c.mate := by
  intro i
  exact c.mid_inj (s.unique (c.old _) (c.old i).symm)

theorem apart (i j) : c.tip i ≠ c.mid j :=
  fun eq => c.free i _ (eq.symm ▸ c.old j)

variable [Nonempty I]

def batch (s : State G M q) : Batch G M I where
  l := c.tip
  r := c.mid
  left := c.tip_inj
  right := c.mid_inj
  apart := c.apart
  edge := c.edge
  closed := by
    rintro i y (m|m)
    · exact (c.free i y m).elim
    exact ⟨c.mate i,.inr (s.unique (c.old i) m)⟩
  first := ⟨Classical.arbitrary I,.inl (c.free _)⟩

theorem lift (s : State G M q) :
    State G (c.batch s).result (fun x => q x + c.mask x) := by
  apply (c.batch s).repair s c.mask c.cover
  rintro x y ⟨i,h|h⟩ m
  · change c.tip i = x at h
    exact (c.free i y (h.symm ▸ m)).elim
  change c.mid i = x at h
  subst x
  rw [← s.unique (c.old i) m,c.same i]
  exact fun eq => c.split i (add_left_cancel eq)

variable [Fintype V] [Fintype I]

theorem gain (s : State G M q) : rank (c.batch s).result + Fintype.card I = rank M := by
  classical
  let S := Finset.univ.filter (Free M)
  let T := Finset.univ.image c.tip
  have sub : T ⊆ S := by
    intro x h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,c.free i⟩
  have diff : Finset.univ.filter (Free (c.batch s).result) = S \ T := by
    ext x
    simp only [S,T,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,
      Finset.mem_image,Batch.free_iff]
    refine ⟨fun h => ⟨h.1,fun ⟨i,k⟩ => h.2 ⟨i,.inl k⟩⟩,?_⟩
    rintro ⟨f,h⟩
    refine ⟨f,?_⟩
    rintro ⟨i,k|k⟩
    · exact h ⟨i,k⟩
    change c.mid i = x at k
    exact f _ (k ▸ c.old i)
  have card : T.card = Fintype.card I := by
    simp [T,Finset.card_image_of_injective _ c.tip_inj]
  unfold rank
  rw [diff,← card]
  exact Finset.card_sdiff_add_card_eq_card sub

include c in
theorem advance (s : State G M q) :
    ∃ N r, State G N r ∧ Compatible G M N q ∧
      rank N < rank M ∧ rank N + Fintype.card I = rank M := by
  have h := (c.batch s).joint s (c.lift s)
  exact ⟨_,_,c.lift s,h.1,h.2,c.gain s⟩

end Crossing
end
end FourColor.Augment
