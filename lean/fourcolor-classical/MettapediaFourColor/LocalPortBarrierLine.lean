import MettapediaFourColor.LocalPortBarrierExchange

/-!
# Consecutive exits

If every position in a line is in some allowed pair, some consecutive
pair is allowed. Otherwise the first position and its successor can
use the same far partner. Continue towards that partner until the
pair is consecutive. No bound on the length of the line is needed.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph Bridge
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V] {K M N : SimpleGraph V} {A B C S W : Finset V}
  {x y i j k l : V}


variable [Finite V]

theorem move (no : ¬ Bare K W)
    (mi : i ∈ W) (mj : j ∈ W) (mk : k ∈ W) (ml : l ∈ W)
    (ij : i ≠ j) (ik : i ≠ k) (kl : k ≠ l)
    (p : Allows K W i j) (q : Allows K W k l) (stop : ¬ Allows K W i k) :
    k ≠ j ∧ Allows K W k j := by
  have kj : k ≠ j := by rintro rfl; exact stop p
  refine ⟨kj,?_⟩
  have li : l ≠ i := by rintro rfl; exact stop q.rev
  by_cases lj : l = j
  · exact lj ▸ q
  exact (exchange no ml mk mi mj kl.symm li lj ik.symm kj ij q.rev p).resolve_left
    (fun h => stop h.rev)

theorem consecutive {n : ℕ} (u : Fin (n + 1) ↪ V)
    (mem : ∀ i, u i ∈ W)
    (pair : ∀ i, Bare K W ∨ ∃ j, i ≠ j ∧ Allows K W (u i) (u j)) :
    Bare K W ∨ ∃ i j, i.val + 1 = j.val ∧ Allows K W (u i) (u j) := by
  by_cases ok : Bare K W
  · exact .inl ok
  right
  have all := fun i => (pair i).resolve_left ok
  obtain ⟨j,d,p⟩ := all 0
  by_contra! h
  have reach (a : ℕ) (b : a < n + 1) : u ⟨a,b⟩ ≠ u j ∧ Allows K W (u ⟨a,b⟩) (u j) := by
    induction a with
    | zero => exact ⟨u.injective.ne d,p⟩
    | succ a ih =>
      let i : Fin (n + 1) := ⟨a,by omega⟩
      let k : Fin (n + 1) := ⟨a+1,b⟩
      have prev := ih i.isLt
      obtain ⟨l,e,q⟩ := all k
      exact move ok (mem i) (mem j) (mem k) (mem l) prev.1
        (u.injective.ne (by simp [i])) (u.injective.ne e) prev.2 q (h i k rfl)
  exact (reach j.val j.isLt).1 rfl

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
