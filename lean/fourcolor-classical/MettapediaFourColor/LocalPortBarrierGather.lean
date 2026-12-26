import MettapediaFourColor.LocalPortBarrierComplete

/-!
# Gathering the rim onto one component

To see that the complementary circuit runs through the whole rim
it suffices to walk down to a fixed root through unused edges.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V] {K M : SimpleGraph V} {n : ℕ}
  {v : Fin n ↪ V} {p : Fin 6 ↪ Fin n} {u : Fin 6 ↪ V} {E : Fin n → Finset (Fin n)}
  {s : Fin n → Fin n} {T : Finset (Fin 6)} {x y : V}


def gathers (E : Fin n → Finset (Fin n)) (s : Fin n → Fin n)
    (root : Fin n) (r : Fin n → ℕ) :=
  ∀ i, i ≠ root → ∃ j, r j < r i ∧ j ∈ E i ∧ s i ≠ j

def Around (K M : SimpleGraph V) (v : Fin n ↪ V) :=
  Local.Full K M ∧ ∀ i j, (K \ M).Reachable (v i) (v j)

theorem Plan.around (f : Figure K v p u E) (q : Plan p E T s)
    (a : OutsidePair K M (vacancy v u T)) {root : Fin n} {r : Fin n → ℕ}
    (steps : gathers E s root r) : Around K (filled M v p u T s) v := by
  have path (i : Fin n) : (K \ filled M v p u T s).Reachable (v i) (v root) := by
    induction i using WellFounded.induction (measure r).wf with
    | h i ih =>
      by_cases endAt : i = root
      · rw [endAt]
      obtain ⟨j,l,hj,free⟩ := steps i endAt
      exact (q.keep f a hj free).reachable.trans (ih j l)
  exact ⟨q.full f a,fun i j => (path i).trans (path j).symm⟩

def reserved (k : Fin 6) : Finset (Fin 6) :=
  if k = 0 then ∅ else {k - 1,k}

theorem usable.read (h : usable K (rimSet v) u) :
    ∃ k M, OutsidePair K M (vacancy v u (reserved k)) := by
  rcases h with ⟨M,m⟩|⟨i,j,e,M,m⟩
  · exact ⟨0,M,by simpa [vacancy,reserved] using m⟩
  have nonzero : j ≠ 0 := by omega
  have pred : j - 1 = i := by
    have := (by decide : ∀ i j : Fin 6, i.val + 1 = j.val → j - 1 = i)
    exact this i j e
  exact ⟨j,M,by simpa [vacancy,reserved,nonzero,pred] using m⟩

theorem Figure.collect (f : Figure K v p u E) (h : usable K (rimSet v) u)
    (root : Fin n)
    (plans : ∀ k, ∃ s r, Plan p E (reserved k) s ∧ gathers E s root r) :
    ∃ M, Around K M v := by
  obtain ⟨k,M,m⟩ := h.read
  obtain ⟨s,r,a,b⟩ := plans k
  exact ⟨_,a.around f m b⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
