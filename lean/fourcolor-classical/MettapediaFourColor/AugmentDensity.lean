import MettapediaFourColor.AugmentSupply
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting the crowded stars

In a state with no adjacent free vertices, let a(x) be the number of
free neighbours. A matched vertex has two other slots, so 2 - a(x)
counts incidences with other matched vertices in the remainder. A pair
with a missing free slot can touch at most three free vertices. Charging
each blocked centre to such a pair bounds the number of blocked centres.
-/

namespace FourColor.Augment
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] {G M : SimpleGraph V} [DecidableRel G.Adj]
  {q : V → F2}

private def near (G M : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  ((G.neighborFinset x).filter (Free M)).card

private theorem full_pair (g : Geometry G) (s : State G M q) {x y}
    (m : M.Adj x y) : near G M x ≤ 2 ∧
    (near G M x = 2 → ∀ a, G.Adj x a → a ≠ y → Free M a) := by
  classical
  let B := (G.neighborFinset x).filter (Free M)
  have hy : y ∉ B := fun h => (Finset.mem_filter.mp h).2 _ m.symm
  have sub : insert y B ⊆ G.neighborFinset x :=
    Finset.insert_subset ((G.mem_neighborFinset _ _).mpr (s.sub m)) (Finset.filter_subset _ _)
  have size := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem hy,card_neighborFinset_eq_degree,g.cubic] at size
  change B.card ≤ 2 ∧ (B.card = 2 → _)
  refine ⟨by omega,?_⟩
  intro h a e d
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_insert_of_notMem hy,card_neighborFinset_eq_degree,g.cubic,h])
  have ha := (G.mem_neighborFinset _ _).mpr e
  rw [← eq, Finset.mem_insert] at ha
  exact (Finset.mem_filter.mp (ha.resolve_left d)).2

/-- Count free incidences into any set of target vertices, in both directions. -/
private theorem swap (G M : SimpleGraph V) [DecidableRel G.Adj] (b : V → Prop) [DecidablePred b] :
    (∑ x, if b x then near G M x else 0) =
      ∑ c, if Free M c then ((G.neighborFinset c).filter b).card else 0 := by
  classical
  have aux (p : V → Prop) [DecidablePred p] (x : V) :
      ((G.neighborFinset x).filter p).card = ∑ y, if G.Adj x y ∧ p y then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext y
    simp
  unfold near
  simp_rw [aux, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases a : b y <;> by_cases k : Free M x <;> simp [a,k,adj_comm (u := y) (v := x)]

theorem density (g : Geometry G) (s : State G M q)
    (ind : ∀ ⦃c d⦄, Free M c → G.Adj c d → ¬Free M d)
    (blocked : ∀ c, Free M c → ¬Clear G M c) :
    8 * rank M ≤ 3 * Fintype.card V := by
  classical
  have has (x) : ∃ y, (Free M x ∧ y = x) ∨ M.Adj x y := by
    by_cases h : Free M x
    · exact ⟨x,.inl ⟨h,rfl⟩⟩
    exact (not_forall_not.mp h).imp fun _ k => .inr k
  choose t mate using has
  have rev : Function.Involutive t := by
    intro x
    rcases mate x with ⟨_,h⟩|h
    · rw [h,h]
    rcases mate (t x) with ⟨f,_⟩|k
    · exact (f x h.symm).elim
    exact s.unique k h.symm
  let b := fun x => ¬ Free M x ∧ (near G M x ≠ 2 ∨ near G M (t x) ≠ 2)
  let hit := fun x => if b x then near G M x else 0
  let count := fun x => if Free M x then 1 else 0
  have near_zero (x) (f : Free M x) : near G M x = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y h
    obtain ⟨e,k⟩ := Finset.mem_filter.mp h
    exact ind f ((G.mem_neighborFinset _ _).mp e) k
  have lower : (∑ x, count x) ≤ ∑ x, hit x := by
    unfold hit
    refine le_trans ?_ (swap G M b).ge
    apply Finset.sum_le_sum
    intro c _
    unfold count
    split
    next f =>
      apply Finset.card_pos.mpr
      by_contra no
      apply blocked c f
      intro x y e m
      have n : ¬ Free M x := fun k => k _ m
      have hb : ¬ b x := fun h => no ⟨x,Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,h⟩⟩
      have e' : t x = y := (mate x).elim (fun k => (n k.1).elim) fun k => s.unique k m
      simp only [b,n,not_false_eq_true,true_and,not_or,not_not,e'] at hb
      exact ⟨(full_pair g s m).2 hb.1,(full_pair g s m.symm).2 hb.2⟩
    exact Nat.zero_le _
  have both (x) :
      hit x + hit (t x) + 3 * (near G M x + near G M (t x)) +
        6 * (count x + count (t x)) ≤ 12 := by
    rcases mate x with ⟨f,e⟩|m
    · simp [hit,b,count,e,f,near_zero x f]
    have n : ¬ Free M x := fun k => k _ m
    have d : ¬ Free M (t x) := fun k => k _ m.symm
    have a := (full_pair g s m).1
    have z := (full_pair g s m.symm).1
    simp only [hit,b,count,rev x,n,d,not_false_eq_true,true_and,ite_false]
    split_ifs <;> omega
  have sum := Finset.sum_le_sum (s := Finset.univ) fun x _ => both x
  have twice (p : V → ℕ) : ∑ x, p (t x) = ∑ x, p x :=
    Equiv.sum_comp (Function.Involutive.toPerm t rev) p
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,twice hit,twice count,twice (near G M),
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at sum
  have tot : (∑ x, near G M x) = 3 * (∑ x, count x) := by
    have h := swap G M (fun _ => True)
    simp only [count, Finset.mul_sum,mul_ite,mul_one,mul_zero]
    simpa [g.cubic] using h
  have r : rank M = ∑ x, count x := by
    unfold count rank
    rw [← Finset.sum_filter]
    simp
  omega

theorem above_threshold (g : Geometry G) (s : State G M q)
    (many : 3 * Fintype.card V < 8 * rank M) :
    ∃ N r, State G N r ∧ rank N < rank M := by
  by_contra no
  apply many.not_ge
  apply density g s
  · intro c d f e k
    obtain ⟨N,m,u⟩ := adjacent s f k e
    exact no ⟨N,q,u,descent m.keep m.gain⟩
  exact fun c f h => no (supply g s c f h)

end
end FourColor.Augment
