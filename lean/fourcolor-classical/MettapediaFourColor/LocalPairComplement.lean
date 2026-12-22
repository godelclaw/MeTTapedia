import MettapediaFourColor.LocalDisjoint
import MettapediaFourColor.LocalSides
import MettapediaFourColor.LocalParityRoute

/-!
# A perfect matching avoiding a given one-pair state

In the bipartite remainder each side has a single vertex of degree three.
Every other degree is two. A set of n vertices on one side sends at least
2n edges into its neighbourhood, which receives at most twice its size
plus one. Hall's condition follows on each side.

Keep a perfect matching of this remainder. To finish while keeping it,
the original two exposed vertices must meet on one complementary cycle.
-/

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G M : SimpleGraph V} {p : V → F2}

section
variable [DecidableRel G.Adj]

private theorem incidence_sum (cubic : ∀ i, G.degree i = 3) (s : State G M p) (S : Finset V) :
    (∑ i ∈ S, ∑ j : V, if G.Adj i j ∧ ¬M.Adj i j then 1 else 0 : ℕ) =
    2 * S.card + (S.filter (Free M)).card := by
  simp_rw [out_degree_of_cubic cubic s]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  simp [mul_comm]

private theorem half_bound (cubic : ∀ i, G.degree i = 3) (s : State G M p)
    (small : ∀ a, ((Finset.univ.filter (Free M)).filter fun i => p i = a).card ≤ 1)
    (S T : Finset V) (a : F2) (side : ∀ i ∈ T, p i = a)
    (covers : ∀ i ∈ S, ∀ j, (G \ M).Adj i j → j ∈ T) : S.card ≤ T.card := by
  have cap : (T.filter (Free M)).card ≤ 1 := by
    refine (Finset.card_le_card ?_).trans (small a)
    intro i h
    obtain ⟨t,f⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,f⟩,side i t⟩
  have bound : 2 * S.card + (S.filter (Free M)).card ≤
      2 * T.card + (T.filter (Free M)).card := by
    rw [← incidence_sum cubic s S, ← incidence_sum cubic s T, Finset.sum_comm]
    let w := fun j i => if G.Adj i j ∧ ¬M.Adj i j then 1 else (0 : ℕ)
    have cut : ∑ j ∈ T, ∑ i ∈ S, w j i = ∑ j, ∑ i ∈ S, w j i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ outside
      exact Finset.sum_eq_zero fun i h => ite_eq_right fun e => outside (covers i h j e)
    rw [← cut]
    refine Finset.sum_le_sum fun j _ => ?_
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (f := w j)
      (Finset.subset_univ S) (fun _ _ _ => Nat.zero_le _))
    exact le_of_eq (Finset.sum_congr rfl fun i _ => by
      simp only [w,adj_comm (G := G) (u := i), adj_comm (G := M) (u := i)])
  omega

/-- The Hall argument uses only the incidence counts and a bound of one
free vertex in each part. -/
theorem complementary_of_cap (cubic : ∀ i, G.degree i = 3) (s : State G M p)
    (cap : ∀ a, ((Finset.univ.filter (Free M)).filter fun i => p i = a).card ≤ 1) :
    ∃ B, Full (G \ M) B := by
  have free : ∀ i, Free (Layer.horizontal (G \ M) p) i :=
    fun _ _ e => s.signs e.1.1 e.1.2 e.2
  have budget : Budget (G \ M) p 0 := by
    refine ⟨⟨fun _ _ e => e.1,fun i j _ h => (free i j h).elim⟩,?_⟩
    intro S _
    let T := neighbours (G \ M) p S
    have mem (i) (h : i ∈ S) (j) (e : (G \ M).Adj i j) : j ∈ T := by
      simp only [T,neighbours,loose,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨free j,i,h,e⟩
    let zero := fun i => p i = 0
    have one : ∀ a : F2, a ≠ 0 → a = 1 := by decide +kernel
    have l := half_bound cubic s cap (S.filter zero) (T.filter fun i => ¬zero i) 1
      (fun i h => one _ (Finset.mem_filter.mp h).2) (by
        intro i h j e
        obtain ⟨b,t⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨mem i b j e,fun z =>
          s.signs e.1 e.2 ((show p i = 0 from t).trans (Eq.symm z))⟩)
    have u := half_bound cubic s cap (S.filter fun i => ¬zero i) (T.filter zero) 0
      (fun _ h => (Finset.mem_filter.mp h).2) (by
        intro i h j e
        obtain ⟨b,t⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨mem i b j e,Classical.byContradiction fun z =>
          s.signs e.1 e.2 ((one _ t).trans (one _ z).symm)⟩)
    have a := Finset.card_filter_add_card_filter_not (s := S) zero
    have b := Finset.card_filter_add_card_filter_not (s := T) zero
    change S.card ≤ T.card + 0
    omega
  obtain ⟨B,h,b⟩ := sufficient budget
  refine ⟨B,⟨⟨h.sub,h.unique⟩,?_⟩⟩
  intro i
  by_contra n
  exact b.not_gt (Finset.card_pos.mpr
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j e => n ⟨j,e⟩⟩⟩)

/-- A rank-two state has a disjoint perfect matching even without
an embedding or any assumption of optimality. -/
theorem complementary_full (g : Geometry G) (s : State G M p) (r : rank M = 2) :
    ∃ B, Full (G \ M) B := by
  exact complementary_of_cap (fun i => (degree_instance_independent i _ _).trans (g.cubic i)) s
    (fun a => (two_sides g s r a).1.le)

end

namespace Route
variable {x y : V} {A B : SimpleGraph V}

theorem even_pair : evenOn A (dot x + dot y) ↔ A.Reachable x y := by
  constructor
  · intro test
    by_contra far
    have ne : x ≠ y := fun h => far (h ▸ .rfl)
    obtain ⟨i,r,n,u⟩ := test.other (x := x) (by simp [dot,ne])
    exact u (by simp [dot,n,show i ≠ y from fun e => far (e ▸ r)])
  intro h
  obtain ⟨_,f⟩ := path h
  exact f.even

omit [Fintype V] in
theorem need_pair (ne : x ≠ y) (ends : ∀ i, Free M i ↔ i = x ∨ i = y) :
    need M = dot x + dot y := by
  funext i
  have eq : (∃ j, M.Adj i j) ↔ ¬ (i = x ∨ i = y) := by
    rw [← ends]; simp [Free]
  by_cases a : i = x
  · subst i; simp [need,eq,dot,ne]
  by_cases b : i = y
  · subst i; simp [need,eq,dot,ne.symm]
  simp [need,eq,dot,a,b]

variable [DecidableRel G.Adj]

/-- The editable region may have any number of components. A single
path suffices and is necessary to complete the second matching there. -/
theorem pair_repair_iff (g : Geometry G) (s : State G M p) (b : Full (G \ M) B)
    (ne : x ≠ y) (ends : ∀ i, Free M i ↔ i = x ∨ i = y) (sub : A ≤ G \ B) :
    (∃ K, Full (G \ B) K ∧ fixes A M K) ↔ A.Reachable x y := by
  have u : Full G B := ⟨⟨b.sub.trans sdiff_le,b.unique⟩,b.hit⟩
  have m : PairingChange (G \ B) M :=
    ⟨fun _ _ e => ⟨s.sub e,fun f => (b.sub f).2 e⟩,s.unique⟩
  rw [repair_iff (fun i => (degree_instance_independent i _ _).trans (u.two g i)) m sub,
    need_pair ne ends,even_pair]

theorem terminal_of_pair (g : Geometry G) (s : State G M p) (b : Full (G \ M) B)
    (ne : x ≠ y) (ends : ∀ i, Free M i ↔ i = x ∨ i = y)
    (h : (G \ B).Reachable x y) : ∃ q, State G B q ∧ ∀ i, ¬Free B i := by
  obtain ⟨K,k,_⟩ := (pair_repair_iff g s b ne ends le_rfl).mpr h
  have u : Full G B := ⟨⟨b.sub.trans sdiff_le,b.unique⟩,b.hit⟩
  have v : Full G K := ⟨⟨k.sub.trans sdiff_le,k.unique⟩,k.hit⟩
  exact state_of_disjoint g u v fun _ _ e f => (k.sub f).2 e

end Route
end
end FourColor.Augment.Local
