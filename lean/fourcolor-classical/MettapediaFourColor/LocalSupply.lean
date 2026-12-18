import MettapediaFourColor.LocalPacking

/-!
# Quantitative supply from every maximum cut

In a cubic graph a radius-eight ball has at most 766 vertices.
A maximal set of separated free centres therefore supplies a strict
reduction by at least one pair per 766 free vertices.
-/

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p : V → F2} {x y : V}

theorem first_edge (g : Geometry G) (ne : x ≠ y) :
    ∃ z, G.Adj x z ∧ G.dist x y = G.dist z y + 1 := by
  obtain ⟨w,h⟩ := g.conn.exists_walk_length_eq_dist x y
  cases w with
  | nil => exact (ne rfl).elim
  | @cons _ z _ e w =>
    have u := dist_le w
    have v := g.conn.dist_triangle (u := x) (v := z) (w := y)
    rw [dist_eq_one_iff_adj.mpr e] at v
    rw [SimpleGraph.Walk.length_cons] at h
    exact ⟨z,e,by omega⟩

def cone (G : SimpleGraph V) (x y : V) (k : ℕ) :=
  Finset.univ.filter fun z => G.dist y z ≤ k ∧ G.dist x z = G.dist y z + 1

theorem cone_size (g : Geometry G) (k : ℕ) (e : G.Adj x y) :
    (cone G x y k).card ≤ 2 ^ (k + 1) - 1 := by
  induction k generalizing x y with
  | zero =>
    have sub : cone G x y 0 ⊆ {y} := by
      intro i h
      have z := (Finset.mem_filter.mp h).2.1
      exact Finset.mem_singleton.mpr (g.conn.dist_eq_zero_iff.mp (by omega : G.dist y i = 0)).symm
    exact (Finset.card_le_card sub).trans (by simp)
  | succ k ih =>
    let A := (G.neighborFinset y).erase x
    have c : A.card = 2 := by
      have t := Finset.card_erase_add_one ((G.mem_neighborFinset _ _).mpr e.symm)
      rw [card_neighborFinset_eq_degree,g.cubic] at t
      unfold A
      omega
    let B := A.biUnion fun i => cone G y i k
    have size : B.card ≤ 2 * (2 ^ (k + 1) - 1) := by
      refine Finset.card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _ ∈ A, (2 ^ (k + 1) - 1) := Finset.sum_le_sum fun i a =>
          ih ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp a).2)
        _ = _ := by simp [c]
    have sub : cone G x y (k + 1) ⊆ insert y B := by
      intro i h
      obtain ⟨k',t⟩ := (Finset.mem_filter.mp h).2
      by_cases a : i = y
      · exact Finset.mem_insert.mpr (.inl a)
      obtain ⟨z,l,b⟩ := first_edge g (Ne.symm a)
      have d : z ≠ x := by rintro rfl; omega
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨z,Finset.mem_erase.mpr ⟨d,(G.mem_neighborFinset _ _).mpr l⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,b⟩⟩)
    have t := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    have z : 0 < 2 ^ (k + 1) := Nat.pow_pos (by decide)
    rw [pow_succ 2 (k + 1)]
    omega

def ball (G : SimpleGraph V) (x : V) := Finset.univ.filter (fun y => G.dist x y ≤ 8)

theorem ball_size (g : Geometry G) (x : V) : (ball G x).card ≤ 766 := by
  let B := (G.neighborFinset x).biUnion fun i => cone G x i 7
  have size : B.card ≤ 765 := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ G.neighborFinset x, 255 := Finset.sum_le_sum fun i a =>
        cone_size g 7 ((G.mem_neighborFinset _ _).mp a)
      _ = _ := by simp [g.cubic]
  have sub : ball G x ⊆ insert x B := by
    intro i h
    by_cases a : i = x
    · exact Finset.mem_insert.mpr (.inl a)
    have k := (Finset.mem_filter.mp h).2
    obtain ⟨z,l,b⟩ := first_edge g (Ne.symm a)
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨z,(G.mem_neighborFinset _ _).mpr l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,b⟩⟩)
  exact (Finset.card_le_card sub).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right size 1))

theorem separated_supply (g : Geometry G) (F : Finset V) :
    ∃ S, S ⊆ F ∧ Separated G S ∧ F.card ≤ 766 * S.card := by
  let A := F.powerset.filter (Separated G)
  have ex : A.Nonempty := ⟨∅,Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),by simp [Separated]⟩⟩
  obtain ⟨S,u,large⟩ := Finset.exists_max_image A Finset.card ex
  obtain ⟨s,a⟩ := Finset.mem_filter.mp u
  have t := Finset.mem_powerset.mp s
  refine ⟨S,t,a,?_⟩
  have sub : F ⊆ S.biUnion (ball G) := by
    intro i h
    by_contra no
    have far (j) (m : j ∈ S) : 8 < G.dist j i := by
      by_contra! n
      exact no (Finset.mem_biUnion.mpr ⟨j,m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩⟩)
    have fresh : i ∉ S := fun k => by simpa using far i k
    have b : Separated G (insert i S) := by
      intro j hj l hl n
      rcases Finset.mem_insert.mp hj with rfl|v <;> rcases Finset.mem_insert.mp hl with rfl|w
      · exact (n rfl).elim
      · rw [dist_comm]; exact far _ w
      · exact far _ v
      exact a j v l w n
    have hi := large _ (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset h t),b⟩)
    rw [Finset.card_insert_of_notMem fresh] at hi
    omega
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ S, 766 := Finset.sum_le_sum fun x _ => ball_size g x
    _ = _ := by simp [Nat.mul_comm]

theorem opening_supply (g : Geometry G) (h : Peak G p) :
    ∃ b : Actual G, Relation.ReflTransGen (Strict G)
      ⟨(_,p),base (Peak.stable g h)⟩ b ∧
        383 * rank b.val.1 ≤ 382 * rank (req G p) := by
  obtain ⟨S,t,a,d⟩ := separated_supply g (Finset.univ.filter (Free (req G p)))
  obtain ⟨b,w,k,_⟩ := pack g h S a (fun i z => (Finset.mem_filter.mp (t z)).2)
  change rank (req G p) ≤ 766 * S.card at d
  exact ⟨b,w,by omega⟩

end
end FourColor.Augment.Local
