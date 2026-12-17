import MettapediaFourColor.AugmentHall

/-!
# Where a fixed sign choice fails

It suffices to inspect independent subsets of the loose vertices. Take
a smallest one that breaks the allowance. Its excess is exactly one
above the allowance. Each neighbour has at least two contacts with the
set, since otherwise deleting a vertex would preserve the violation.
-/
namespace FourColor.Augment
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {q : V → F2} {d : ℕ}

structure Shortage (G : SimpleGraph V) (q : V → F2) (d : ℕ) (S : Finset V) : Prop where
  inside : S ⊆ loose G q
  separate : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y
  count : S.card = (neighbours G q S).card + d + 1
  twice : ∀ y ∈ neighbours G q S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj a y ∧ G.Adj b y

private theorem mono {S T} (h : S ⊆ T) : neighbours G q S ⊆ neighbours G q T := by
  intro y k
  obtain ⟨l,x,a,e⟩ := Finset.mem_filter.mp k
  exact Finset.mem_filter.mpr ⟨l,x,h a,e⟩

theorem shortage_iff (p : PairingChange G (Layer.horizontal G q)) :
    ¬ Budget G q d ↔ ∃ S, Shortage G q d S := by
  classical
  constructor
  · intro no
    let bad := fun S : Finset V => S ⊆ loose G q ∧ (neighbours G q S).card + d < S.card
    have e : ∃ n, ∃ S, bad S ∧ S.card = n := by
      by_contra! h
      exact no ⟨p,fun S k => le_of_not_gt fun a => h _ S ⟨k,a⟩ rfl⟩
    obtain ⟨S,⟨k,big⟩,eq⟩ := Nat.find_spec e
    have small (A : Finset V) (sub : A ⊆ S) (lt : A.card < S.card) :
        A.card ≤ (neighbours G q A).card + d := by
      by_contra! h
      rw [eq] at lt
      exact (Nat.find_min' e ⟨A,⟨sub.trans k,h⟩,rfl⟩).not_gt lt
    have independent (x) (hx : x ∈ S) (y) (hy : y ∈ S) (g : G.Adj x y) : False := by
      let N := neighbours G q S
      have n : x ∈ N := Finset.mem_filter.mpr ⟨k hx,y,hy,g.symm⟩
      have strict : (S \ N).card < S.card :=
        Finset.card_lt_card ⟨Finset.sdiff_subset,fun t => (Finset.mem_sdiff.mp (t hx)).2 n⟩
      have sub : neighbours G q (S \ N) ⊆ N \ S := by
        intro z h
        refine Finset.mem_sdiff.mpr ⟨mono Finset.sdiff_subset h,fun hz => ?_⟩
        obtain ⟨_,u,f,a⟩ := Finset.mem_filter.mp h
        exact (Finset.mem_sdiff.mp f).2 (Finset.mem_filter.mpr
          ⟨k (Finset.mem_sdiff.mp f).1,z,hz,a.symm⟩)
      have bound := (small _ Finset.sdiff_subset strict).trans
        (Nat.add_le_add_right (Finset.card_le_card sub) d)
      have x1 := Finset.card_sdiff_add_card_inter S N
      have x2 := Finset.card_sdiff_add_card_inter N S
      rw [Finset.inter_comm] at x2
      change N.card + d < S.card at big
      omega
    have erase (x) (a : x ∈ S) : S.card ≤ (neighbours G q (S.erase x)).card + d + 1 := by
      have b := small _ (Finset.erase_subset x S) (Finset.card_erase_lt_of_mem a)
      rw [Finset.card_erase_of_mem a] at b
      omega
    have count : S.card = (neighbours G q S).card + d + 1 := by
      obtain ⟨x,a⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
      have t := erase x a
      have bound : (neighbours G q (S.erase x)).card ≤ (neighbours G q S).card :=
        Finset.card_le_card (mono (Finset.erase_subset _ _))
      omega
    refine ⟨S,k,independent,count,?_⟩
    intro y hy
    obtain ⟨_,x,a,g⟩ := Finset.mem_filter.mp hy
    have t := erase x a
    have same : neighbours G q (S.erase x) = neighbours G q S :=
      Finset.eq_of_subset_of_card_le (mono (Finset.erase_subset _ _)) (by omega)
    rw [← same] at hy
    obtain ⟨_,z,b,f⟩ := Finset.mem_filter.mp hy
    exact ⟨x,a,z,(Finset.mem_erase.mp b).2,(Finset.mem_erase.mp b).1.symm,g,f⟩
  rintro ⟨S,h⟩ b
  have := b.2 S h.inside
  have := h.count
  omega

variable [DecidableRel G.Adj]

/-- Count actual edges from S to vertices already claimed by a pair. -/
def contacts (G : SimpleGraph V) [DecidableRel G.Adj] (q : V → F2) (S : Finset V) :=
  ∑ x ∈ S, ((G.neighborFinset x).filter fun y => y ∉ loose G q).card

theorem Shortage.load (cubic : ∀ x, G.degree x = 3)
    {S} (h : Shortage G q d S) : 3 * (d+1) ≤ contacts G q S := by
  classical
  let T := neighbours G q S
  let c (x y : V) := if G.Adj x y then 1 else 0
  have count (x) (A : Finset V) :
      ∑ y ∈ A, c x y = (A.filter (G.Adj x)).card := by
    unfold c
    rw [← Finset.sum_filter]
    simp
  have inside (x) (hx : x ∈ S) :
      ∑ y ∈ T, c x y = ((G.neighborFinset x).filter fun y => y ∈ loose G q).card := by
    rw [count]
    congr 1
    ext y
    simp only [T,neighbours,Finset.mem_filter,mem_neighborFinset]
    exact ⟨fun a => ⟨a.2,a.1.1⟩,fun a => ⟨⟨a.2,x,hx,a.1⟩,a.1⟩⟩
  have total : (∑ x ∈ S, ∑ y ∈ T, c x y) + contacts G q S = S.card * 3 := by
    unfold contacts
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_const_nat
    intro x hx
    rw [inside x hx]
    exact (Finset.card_filter_add_card_filter_not (s := G.neighborFinset x)
      (fun y => y ∈ loose G q)).trans ((card_neighborFinset_eq_degree G x).trans (cubic x))
  have bound : ∑ x ∈ S, ∑ y ∈ T, c x y ≤ T.card * 3 := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _y ∈ T, 3 := by
        apply Finset.sum_le_sum
        intro y _
        have eq : ∑ x ∈ S, c x y = ∑ x ∈ S, c y x := by
          apply Finset.sum_congr rfl
          intro x _
          simp only [c,adj_comm (u := x) (v := y)]
        rw [eq,count]
        have sub : S.filter (G.Adj y) ⊆ G.neighborFinset y :=
          fun x hx => (G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hx).2
        simpa [cubic] using Finset.card_le_card sub
      _ = _ := by simp
  have size : S.card = T.card + d + 1 := h.count
  omega

/-- A geometric criterion for making progress. Only sets with repeated
contacts on their loose boundary and enough contacts with compulsory
pairs can interfere. -/
def Supply (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) :=
  ∃ r : V → F2, PairingChange G (Layer.horizontal G r) ∧
    ∀ S, 3 * n ≤ contacts G r S → ¬ Shortage G r (n-1) S

theorem supply_iff (cubic : ∀ x, G.degree x = 3) {M : SimpleGraph V}
    (s : State G M q) (pos : 0 < rank M) :
    Supply G (rank M) ↔
      ∃ N r, State G N r ∧ Compatible G M N q ∧ rank N < rank M := by
  constructor
  · rintro ⟨r,p,ok⟩
    have budget : Budget G r (rank M-1) := by
      by_contra b
      obtain ⟨S,h⟩ := (shortage_iff p).mp b
      apply ok S _ h
      simpa [Nat.sub_add_cancel pos] using h.load cubic
    obtain ⟨N,t,k,e⟩ := (signs_improve s r).mp ⟨_,Nat.sub_lt pos (by decide),budget⟩
    exact ⟨N,r,t,k,e⟩
  rintro ⟨N,r,t,_,lt⟩
  have b : Budget G r (rank M-1) := exact_budget.mpr ⟨N,t,by omega⟩
  exact ⟨r,b.1,fun S _ h => (shortage_iff b.1).mpr ⟨S,h⟩ b⟩

end
end FourColor.Augment
