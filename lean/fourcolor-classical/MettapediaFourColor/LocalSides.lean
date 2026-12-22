import MettapediaFourColor.LocalJoin
import MettapediaFourColor.AugmentSupply
import Mettapedia.GraphTheory.FiniteDegree

/-!
# The two sides of the last obstruction

Each matched vertex has two edges in the bipartite remainder and each
free vertex has three. Counting from both shores determines the signs
of the last two free vertices, irrespective of how signs were chosen.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] {G M : SimpleGraph V} {p : V → F2}
  {D : Finset V} {x y : V}

theorem out_degree_of_cubic [DecidableRel G.Adj] (cubic : ∀ i, G.degree i = 3)
    (s : State G M p) (x : V) :
    (∑ y, if G.Adj x y ∧ ¬M.Adj x y then 1 else 0 : ℕ) =
    2 + (if Free M x then 1 else 0) := by
  let L := Finset.univ.filter (G.Adj x)
  have size : L.card = 3 := by
    have e : L = G.neighborFinset x := by ext; simp [L]
    rw [e,card_neighborFinset_eq_degree]
    exact (degree_instance_independent x _ _).trans (cubic x)
  have k : (L.filter (M.Adj x)).card = if Free M x then 0 else 1 := by
    split
    · rename_i h
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      exact fun _ e => h _ (Finset.mem_filter.mp e).2
    rename_i h
    obtain ⟨y,e⟩ := not_forall_not.mp h
    rw [Finset.card_eq_one]
    refine ⟨y,?_⟩
    ext z
    rw [Finset.mem_filter,Finset.mem_singleton]
    exact ⟨fun a => s.unique a.2 e,fun a => a.symm ▸
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,s.sub e⟩,e⟩⟩
  have a := Finset.card_filter_add_card_filter_not (s := L) (M.Adj x)
  rw [← Finset.sum_filter,← Finset.filter_filter]
  simp only [Finset.sum_const,smul_eq_mul,mul_one]
  change (L.filter fun y => ¬M.Adj x y).card = _
  split_ifs at k ⊢ <;> omega

theorem out_degree [DecidableRel G.Adj] (g : Geometry G)
    (s : State G M p) (x : V) :
    (∑ y, if G.Adj x y ∧ ¬M.Adj x y then 1 else 0 : ℕ) =
    2 + (if Free M x then 1 else 0) :=
  out_degree_of_cubic (fun i => (degree_instance_independent i _ _).trans (g.cubic i)) s x

theorem balance [DecidableRel G.Adj] (g : Geometry G) (s : State G M p)
    (a : F2) :
    2 * (Finset.univ.filter (fun x => p x = a)).card +
      ((Finset.univ.filter (Free M)).filter (fun x => p x = a)).card =
    2 * (Finset.univ.filter (fun x => p x ≠ a)).card +
      ((Finset.univ.filter (Free M)).filter (fun x => p x ≠ a)).card := by
  let cost := fun (P : V → Prop) (i j : V) =>
    if P i ∧ (G.Adj i j ∧ ¬M.Adj i j) then 1 else (0 : ℕ)
  have side (P : V → Prop) [DecidablePred P] :
      2 * (Finset.univ.filter P).card +
        ((Finset.univ.filter (Free M)).filter P).card = ∑ i, ∑ j, cost P i j := by
    have eq (i : V) : (∑ j, cost P i j) =
        (if P i then 2 else 0) + (if Free M i ∧ P i then 1 else 0) := by
      by_cases k : P i
      · simpa only [cost,k,true_and,and_true,ite_true] using out_degree g s i
      simp [cost,k]
    simp_rw [eq]
    rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,Finset.filter_filter]
    simp [mul_comm]
  refine Eq.trans (side (fun x => p x = a)) (Eq.trans ?_ (side (fun x => p x ≠ a)).symm)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have k : (p j = a ∧ (G.Adj j i ∧ ¬M.Adj j i)) ↔ (p i ≠ a ∧ (G.Adj i j ∧ ¬M.Adj i j)) := by
    rw [adj_comm (G := G) (u := j),adj_comm (G := M) (u := j)]
    constructor
    · exact fun ⟨h,e,n⟩ => ⟨fun z => s.signs e n (z.trans h.symm),e,n⟩
    exact fun ⟨h,e,n⟩ => ⟨(show ∀ x y z : F2, x ≠ z → x ≠ y → y = z by decide +kernel)
      _ _ _ h (s.signs e n),e,n⟩
  simp only [cost,k]
  split_ifs <;> rfl

theorem two_sides [DecidableRel G.Adj] (g : Geometry G) (s : State G M p)
    (r : rank M = 2) (a : F2) :
    ((Finset.univ.filter (Free M)).filter (fun x => p x = a)).card = 1 ∧
    2 * (Finset.univ.filter (fun x => p x = a)).card = Fintype.card V := by
  have b := balance g s a
  have d := count (G := G) (M := M) ⟨s.sub,s.unique⟩
  have e := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x => p x = a)
  have f := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (Free M))
    (fun x => p x = a)
  rw [Finset.card_univ] at e
  unfold rank at *
  simp only [ne_eq] at b
  omega

theorem Core.exact_pair [DecidableRel G.Adj] (g : Geometry G) (c : Core G p D)
    (r : deficit G p = 2) (ne : x ≠ y) :
    Together G p {x,y} ↔ x ∈ D ∧ y ∈ D ∧ p x ≠ p y := by
  refine ⟨fun k => ?_,fun h => c.across h.1 h.2.1 h.2.2⟩
  have t := (c.must k).1
  refine ⟨t (by simp),t (by simp),?_⟩
  obtain ⟨M,s,b,u⟩ := k
  intro eq
  have card := (two_sides g s (b.trans r) (p y)).1
  obtain ⟨i,a⟩ := Finset.card_eq_one.mp card
  have key (j) (h : j ∈ ({x,y} : Finset V)) (l : p j = p y) : j = i :=
    Finset.mem_singleton.mp (a ▸ Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,u j h⟩,l⟩)
  exact ne ((key x (by simp) eq).trans (key y (by simp) rfl).symm)

end
end FourColor.Augment.Local
