import MettapediaFourColor.LocalGreedyLoop

/-!
# Minimum edit cost on a finite diagram

Nodes carry sign fields on a common graph. A graph edge is required
at some nodes, forbidden at others and optional elsewhere. Price a
change by the weight of the link. Solve a binary cut problem separately
for each graph edge, breaking ties by taking a smallest set of nodes.

Two edges with a common end can never select the same node. Removing
the overlap from both cuts preserves their forced sides and cannot raise
their combined cost. Minimality of their sizes then excludes overlap.
-/

namespace FourColor.Augment.Local.Diagram
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {ι V : Type} [Fintype ι]

def pay (w : ι → ι → ℕ) (S : Finset ι) (i j : ι) : ℕ :=
  if i ∈ S ↔ j ∈ S then 0 else w i j

def cost (w : ι → ι → ℕ) (S : Finset ι) := ∑ i, ∑ j, pay w S i j

theorem trim (w : ι → ι → ℕ) (A B : Finset ι) :
    cost w (A \ B) + cost w (B \ A) ≤ cost w A + cost w B := by
  unfold cost
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases a : i ∈ A <;> by_cases b : i ∈ B <;>
    by_cases c : j ∈ A <;> by_cases d : j ∈ B <;> simp [pay,a,b,c,d]

/-- Minimize first the cut price and then the number of selected nodes. -/
structure Small (c : Finset ι → ℕ) (ok : Finset ι → Prop) (A : Finset ι) : Prop where
  valid : ok A
  best : ∀ B, ok B → c A ≤ c B
  few : ∀ B, ok B → c B = c A → A.card ≤ B.card

theorem select (c : Finset ι → ℕ) {ok : Finset ι → Prop} (existsSet : ∃ A, ok A) :
    ∃ A, Small c ok A := by
  classical
  let choices := Finset.univ.filter ok
  have mem (A) : A ∈ choices ↔ ok A := by simp [choices]
  obtain ⟨A,h⟩ := existsSet
  obtain ⟨B,hb,best⟩ := choices.exists_min_image c ⟨A,(mem A).mpr h⟩
  let cheap := choices.filter (fun S => c S = c B)
  obtain ⟨C,hc,few⟩ := cheap.exists_min_image Finset.card ⟨B,Finset.mem_filter.mpr ⟨hb,rfl⟩⟩
  obtain ⟨valid,eq⟩ := Finset.mem_filter.mp hc
  exact ⟨C,(mem C).mp valid,fun S k => eq.trans_le (best S ((mem S).mpr k)),
    fun S k e => few S (Finset.mem_filter.mpr ⟨(mem S).mpr k,e.trans eq⟩)⟩

omit [Fintype ι] in
theorem Small.disjoint {c : Finset ι → ℕ} {a b : Finset ι → Prop} {A B : Finset ι}
    (reduce : ∀ X Y, c (X \ Y) + c (Y \ X) ≤ c X + c Y)
    (m : Small c a A) (n : Small c b B) (h : a (A \ B)) (k : b (B \ A)) :
    Disjoint A B := by
  have p := m.best _ h
  have q := n.best _ k
  have r := reduce A B
  have eq := Finset.eq_of_subset_of_card_le Finset.sdiff_subset (m.few _ h (by omega))
  exact Finset.disjoint_left.mpr fun i l t =>
    (Finset.mem_sdiff.mp (show i ∈ A \ B from eq.symm ▸ l)).2 t

/-- At each node L is a legal matching. U bounds the edges allowed
there. Equality pins the node to an actual prescribed matching. -/
structure DiagramData (G : SimpleGraph V) (ι : Type) where
  signs : ι → V → F2
  L : ι → SimpleGraph V
  U : ι → SimpleGraph V
  legal : ∀ i, State G (L i) (signs i)
  fit : ∀ i, L i ≤ U i

variable {G : SimpleGraph V} (D : DiagramData G ι)

def Valid (i : ι) (M : SimpleGraph V) :=
  State G M (D.signs i) ∧ D.L i ≤ M ∧ M ≤ D.U i

def Eligible (e : Sym2 V) (S : Finset ι) :=
  ∀ i, (e ∈ (D.L i).edgeSet → i ∈ S) ∧
    (i ∈ S → ∃ M, Valid D i M ∧ e ∈ M.edgeSet)

def live (M : ι → SimpleGraph V) (e : Sym2 V) : Finset ι :=
  Finset.univ.filter fun i => e ∈ (M i).edgeSet

theorem support {M : ι → SimpleGraph V} (h : ∀ i, Valid D i (M i)) (e : Sym2 V) :
    Eligible D e (live M e) := by
  obtain ⟨x,y⟩ := e
  intro i
  simp only [live,Finset.mem_filter,Finset.mem_univ,true_and,mem_edgeSet]
  exact ⟨fun a => (h i).2.1 a,fun b => ⟨_,h i,b⟩⟩

omit [Fintype ι] in
theorem subtract {x y z : V} (ne : y ≠ z) {A B : Finset ι}
    (a : Eligible D s(x, y) A) (b : Eligible D s(x, z) B) :
    Eligible D s(x, y) (A \ B) := by
  intro i
  refine ⟨fun e => Finset.mem_sdiff.mpr ⟨(a i).1 e,?_⟩,
    fun h => (a i).2 (Finset.mem_sdiff.mp h).1⟩
  intro k
  obtain ⟨M,ok,g⟩ := (b i).2 k
  exact ne (ok.1.unique (ok.2.1 e) g)

/-- A common posimodular cost on sets of nodes suffices. -/
theorem combine_for (c : Finset ι → ℕ)
    (reduce : ∀ X Y, c (X \ Y) + c (Y \ X) ≤ c X + c Y) :
    ∃ M : ι → SimpleGraph V, (∀ i, Valid D i (M i)) ∧
      ∀ e, Small c (Eligible D e) (live M e) := by
  have existsSet (e : Sym2 V) : ∃ A, Small c (Eligible D e) A :=
    select c ⟨_,support D (M := D.L) (fun i => ⟨D.legal i,le_rfl,D.fit i⟩) e⟩
  choose S best using existsSet
  have use {i x y} (h : i ∈ S s(x, y)) : G.Adj x y ∧ (D.U i).Adj x y := by
    obtain ⟨M,k,e⟩ := ((best _).valid i).2 h
    exact ⟨k.1.sub e,k.2.2 e⟩
  let M (i : ι) : SimpleGraph V := {
    Adj x y := i ∈ S s(x, y)
    symm := ⟨fun x y h => by rw [Sym2.eq_swap]; exact h⟩
    loopless := ⟨fun _ h => (use h).1.ne rfl⟩ }
  refine ⟨M,?_,?_⟩
  · intro i
    have low : D.L i ≤ M i := fun x y h => ((best s(x, y)).valid i).1 h
    refine ⟨⟨fun _ _ h => (use h).1,?_,fun _ _ g k => (D.legal i).signs g (fun h => k (low h))⟩,
      low,fun _ _ h => (use h).2⟩
    intro x y z a b
    by_contra n
    have l := best s(x, y)
    have r := best s(x, z)
    exact Finset.disjoint_left.mp (Small.disjoint reduce l r (subtract D n l.valid r.valid)
      (subtract D (Ne.symm n) r.valid l.valid)) a b
  · intro e
    have eq : (live M e) = S e := by
      ext i
      simp only [live,Finset.mem_filter,Finset.mem_univ,true_and]
      obtain ⟨x,y⟩ := e
      rfl
    rw [eq]
    exact best e

theorem combine (w : ι → ι → ℕ) :
    ∃ M : ι → SimpleGraph V, (∀ i, Valid D i (M i)) ∧
      ∀ e, Small (cost w) (Eligible D e) (live M e) :=
  combine_for D (cost w) (trim w)

end
end FourColor.Augment.Local.Diagram
