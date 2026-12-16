import Mettapedia.Combinatorics.WitnessRigidity.Decoding

/-!
# Minimum costs of restriction codes

Costs are taken separately for ones and zeros. At a live gate the
two child codes are determined, so both costs add. For each sign
we only need the worst minimum cost of a live restriction and
the two minimum costs of producing constants.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {D E : Diagram} {a b p : Bool} {r : Code D.Live}

def Hits (D : Diagram) (r : Code D.Live) : Prop := ∃ w, D.cut w = r

def Active (D : Diagram) : Prop := ∀ i, D.Hits (.inr i)

def Forced (D : Diagram) (b : Bool) : Prop := D.Hits (.inl b)

open scoped Classical in
noncomputable def price (D : Diagram) (p : Bool) (r : Code D.Live) : ℕ :=
  if h : ∃ n, ∃ w, D.cut w = r ∧ D.bits p w = n then Nat.find h else 0

theorem Hits.minimizer (h : D.Hits r) (p : Bool) :
    ∃ w, D.cut w = r ∧ D.bits p w = D.price p r := by
  classical
  obtain ⟨w,h⟩ := h
  have e : ∃ n, ∃ w, D.cut w = r ∧ D.bits p w = n := ⟨_,w,h,rfl⟩
  rw [price,dite_eq_left e]
  exact Nat.find_spec e

theorem price_le (p : Bool) {w : D.Out} (h : D.cut w = r) :
    D.price p r ≤ D.bits p w := by
  classical
  have e : ∃ n, ∃ w, D.cut w = r ∧ D.bits p w = n := ⟨_,w,h,rfl⟩
  rw [price,dite_eq_left e]
  exact Nat.find_min' e ⟨w,h,rfl⟩

theorem unique_product {s : Code E.Live} {z : Code (node a D E).Live}
    (hr : D.Hits r) (hs : E.Hits s)
    (e : ∀ (x : Code D.Live) (y : Code E.Live), step a x y = z ↔ x = r ∧ y = s)
    (p : Bool) : (node a D E).price p z = D.price p r + E.price p s := by
  obtain ⟨w,hw,ew⟩ := hr.minimizer p
  obtain ⟨v,hv,ev⟩ := hs.minimizer p
  have h : (node a D E).cut (w,v) = z := (e _ _).mpr ⟨hw,hv⟩
  apply le_antisymm
  · rw [← ew, ← ev]
    exact price_le (D := node a D E) p h
  obtain ⟨⟨u,t⟩,k,d⟩ := Hits.minimizer (D := node a D E) ⟨_,h⟩ p
  obtain ⟨hu,ht⟩ := (e (D.cut u) (E.cut t)).mp k
  rw [← d]
  exact Nat.add_le_add (price_le p hu) (price_le p ht)

noncomputable def live (D : Diagram) (p : Bool) : ℕ :=
  univ.sup fun i => D.price p (.inr i)

noncomputable def budget (D : Diagram) (b p : Bool) : ℕ :=
  max (D.live p) (D.price p (.inl b))

noncomputable def A (D : Diagram) : ℕ := D.live false + D.live true

noncomputable def U (D : Diagram) (b : Bool) : ℕ := D.budget b false + D.budget b true

theorem live_le (D : Diagram) (b : Bool) : D.A ≤ D.U b :=
  Nat.add_le_add (le_max_left ..) (le_max_left ..)

theorem le_live (D : Diagram) (p : Bool) (i : D.Live) : D.price p (.inr i) ≤ D.live p :=
  le_sup (f := fun i => D.price p (.inr i)) (mem_univ i)

theorem peak (h : Nonempty D.Live) (p : Bool) :
    ∃ i : D.Live, D.live p = D.price p (.inr i) := by
  obtain ⟨i,_,e⟩ := exists_mem_eq_sup univ univ_nonempty (fun i => D.price p (.inr i))
  exact ⟨i,e⟩

theorem price_pos {s : Code D.Live} (t : Formula D) (hr : D.Hits r)
    (hs : D.Hits s) (ne : r ≠ s) (p : Bool) :
    1 ≤ max (D.price p r) (D.price p s) := by
  obtain ⟨w,hw,ew⟩ := hr.minimizer p
  obtain ⟨v,hv,ev⟩ := hs.minimizer p
  by_contra! h
  have e := t.zero_unique (w := w) (v := v) p (by omega) (by omega)
  exact ne (hw.symm.trans ((congrArg D.cut e).trans hv))

theorem budget_pos (t : Formula D) (h : D.Active) (d : 0 < D.c)
    (hb : D.Forced b) (p : Bool) : 1 ≤ D.budget b p := by
  obtain ⟨i⟩ := t.positive.mpr d
  exact (price_pos t (h i) hb (by simp) p).trans (max_le_max (D.le_live p i) le_rfl)

theorem force_guard (t : Formula D) (d : D.c = 0) (b : Bool) : D.Forced b := by
  obtain ⟨w,i,e⟩ := t.both b
  obtain ⟨f,h⟩ := t.decoder
  refine ⟨w,?_⟩
  have k := (h w i).trans e
  cases s : D.cut w with
  | inl v =>
    rw [s] at k
    exact congrArg Sum.inl k
  | inr j => exact False.elim (by have := t.positive.mp ⟨j⟩; omega)

theorem price_guard (t : Formula D) (d : D.c = 0) (b : Bool) :
    2 ≤ D.n + D.price false (.inl b) + D.price true (.inl b) := by
  have k := t.nonempty
  have h : D.Hits (.inl b) := force_guard t d _
  obtain ⟨w,e⟩ := force_guard t d (!b)
  have := t.cost_sum w
  by_contra! hn
  have hv : ∃ p, D.bits p w = 0 := by
    by_cases hw : D.bits true w = 0
    · exact ⟨_,hw⟩
    exact ⟨false,by omega⟩
  obtain ⟨p,hp⟩ := hv
  obtain ⟨v,g,q⟩ := h.minimizer p
  have ev := t.zero_unique (w := w) (v := v) p hp (by cases p <;> omega)
  rw [ev,g] at e
  simp at e

theorem Active.left (h : (node a D E).Active) : D.Active := by
  intro i
  obtain ⟨⟨w,v⟩,e⟩ := h (.inl i)
  exact ⟨w,((left_iff (a := a) (x := D.cut w) (y := E.cut v) i).mp e).1⟩

theorem Active.right (h : (node a D E).Active) : E.Active := by
  intro i
  obtain ⟨⟨w,v⟩,e⟩ := h (.inr (.inl i))
  exact ⟨v,((right_iff (a := a) (x := D.cut w) (y := E.cut v) i).mp e).2⟩

theorem Active.right_forced (h : (node a D E).Active) (d : Nonempty D.Live) :
    E.Forced (!a) := by
  obtain ⟨i⟩ := d
  obtain ⟨⟨w,v⟩,e⟩ := h (.inl i)
  exact ⟨v,((left_iff (a := a) (x := D.cut w) (y := E.cut v) i).mp e).2⟩

theorem Active.left_forced (h : (node a D E).Active) (d : Nonempty E.Live) :
    D.Forced (!a) := by
  obtain ⟨i⟩ := d
  obtain ⟨⟨w,v⟩,e⟩ := h (.inr (.inl i))
  exact ⟨w,((right_iff (a := a) (x := D.cut w) (y := E.cut v) i).mp e).1⟩

theorem Forced.absorber (h : (node a D E).Forced a) : D.Forced a ∨ E.Forced a := by
  obtain ⟨⟨w,v⟩,e⟩ := h
  exact ((absorb_iff (a := a) (x := D.cut w) (y := E.cut v)).mp e).imp
    (fun s => ⟨w,s⟩) (fun s => ⟨v,s⟩)

theorem Forced.neutral (h : (node a D E).Forced (!a)) : D.Forced (!a) ∧ E.Forced (!a) := by
  obtain ⟨⟨w,v⟩,e⟩ := h
  obtain ⟨s,t⟩ := (neutral_iff (a := a) (x := D.cut w) (y := E.cut v)).mp e
  exact ⟨⟨w,s⟩,⟨v,t⟩⟩

theorem Active.only_left (h : (node a D E).Active) (d : Nonempty D.Live) (p : Bool) :
    D.live p + E.price p (.inl (!a)) ≤ (node a D E).live p := by
  obtain ⟨i,hi⟩ := peak d p
  have e := unique_product (a := a) (z := .inr (.inl i))
    (h.left i) (h.right_forced d) (fun _ _ => left_iff i) p
  rw [hi,← e]
  exact le_live _ _ _

theorem Active.only_right (h : (node a D E).Active) (e : Nonempty E.Live) (p : Bool) :
    D.price p (.inl (!a)) + E.live p ≤ (node a D E).live p := by
  obtain ⟨j,hj⟩ := peak e p
  have k := unique_product (a := a) (z := .inr (.inr (.inl j)))
    (h.left_forced e) (h.right j) (fun _ _ => right_iff j) p
  rw [hj,← k]
  exact le_live _ _ _

theorem Active.both_live (h : (node a D E).Active) (d : Nonempty D.Live)
    (e : Nonempty E.Live) (p : Bool) : D.live p + E.live p ≤ (node a D E).live p := by
  obtain ⟨i,hi⟩ := peak d p
  obtain ⟨j,hj⟩ := peak e p
  have k := unique_product (a := a) (z := .inr (.inr (.inr (i,j))))
    (h.left i) (h.right j) (fun _ _ => pair_iff i j) p
  rw [hi,hj,← k]
  exact le_live _ _ _

theorem Active.budgets (h : (node a D E).Active) (d : Nonempty D.Live)
    (e : Nonempty E.Live) (p : Bool) :
    D.live p + E.budget (!a) p ≤ (node a D E).live p ∧
    D.budget (!a) p + E.live p ≤ (node a D E).live p ∧
    D.budget (!a) p + E.budget (!a) p ≤ (node a D E).budget (!a) p := by
  have x := h.only_left d p
  have y := h.only_right e p
  have z := h.both_live d e p
  have k := unique_product (a := a) (z := .inl (!a))
    (h.left_forced e) (h.right_forced d) (fun _ _ => neutral_iff) p
  unfold budget
  omega

theorem Active.branch (h : (node a D E).Active) (d : Nonempty D.Live)
    (e : Nonempty E.Live) :
    D.A + E.U (!a) ≤ (node a D E).A ∧
    D.U (!a) + E.A ≤ (node a D E).A ∧
    D.U (!a) + E.U (!a) ≤ (node a D E).U (!a) := by
  have x := h.budgets d e false
  have y := h.budgets d e true
  unfold A U
  omega

theorem Active.guard_right (h : (node a D E).Active) (d : Nonempty D.Live)
    (t : Formula E) (e : E.c = 0) : D.A + 2 ≤ (node a D E).A + E.n := by
  have hi := price_guard t e (!a)
  have x := h.only_left d false
  have y := h.only_left d true
  unfold A
  omega

theorem Active.guard_left (h : (node a D E).Active) (e : Nonempty E.Live)
    (t : Formula D) (d : D.c = 0) : E.A + 2 ≤ (node a D E).A + D.n := by
  have hi := price_guard t d (!a)
  have x := h.only_right e false
  have y := h.only_right e true
  unfold A
  omega

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
