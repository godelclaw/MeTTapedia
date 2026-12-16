import Mettapedia.Combinatorics.WitnessRigidity.LayerPrices

/-!
# Hamming weights inside a restriction fiber

A live code has a single product fiber, as does a neutral constant.
The absorbing constant gives two cylinders. When both are nonempty
they intersect, so their union still has no missing weight.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {D E : Diagram} {a b p : Bool}

def Interval (D : Diagram) (P : D.Out → Prop) : Prop :=
  ∀ u v, P u → P v → ∀ k, min (D.bits true u) (D.bits true v) ≤ k →
    k ≤ max (D.bits true u) (D.bits true v) → ∃ w, P w ∧ D.bits true w = k

variable {P Q : D.Out → Prop} {R : E.Out → Prop}

theorem Interval.of_iff (h : D.Interval P) (e : ∀ u, P u ↔ Q u) : D.Interval Q := by
  rwa [← funext fun u => propext (e u)]

theorem Interval.union (h : D.Interval P) (g : D.Interval Q)
    (bridge : ∀ u v, P u → Q v → ∃ w, P w ∧ Q w) :
    D.Interval (fun u => P u ∨ Q u) := by
  have cross (u v) (i : P u) (j : Q v) (k)
      (lo : min (D.bits true u) (D.bits true v) ≤ k)
      (hi : k ≤ max (D.bits true u) (D.bits true v)) :
      ∃ w, (P w ∨ Q w) ∧ D.bits true w = k := by
    obtain ⟨z,x,y⟩ := bridge u v i j
    by_cases c : min (D.bits true u) (D.bits true z) ≤ k ∧ k ≤ max (D.bits true u) (D.bits true z)
    · obtain ⟨w,e,r⟩ := h u z i x k c.1 c.2
      exact ⟨w,.inl e,r⟩
    obtain ⟨w,e,r⟩ := g v z j y k (by omega) (by omega)
    exact ⟨w,.inr e,r⟩
  rintro u v (i|i) (j|j) k lo hi
  · obtain ⟨w,e,r⟩ := h u v i j k lo hi
    exact ⟨w,.inl e,r⟩
  · exact cross u v i j k lo hi
  · exact cross v u j i k (by omega) (by omega)
  obtain ⟨w,e,r⟩ := g u v i j k lo hi
  exact ⟨w,.inr e,r⟩

theorem Interval.product (h : D.Interval P) (g : E.Interval R) (a : Bool) :
    (node a D E).Interval (fun w => P w.1 ∧ R w.2) := by
  rintro ⟨u,x⟩ ⟨v,y⟩ ⟨hu,hx⟩ ⟨hv,hy⟩ k lo hi
  simp only [node] at lo hi
  let i := max (min (D.bits true u) (D.bits true v))
    (k - max (E.bits true x) (E.bits true y))
  have li : min (D.bits true u) (D.bits true v) ≤ i := le_max_left ..
  have ui : i ≤ max (D.bits true u) (D.bits true v) := by unfold i; omega
  have hs : i + min (E.bits true x) (E.bits true y) ≤ k := by unfold i; omega
  have ht : k ≤ i + max (E.bits true x) (E.bits true y) := by unfold i; omega
  obtain ⟨l,s,r⟩ := h u v hu hv i li ui
  obtain ⟨m,e,t⟩ := g x y hx hy (k-i) (by omega) (by omega)
  exact ⟨(l,m),⟨s,e⟩,by change D.bits true l + E.bits true m = k; omega⟩

theorem Interval.tiny (h : ∀ v, D.bits true v ≤ 1) (P : D.Out → Prop) :
    D.Interval P := by
  intro u v i j k lo hi
  have := h u
  have := h v
  by_cases e : D.bits true u = k
  · exact ⟨u,i,e⟩
  exact ⟨v,j,by omega⟩

theorem all_interval (t : Formula D) : D.Interval (fun _ => True) := by
  induction t with
  | inner s => exact Interval.tiny (D := inner s) (fun _ => Nat.zero_le _) _
  | outer s =>
    apply Interval.tiny
    intro w
    change Bool at w
    cases w <;> cases s <;> decide
  | node a _ _ ih ik =>
    exact (ih.product ik a).of_iff (fun _ => by simp)

theorem fiber_interval (t : Formula D) (r : Code D.Live) :
    D.Interval (fun u => D.cut u = r) := by
  induction t with
  | inner s => exact Interval.tiny (D := inner s) (fun _ => Nat.zero_le _) _
  | outer s =>
    apply Interval.tiny
    intro w
    change Bool at w
    cases w <;> cases s <;> decide
  | @node a D E t u ih ik =>
    rcases r with b|i|j|⟨i,j⟩
    · rcases show b = a ∨ b = !a by cases a <;> cases b <;> decide with rfl|rfl
      · have x := ((ih (.inl b)).product (all_interval u) b).of_iff
          (Q := fun (w : (node b D E).Out) => D.cut w.1 = .inl b) (fun _ => by simp)
        have y := ((all_interval t).product (ik (.inl b)) b).of_iff
          (Q := fun (w : (node b D E).Out) => E.cut w.2 = .inl b) (fun _ => by simp)
        exact (x.union y (fun v w e f => ⟨(v.1,w.2),e,f⟩)).of_iff
          (fun w => (absorb_iff (a := b) (x := D.cut w.1) (y := E.cut w.2)).symm)
      exact ((ih (.inl (!a))).product (ik (.inl (!a))) a).of_iff
        (fun w => (neutral_iff (a := a) (x := D.cut w.1) (y := E.cut w.2)).symm)
    · exact ((ih (.inr i)).product (ik (.inl (!a))) a).of_iff
        (fun w => (left_iff (a := a) (x := D.cut w.1) (y := E.cut w.2) i).symm)
    · exact ((ih (.inl (!a))).product (ik (.inr j)) a).of_iff
        (fun w => (right_iff (a := a) (x := D.cut w.1) (y := E.cut w.2) j).symm)
    exact ((ih (.inr i)).product (ik (.inr j)) a).of_iff
      (fun w => (pair_iff (a := a) (x := D.cut w.1) (y := E.cut w.2) i j).symm)

/-- The two prices recover every feasible Hamming weight. -/
theorem fiber_iff (t : Formula D) (r : Code D.Live) (k : ℕ) :
    (∃ w, D.cut w = r ∧ D.bits true w = k) ↔
      D.Hits r ∧ D.price true r ≤ k ∧ D.price false r + k ≤ D.n := by
  constructor
  · rintro ⟨w,e,rfl⟩
    have := t.cost_sum w
    have := price_le false e
    exact ⟨⟨w,e⟩,price_le _ e,by omega⟩
  rintro ⟨h,i,j⟩
  obtain ⟨u,hu,eu⟩ := h.minimizer true
  obtain ⟨v,hv,ev⟩ := h.minimizer false
  have := t.cost_sum v
  exact fiber_interval t r u v hu hv k (by omega) (by omega)

noncomputable def threshold (D : Diagram) (p : Bool) : ℕ :=
  max (D.budget false p) (D.budget true p)

theorem threshold_le_iff (D : Diagram) (p : Bool) (k : ℕ) :
    D.threshold p ≤ k ↔ ∀ r, D.price p r ≤ k := by
  constructor
  · intro h r
    unfold threshold budget at h
    rcases r with (_|_)|i
    · omega
    · omega
    have := D.le_live p i
    omega
  intro h
  have x : D.live p ≤ k := Finset.sup_le fun i _ => h (.inr i)
  exact max_le (max_le x (h _)) (max_le x (h _))

theorem band_iff (t : Formula D) (k w : ℕ) :
    D.Covers k w ↔ (∀ r, D.Hits r) ∧ D.threshold true ≤ k+w ∧ D.threshold false + k ≤ D.n := by
  constructor
  · intro h
    have hx (r) : D.Hits r ∧ D.price true r ≤ k+w ∧ D.price false r + k ≤ D.n := by
      obtain ⟨v,e,q⟩ := h r
      have := price_le true e
      have := price_le false e
      have := t.cost_sum v
      exact ⟨⟨v,e⟩,by omega,by omega⟩
    refine ⟨fun r => (hx r).1,(threshold_le_iff ..).mpr (fun r => (hx r).2.1),?_⟩
    have ht : D.threshold false ≤ D.n-k := (threshold_le_iff ..).mpr fun r => by
      have := hx r
      omega
    have := hx (.inl true)
    omega
  rintro ⟨h,i,j⟩ r
  have x := (D.threshold_le_iff true _).mp i r
  have y := (D.threshold_le_iff false _).mp (le_refl _) r
  obtain ⟨v,e,q⟩ := (h r).minimizer true
  have := t.cost_sum v
  have := price_le false e
  obtain ⟨u,eu,k'⟩ := (fiber_iff t r (max k (D.price true r))).mpr ⟨h r,by omega,by omega⟩
  exact ⟨u,eu,by omega,by omega⟩

/-- Two full bands far apart cost extra outside variables. -/
theorem spread (t : Formula D) {j k w : ℕ} (hj : D.Covers j w) (hk : D.Covers k w) :
    5*D.c + 2*k ≤ 3*D.n + 2*w + 2*j := by
  obtain ⟨h,x,_⟩ := (band_iff t j w).mp hj
  have y := ((band_iff t k w).mp hk).2.2
  rcases Nat.eq_zero_or_pos D.c with e|e
  · omega
  have := (balance t (fun i => h _) e).bound false (h _)
  have f : D.U false ≤ D.threshold false + D.threshold true :=
    Nat.add_le_add (le_max_left ..) (le_max_left ..)
  omega

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
