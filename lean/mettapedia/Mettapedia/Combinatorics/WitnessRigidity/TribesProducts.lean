import Mettapedia.Combinatorics.WitnessRigidity.ProductProfiles

/-!
# Exact minimum sizes for products of Tribes functions

All factors have the same term width m but may have different
numbers of terms. Each even factor contributes one copy of T.
Every pair of copies of T contributes the scalar 4m+1.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {m n s : ℕ} {u : ℤ → K} {i j : ℤ}
variable {D E : Diagram} {P Q : D.Out → Prop} {R : E.Out → Prop} {a : Bool}
variable {p : Probe D} {q : Probe E} {t : Probe D}
variable {f g e r : ℕ}

def Presented (D : Diagram) (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (m : ℕ) (P : D.Out → Prop) (f e : ℕ) : Prop :=
  ∃ (E : Diagram) (R : E.Out → Prop) (p : Probe E), D.Recode P E R ∧ p.Profile K m R f e

theorem Presented.prod (h : D.Presented K m P f e) (l : E.Presented K m R g r) (a : Bool) :
    (node a D E).Presented K m (fun w => P w.1 ∧ R w.2) (f*g) (e+r) := by
  obtain ⟨_,_,_,x,y⟩ := h
  obtain ⟨_,_,_,z,w⟩ := l
  exact ⟨_,_,_,x.prod z a a And,y.prod w a⟩

theorem Presented.optimum (h : D.Presented K m P f e) (r : 2 ≤ m) :
    D.Optimum K P (productCost m f e) := by
  obtain ⟨_,_,_,x,y⟩ := h
  exact x.optimum (y.optimum r)

theorem Tribes.scalar (h : D.Tribes m P (2*s+1)) (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : D.Presented K m P (oddCost m s) 0 := by
  obtain ⟨p,h,c⟩ := h.probe K
  refine ⟨D,P,p,.refl h.tree P,h.tree,h.valid,.inl ⟨rfl,c.odd,?_⟩⟩
  intro u e i
  rw [h.score_eq e,e.odd]
  simp [scale]

theorem Tribes.tilted (h : D.Tribes m P (2*s+2)) (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : D.Presented K m P (fib m (2*s+2)) 1 := by
  obtain ⟨E,W,R,S,a,l,r,v⟩ := h.split (by omega)
  change E.Tribes m R (2*s+1) at l
  obtain ⟨p,h,c⟩ := l.probe K
  obtain ⟨q,g⟩ := r.unit rfl K
  obtain ⟨A,B,z⟩ := c
  rw [show (2*s+1)%2 = 1 by omega,Nat.cast_one,sub_self] at z
  have b := h.append g.base a
  refine ⟨_,_,_,v,b.tree,b.valid,.inr ⟨rfl,z.splitOff g a,?_⟩⟩
  intro u e i
  rw [b.score_eq e,e.even]
  simp [scale,tilt]

/-- Joint success on disjoint families. The first index accumulates
the scalar coefficients. The second counts even factors. -/
inductive Joint (m : ℕ) : (D : Diagram) → (D.Out → Prop) → ℕ → ℕ → Prop
  | odd {D : Diagram} {P : D.Out → Prop} {s : ℕ} (h : D.Tribes m P (2*s+1)) :
      Joint m D P (oddCost m s) 0
  | even {D : Diagram} {P : D.Out → Prop} {s : ℕ} (h : D.Tribes m P (2*s+2)) :
      Joint m D P (fib m (2*s+2)) 1
  | both {D E : Diagram} {P : D.Out → Prop} {R : E.Out → Prop} {f g e r : ℕ}
      (a : Bool) (x : Joint m D P f e) (y : Joint m E R g r) :
      Joint m (node a D E) (fun w => P w.1 ∧ R w.2) (f*g) (e+r)

theorem Joint.congr (h : D.Joint m P f e) (v : ∀ w, P w ↔ Q w) :
    D.Joint m Q f e := by rwa [← funext fun w => propext (v w)]

theorem Joint.presented (h : D.Joint m P f e) (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : D.Presented K m P f e := by
  induction h with
  | odd t => exact t.scalar K
  | even t => exact t.tilted K
  | both a _ _ l r => exact l.prod r a

theorem Joint.optimum (h : D.Joint m P f e) (r : 2 ≤ m)
    (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    D.Optimum K P (productCost m f e) :=
  (h.presented K).optimum r

theorem Joint.queries (h : D.Joint m P f e) (r : 2 ≤ m) {x y : K} (ne : x ≠ y) :
    D.PositiveQueries x y P n ↔ productCost m f e ≤ n := by
  obtain ⟨_,_,_,t,_⟩ := h.presented K
  exact (h.optimum r K).queries t.left ne

theorem Joint.tiles_iff (h : D.Joint m P f e) (r : 2 ≤ m) :
    D.Tiles P n ↔ productCost m f e ≤ n := (h.optimum r ℚ).partition

theorem Tribes.two (h : D.Tribes m P 2) : D.Joint m P 1 1 := by
  simpa [fib] using Joint.even (s := 0) h

theorem productCost_one (m : ℕ) : productCost m 1 1 = m+1 := by
  simp [productCost,scale]

theorem productCost_two (m : ℕ) : productCost m 1 2 = 4*m+1 := by
  simp [productCost,scale]

theorem two_pairs (h : D.Tribes m P 2) (g : E.Tribes m R 2) (r : 2 ≤ m)
    (a : Bool) (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    D.Optimum K P (m+1) ∧ E.Optimum K R (m+1) ∧
      (node a D E).Optimum K (fun w => P w.1 ∧ R w.2) (4*m+1) := by
  rw [← productCost_one,← productCost_two]
  exact ⟨h.two.optimum r K,g.two.optimum r K,(h.two.both a g.two).optimum r K⟩

theorem paired_cost (m k : ℕ) : productCost m 1 (2*k) = (4*m+1)^k := by
  simp [productCost,scale]

theorem gain (m k : ℕ) (u : 15 ≤ m) : 4^k * productCost m 1 (2*k) ≤ (m+1)^(2*k) := by
  rw [paired_cost,← mul_pow,pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) k

/-- An arbitrary number of independent two-term factors as a
single fiber in a full family of residual functions. -/
theorem joint_fiber (m e : ℕ) (r : 2 ≤ m) (v : 0 < e) :
    ∃ D, Formula D ∧ D.n = e*(2*m) ∧ D.c = e*(2*(m-1)) ∧ D.count univ = 2^D.c+1 ∧
      D.Joint m (D.cell (.inl false)) 1 e := by
  obtain ⟨D,t,d,c,w,h⟩ := tribes_fiber m 2 r (by decide)
  have f := (full_iff t).mp w
  suffices g : ∃ E, Formula E ∧ E.n = e*(2*m) ∧ E.c = e*(2*(m-1)) ∧ E.Full ∧
      E.Joint m (E.cell (.inl false)) 1 e by
    obtain ⟨E,z,l,i,k,b⟩ := g
    exact ⟨E,z,l,i,(full_iff z).mpr k,b⟩
  induction e, v using Nat.le_induction with
  | base => exact ⟨D,t,by simpa using d,by simpa using c,f,h.two⟩
  | succ e _ ih =>
    obtain ⟨E,z,l,i,k,b⟩ := ih
    refine ⟨_,.node true z t,?_,?_,k.join ⟨f.active,f.forced _⟩,
      (b.both true h.two).congr (fun w => ?_)⟩
    · change E.n+D.n = _
      rw [l,d,add_mul,one_mul]
    · change E.c+D.c = _
      rw [i,c,add_mul,one_mul]
    exact (neutral_iff (a := true)).symm

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
