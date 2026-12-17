import Mettapedia.Combinatorics.WitnessRigidity.BoxEquivalence
import Mettapedia.Combinatorics.WitnessRigidity.PairedTiles

/-!
# Exact product law from a second-order recurrence

On the two-dimensional space of solutions the operator
T u(i) = 2 u(i+1) − u(i) satisfies T² = (4m+1) I.
The two possible forms of the certificate are closed under
independent products.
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

def scale (m f e : ℕ) := f * (4*m+1)^(e/2)

def productCost (m f e : ℕ) := scale m f e * (m+1)^(e%2)

def tilt (u : ℤ → K) (j : ℤ) := 2*u (j+1) - u j

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem tilt_twice (h : Recurs m u) (j : ℤ) :
    tilt (tilt u) j = ((4*m+1:ℕ):K) * u j := by
  unfold tilt
  rw [h (j+1),add_sub_cancel_right]
  push_cast
  ring

def Probe.Scalar (p : Probe D) (K : Type*) [Field K] (m : ℕ) (P : D.Out → Prop) (f : ℕ) :=
  p.Single K m P 0 ∧ ∀ u : ℤ → K, Recurs m u → ∀ i, p.score P u i = (f:K) * u i

def Probe.Tilted (p : Probe D) (K : Type*) [Field K] (m : ℕ) (P : D.Out → Prop) (f : ℕ) :=
  (∃ A B C, p.Triple K m P A B C) ∧
  ∀ u : ℤ → K, Recurs m u → ∀ i, p.score P u i = (f:K) * tilt u i

structure Probe.Profile (p : Probe D) (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (m : ℕ) (P : D.Out → Prop) (f e : ℕ) : Prop where
  tree : Formula D
  valid : p.Valid K m
  shape : (e%2 = 0 ∧ p.Scalar K m P (scale m f e)) ∨
    (e%2 = 1 ∧ p.Tilted K m P (scale m f e))

section
omit [LinearOrder K] [IsStrictOrderedRing K]

theorem Probe.Scalar.prod (h : p.Scalar K m P f) (z : q.Scalar K m R g) (a : Bool) :
    (p.prod q a).Scalar K m (fun w => P w.1 ∧ R w.2) (f*g) := by
  refine ⟨h.1.prod z.1 a,fun u t i => ?_⟩
  rw [score_prod,h.2 _ (score_step _ _ t),z.2 u t,Nat.cast_mul,mul_assoc]

theorem Probe.Scalar.left (h : p.Scalar K m P f) (z : q.Tilted K m R g) (a : Bool) :
    (p.prod q a).Tilted K m (fun w => P w.1 ∧ R w.2) (f*g) := by
  obtain ⟨_,_,_,x⟩ := z.1
  refine ⟨x.prodLeft h.1 a,fun u t i => ?_⟩
  rw [score_prod,h.2 _ (score_step _ _ t),z.2 u t,Nat.cast_mul,mul_assoc]

theorem Probe.Tilted.left (h : p.Tilted K m P f) (z : q.Scalar K m R g) (a : Bool) :
    (p.prod q a).Tilted K m (fun w => P w.1 ∧ R w.2) (f*g) := by
  obtain ⟨_,_,_,x⟩ := h.1
  refine ⟨x.prodRight z.1 a,fun u t i => ?_⟩
  rw [score_prod,h.2 _ (score_step _ _ t)]
  simp only [tilt,z.2 u t,Nat.cast_mul]
  ring

theorem Probe.Tilted.prod (h : p.Tilted K m P f) (z : q.Tilted K m R g) (a : Bool) :
    (p.prod q a).Scalar K m (fun w => P w.1 ∧ R w.2) (f*g*(4*m+1)) := by
  obtain ⟨_,_,_,x⟩ := h.1
  obtain ⟨_,_,_,y⟩ := z.1
  refine ⟨x.cross y a,fun u t i => ?_⟩
  rw [score_prod,h.2 _ (score_step _ _ t)]
  have l : tilt (q.score R u) i = (g:K) * tilt (tilt u) i := by
    simp only [tilt,z.2 u t]
    ring
  rw [l,tilt_twice t,Nat.cast_mul,Nat.cast_mul]
  ring

end

theorem scale_prod (m f g : ℕ) (h : e%2 = 0 ∨ r%2 = 0) :
    scale m (f*g) (e+r) = scale m f e * scale m g r := by
  unfold scale
  rw [show (e+r)/2 = e/2+r/2 by omega,pow_add]
  ring

theorem scale_pair (m f g : ℕ) (h : e%2 = 1) (k : r%2 = 1) :
    scale m (f*g) (e+r) = scale m f e * scale m g r * (4*m+1) := by
  unfold scale
  rw [show (e+r)/2 = e/2+r/2+1 by omega,pow_succ,pow_add]
  ring

theorem Probe.Profile.prod (h : p.Profile K m P f e) (z : q.Profile K m R g r) (a : Bool) :
    (p.prod q a).Profile K m (fun w => P w.1 ∧ R w.2) (f*g) (e+r) := by
  refine ⟨.node a h.tree z.tree,h.valid.prod z.valid h.tree z.tree a,?_⟩
  rcases h.shape with ⟨b,x⟩|⟨b,x⟩ <;> rcases z.shape with ⟨d,y⟩|⟨d,y⟩
  · exact .inl ⟨by omega,by rw [scale_prod _ _ _ (.inl b)]; exact x.prod y a⟩
  · exact .inr ⟨by omega,by rw [scale_prod _ _ _ (.inl b)]; exact x.left y a⟩
  · exact .inr ⟨by omega,by rw [scale_prod _ _ _ (.inr d)]; exact x.left y a⟩
  exact .inl ⟨by omega,by rw [scale_pair _ _ _ b d]; exact x.prod y a⟩

theorem Probe.Profile.optimum (h : p.Profile K m P f e) (r : 2 ≤ m) :
    D.Optimum K P (productCost m f e) := by
  rcases h.shape with ⟨b,x⟩|⟨b,x⟩
  · apply h.valid.optimum (j := 0) (dual_bounded r) x.1
    · rintro _ rfl
      exact dual_zero m
    rw [x.2 _ (dual_bounded r).step,dual_zero,mul_one,productCost,b,pow_zero,mul_one]
  obtain ⟨_,_,_,z⟩ := x.1
  apply h.valid.optimum (j := 1) (dual_bounded r) z.join
  · rintro _ (rfl|rfl)
    · exact dual_two m
    exact dual_zero m
  rw [x.2 _ (dual_bounded r).step,tilt,show (1:ℤ)+1 = 2 by rfl,dual_two,dual_one,
    productCost,b,pow_one,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
