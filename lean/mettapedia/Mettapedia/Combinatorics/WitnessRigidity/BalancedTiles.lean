import Mettapedia.Combinatorics.WitnessRigidity.BoxProbes

/-!
# Saturated partitions and their certificates

A partition of a region is certified by an allowed set of
integer translations. When each translation has value one, the
probe reads out the number of pieces.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {K : Type*} [Field K]
  {m n s : ℕ} {u : ℤ → K} {i j : ℤ}
variable {D E : Diagram} {P Q : D.Out → Prop} {R : E.Out → Prop} {a : Bool}
variable {p : Probe D} {q : Probe E} {t : Probe D}

variable {f g l : ℤ → Prop}

def Probe.Tiling (p : Probe D) (K : Type*) [Field K] (m : ℕ)
    (P : D.Out → Prop) (f : ℤ → Prop) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (S : I → D.Out → Prop),
    (∀ i, D.Basic (S i)) ∧ (∀ w, flag ℕ (P w) = ∑ i, flag ℕ (S i w)) ∧
    ∀ i, ∃ k, f k ∧ p.Translates K m (S i) k

abbrev Probe.Single (p : Probe D) (K : Type*) [Field K]
    (m : ℕ) (P : D.Out → Prop) (i : ℤ) := p.Tiling K m P (· = i)

theorem Probe.Tiling.mono (h : p.Tiling K m P f) (e : ∀ i, f i → g i) :
    p.Tiling K m P g := by
  obtain ⟨I,w,S,a,b,c⟩ := h
  refine ⟨I,w,S,a,b,fun i => ?_⟩
  obtain ⟨k,d,r⟩ := c i
  exact ⟨k,e k d,r⟩

theorem Probe.Tiling.congr (h : p.Tiling K m P f) (e : ∀ w, P w ↔ Q w) :
    p.Tiling K m Q f := by rwa [← funext fun w => propext (e w)]

theorem Probe.Tiling.empty (p : Probe D) : p.Tiling K m (fun _ => False) f :=
  ⟨Empty,inferInstance,fun _ _ => False,fun j => (nomatch j),by simp [flag],fun j => (nomatch j)⟩

theorem Probe.Translates.single (h : p.Translates K m P i) (e : D.Basic P) :
    p.Single K m P i :=
  ⟨Unit,inferInstance,fun _ => P,fun _ => e,by simp,fun _ => ⟨i,rfl,h⟩⟩

theorem Probe.Tiling.join (h : p.Tiling K m P f) (g : p.Tiling K m Q f)
    (ne : ∀ w, P w → ¬Q w) : p.Tiling K m (fun w => P w ∨ Q w) f := by
  obtain ⟨I,u,S,a,b,c⟩ := h
  obtain ⟨J,v,T,d,e,r⟩ := g
  refine ⟨I ⊕ J,inferInstance,Sum.elim S T,?_,?_,?_⟩
  · rintro (i|j)
    · exact a i
    exact d j
  · intro w
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,← b,← e]
    by_cases q : P w
    · simp [flag,q,ne w q]
    by_cases z : Q w <;> simp [flag,q,z]
  rintro (i|j)
  · exact c i
  exact r j

theorem Probe.Tiling.prod (h : p.Tiling K m P f) (v : q.Tiling K m R g)
    (a : Bool) (e : ∀ i j, f i → g j → l (i+j)) :
    (p.prod q a).Tiling K m (fun w => P w.1 ∧ R w.2) l := by
  obtain ⟨I,u,S,c,b,d⟩ := h
  obtain ⟨J,w,T,r,s,t⟩ := v
  refine ⟨I × J,inferInstance,fun x y => S x.1 y.1 ∧ T x.2 y.2,
    fun x => (c x.1).prod (r x.2) a,?_,?_⟩
  · rintro ⟨x,y⟩
    have u (A B : Prop) : flag ℕ (A ∧ B) = flag ℕ A * flag ℕ B := by
      by_cases i : A <;> by_cases j : B <;> simp [flag,i,j]
    simp only [u,b,s,Fintype.sum_prod_type,sum_mul,mul_sum]
    rw [sum_comm]
  rintro ⟨x,y⟩
  obtain ⟨i,h,z⟩ := d x
  obtain ⟨j,g,k⟩ := t y
  exact ⟨_,e i j h g,z.prod k a⟩

theorem Probe.Single.prod (h : p.Single K m P i) (v : q.Single K m R j) (a : Bool) :
    (p.prod q a).Single K m (fun w => P w.1 ∧ R w.2) (i+j) :=
  Tiling.prod h v a (by rintro _ _ rfl rfl; rfl)

theorem flag_cast (K : Type*) [Field K] (A : Prop) :
    ((flag ℕ A : ℕ) : K) = flag K A := by by_cases h : A <;> simp [flag,h]

theorem Probe.score_linear {I : Type} [Fintype I]
    (p : Probe D) (S : I → D.Out → Prop) (c : I → K)
    (h : ∀ w, flag K (P w) = ∑ i, c i * flag K (S i w)) (u : ℤ → K) (j : ℤ) :
    p.score P u j = ∑ i, c i * p.score (S i) u j := by
  simp only [score,h,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem Probe.Tiling.saturated (h : p.Tiling K m P f) (r : Recurs m u)
    (e : ∀ i, f i → u (j+i) = 1) :
    ∃ n : ℕ, D.Tiles P n ∧ p.score P u j = n := by
  obtain ⟨I,w,S,a,b,c⟩ := h
  have z (x) : flag K (P x) = ∑ i, (1:K)*flag K (S i x) := by
    simpa [flag_cast] using congrArg (Nat.cast : ℕ → K) (b x)
  refine ⟨Fintype.card I,⟨I,w,S,le_rfl,a,b⟩,?_⟩
  have g (i) : p.score (S i) u j = 1 := by
    obtain ⟨k,f,v⟩ := c i
    exact (v u r j).trans (e k f)
  rw [score_linear p _ _ z]
  simp [g]

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
