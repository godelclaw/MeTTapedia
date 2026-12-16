import Mettapedia.Combinatorics.WitnessRigidity.RectangularTests

/-!
# Disjoint decompositions and the binary digits of the volume

Disjointness means the indicator is a sum of unweighted
indicators over the naturals. Each piece contributes a single
power of two to the volume.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {D E : Diagram} {P Q : D.Out → Prop} {R : E.Out → Prop}
  {a : Bool} {i j k : ℕ} {I : Type} [Fintype I]

def Tiles (D : Diagram) (P : D.Out → Prop) (n : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (S : I → D.Out → Prop), Fintype.card I ≤ n ∧
    (∀ i, D.Basic (S i)) ∧ ∀ w, flag ℕ (P w) = ∑ i, flag ℕ (S i w)

theorem volume_sum (D : Diagram) (P : D.Out → Prop) :
    D.volume P = ∑ w, flag ℕ (P w) := by
  classical
  rw [volume_card,Fintype.card_subtype]
  simp [flag]

theorem Tiles.volume (h : D.Tiles P k) :
    ∃ (I : Type) (_ : Fintype I) (d : I → ℕ), Fintype.card I ≤ k ∧ D.volume P = ∑ i, 2^(d i) := by
  obtain ⟨I,t,S,c,h,e⟩ := h
  choose d f using h
  refine ⟨I,t,d,c,?_⟩
  rw [volume_sum]
  simp_rw [e]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (volume_sum _ _).symm.trans (f i).volume_eq

/-- Pair off all the units except one, replace each pair by one
unit and halve every other summand. -/
theorem dyadic_lower (k : ℕ) (d : I → ℕ) (e : (∑ i, 2^(d i)) + 1 = (2:ℕ)^k) :
    k ≤ Fintype.card I := by
  classical
  induction k generalizing I with
  | zero => omega
  | succ k ih =>
    let Z := {i : I // d i = 0}
    let N := {i : I // ¬d i = 0}
    let z := Fintype.card Z
    let J := N ⊕ Fin (z/2)
    let g (x : N) := d x.val - 1
    have r : z + Fintype.card N = Fintype.card I := by
      have := Fintype.sum_subtype_add_sum_subtype (fun x => d x = 0) (fun _ => (1:ℕ))
      simpa [z,Z,N] using this
    have u : (∑ x : Z, 2^(d x.val)) = z := by
      have l (x : Z) : d x.val = 0 := x.property
      simp [l,z]
    have v : (∑ x : N, 2^(d x.val)) = (∑ x : N, 2^(g x)) * 2 := by
      rw [sum_mul]
      apply sum_congr rfl
      intro x _
      rw [← pow_succ, show g x + 1 = d x.val from Nat.sub_add_cancel (Nat.pos_of_ne_zero x.property)]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun x => d x = 0),u,v,pow_succ] at e
    let f : J → ℕ := Sum.elim g (fun _ => 0)
    have b : (∑ x : J, 2^(f x)) + 1 = (2:ℕ)^k := by
      unfold J f
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl,Sum.elim_inr,pow_zero,sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one]
      omega
    have p := ih f b
    unfold J at p
    rw [Fintype.card_sum,Fintype.card_fin] at p
    omega

theorem Tiles.lower (h : D.Tiles P i) (e : D.volume P + 1 = 2^k) : k ≤ i := by
  obtain ⟨J,t,d,c,r⟩ := h.volume
  rw [r] at e
  exact (dyadic_lower k d e).trans c

theorem Tiles.congr (h : D.Tiles P i) (e : ∀ w, P w ↔ Q w) : D.Tiles Q i := by
  rwa [← funext fun w => propext (e w)]

theorem Tiles.weaken (h : D.Tiles P i) (e : i ≤ j) : D.Tiles P j := by
  obtain ⟨I,t,S,c,p,g⟩ := h
  exact ⟨I,t,S,c.trans e,p,g⟩

theorem Basic.tiles (h : D.Basic P) : D.Tiles P 1 :=
  ⟨Unit,inferInstance,fun _ => P,by simp,fun _ => h,by simp⟩

theorem Tiles.union (x : D.Tiles P i) (y : D.Tiles Q j) (e : ∀ w, P w → ¬Q w) :
    D.Tiles (fun w => P w ∨ Q w) (i+j) := by
  obtain ⟨I,t,S,k,r,u⟩ := x
  obtain ⟨J,v,T,l,s,z⟩ := y
  refine ⟨I ⊕ J,inferInstance,Sum.elim S T,?_,?_,?_⟩
  · rw [Fintype.card_sum]; omega
  · rintro (a|b)
    · exact r a
    exact s b
  intro w
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,← u,← z]
  by_cases a : P w
  · simp [flag,a,e w a]
  by_cases b : Q w <;> simp [flag,a,b]

theorem Tiles.prod (x : D.Tiles P i) (y : E.Tiles R j) (a : Bool) :
    (node a D E).Tiles (fun w => P w.1 ∧ R w.2) (i*j) := by
  obtain ⟨I,t,S,k,r,u⟩ := x
  obtain ⟨J,v,T,l,s,z⟩ := y
  refine ⟨I × J,inferInstance,fun b w => S b.1 w.1 ∧ T b.2 w.2,
    by rw [Fintype.card_prod]; exact Nat.mul_le_mul k l,fun b => (r b.1).prod (s b.2) a,?_⟩
  rintro ⟨w,x⟩
  have f (p q : Prop) : flag ℕ (p ∧ q) = flag ℕ p * flag ℕ q := by
    by_cases hp : p <;> by_cases hq : q <;> simp [flag,hp,hq]
  simp only [f,u,z,Fintype.sum_prod_type,sum_mul,mul_sum]
  rw [sum_comm]

/-- Partition the complement of a point by first difference. -/
theorem puncture (t : Formula D) (u : D.Out) : D.Tiles (fun x => x ≠ u) D.n := by
  induction t with
  | inner s =>
    refine ⟨Empty,inferInstance,fun _ _ => True,by simp [inner],fun i => (nomatch i),?_⟩
    intro w
    have e : w = u := by change Unit at u w; rfl
    simp [e,flag]
  | outer s =>
    change Bool at u
    apply (Basic.tiles (P := fun x => x = !u) (D := outer s) ⟨0,.point _⟩).congr
    intro w
    change Bool at w
    change w = !u ↔ w ≠ u
    cases w <;> cases u <;> decide
  | @node a D E t v ih ik =>
    obtain ⟨x,y⟩ := u
    have l := (ih x).prod (Basic.tiles ⟨_,.free v⟩) a
    have r := (Basic.tiles (D := D) ⟨_,.point x⟩).prod (ik y) a
    rw [mul_one] at l
    rw [one_mul] at r
    apply (l.union r (fun _ i j => i.1 j.1)).congr
    rintro ⟨b,c⟩
    change (b ≠ x ∧ True ∨ b = x ∧ c ≠ y) ↔ (b,c) ≠ (x,y)
    rw [Ne,Ne,Ne,Prod.mk.injEq]
    tauto

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
