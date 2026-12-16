import Mettapedia.Combinatorics.WitnessRigidity.FiberScores

/-!
# Covers and linear expansions by subcubes

Covers can overlap. An expansion is an identity of functions,
so it can be used inside any weighted sum. We work over an
arbitrary commutative ring, including the integers.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {D E : Diagram} {P Q : D.Out → Prop} {R : E.Out → Prop}
  {a : Bool} {i j k l m n : ℕ} {K : Type*} [CommRing K]

def Basic (D : Diagram) (P : D.Out → Prop) : Prop := ∃ i, D.Box P i

def Cover (D : Diagram) (P : D.Out → Prop) (n : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (S : I → D.Out → Prop), Fintype.card I ≤ n ∧
    (∀ i, D.Basic (S i)) ∧ ∀ w, P w ↔ ∃ i, S i w

open scoped Classical in
noncomputable def flag (K : Type*) [Zero K] [One K] (p : Prop) : K := if p then 1 else 0

def Expansion (D : Diagram) (K : Type*) [CommRing K] (f : D.Out → K) (n : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (S : I → D.Out → Prop) (c : I → K), Fintype.card I ≤ n ∧
    (∀ i, D.Basic (S i)) ∧ ∀ w, f w = ∑ i, c i * flag K (S i w)

structure Small (D : Diagram) (K : Type*) [CommRing K] (P : D.Out → Prop) (m n : ℕ) : Prop where
  cover : D.Cover P m
  linear : D.Expansion K (fun w => flag K (P w)) n

variable {f g : D.Out → K} {u : E.Out → K}

theorem Basic.prod (h : D.Basic P) (r : E.Basic R) (a : Bool) :
    (node a D E).Basic (fun w => P w.1 ∧ R w.2) := by
  obtain ⟨_,i⟩ := h
  obtain ⟨_,j⟩ := r
  exact ⟨_,.pair a i j⟩

theorem flag_and (K : Type*) [CommRing K] (p q : Prop) :
    flag K (p ∧ q) = flag K p * flag K q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [flag,hp,hq]

theorem flag_or (K : Type*) [CommRing K] (p q : Prop) :
    flag K (p ∨ q) = flag K p + flag K q - flag K (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [flag,hp,hq]

theorem Cover.weaken (h : D.Cover P i) (e : i ≤ j) : D.Cover P j := by
  obtain ⟨I,t,S,k,r,u⟩ := h
  exact ⟨I,t,S,k.trans e,r,u⟩

theorem Expansion.weaken (h : D.Expansion K f i) (e : i ≤ j) : D.Expansion K f j := by
  obtain ⟨I,t,S,c,k,r,u⟩ := h
  exact ⟨I,t,S,c,k.trans e,r,u⟩

theorem Cover.union (h : D.Cover P i) (g : D.Cover Q j) :
    D.Cover (fun w => P w ∨ Q w) (i+j) := by
  obtain ⟨I,t,S,k,r,u⟩ := h
  obtain ⟨J,v,T,l,s,x⟩ := g
  refine ⟨I ⊕ J,inferInstance,Sum.elim S T,?_,?_,?_⟩
  · rw [Fintype.card_sum]; omega
  · rintro (a|b)
    · exact r a
    exact s b
  intro w
  simp [u,x,Sum.exists]

theorem Cover.prod (h : D.Cover P i) (g : E.Cover R j) (a : Bool) :
    (node a D E).Cover (fun w => P w.1 ∧ R w.2) (i*j) := by
  obtain ⟨I,t,S,k,r,u⟩ := h
  obtain ⟨J,v,T,l,s,x⟩ := g
  refine ⟨I × J,inferInstance,fun b w => S b.1 w.1 ∧ T b.2 w.2,?_,fun b =>
    (r b.1).prod (s b.2) a,?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul k l
  rintro ⟨w,z⟩
  dsimp only
  rw [u,x]
  exact ⟨fun ⟨⟨b,hb⟩,⟨d,hd⟩⟩ => ⟨(b,d),hb,hd⟩,
    fun ⟨b,hb,hd⟩ => ⟨⟨_,hb⟩,⟨_,hd⟩⟩⟩

theorem Expansion.add (h : D.Expansion K f i) (r : D.Expansion K g j) :
    D.Expansion K (fun w => f w + g w) (i+j) := by
  obtain ⟨I,t,S,c,k,l,b⟩ := h
  obtain ⟨J,v,T,d,m,n,e⟩ := r
  refine ⟨I ⊕ J,inferInstance,Sum.elim S T,Sum.elim c d,?_,?_,?_⟩
  · rw [Fintype.card_sum]; omega
  · rintro (x|y)
    · exact l x
    exact n y
  intro w
  dsimp only
  rw [b,e,Fintype.sum_sum_type]
  rfl

theorem Expansion.neg (h : D.Expansion K f i) :
    D.Expansion K (fun w => -f w) i := by
  obtain ⟨I,t,S,c,k,l,b⟩ := h
  exact ⟨I,t,S,fun x => -c x,k,l,fun w => by simp [b w]⟩

theorem Expansion.prod (h : D.Expansion K f i) (r : E.Expansion K u j) (a : Bool) :
    (node a D E).Expansion K (fun w => f w.1 * u w.2) (i*j) := by
  obtain ⟨I,t,S,c,k,l,b⟩ := h
  obtain ⟨J,v,T,d,m,n,e⟩ := r
  refine ⟨I × J,inferInstance,fun x w => S x.1 w.1 ∧ T x.2 w.2,fun x => c x.1 * d x.2,
    ?_,fun x => (l x.1).prod (n x.2) a,?_⟩
  · rw [Fintype.card_prod]; exact Nat.mul_le_mul k m
  rintro ⟨w,z⟩
  dsimp only
  rw [b,e,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [flag_and]
  ring

theorem Expansion.congr (h : D.Expansion K f i) (e : ∀ w, f w = g w) :
    D.Expansion K g i := by rwa [← funext e]

theorem Small.congr (h : D.Small K P i j) (e : ∀ w, P w ↔ Q w) : D.Small K Q i j := by
  rwa [← funext fun w => propext (e w)]

theorem Small.weaken (h : D.Small K P i j) (u : i ≤ m) (v : j ≤ n) : D.Small K P m n :=
  ⟨h.cover.weaken u,h.linear.weaken v⟩

theorem Basic.small (h : D.Basic P) (K : Type*) [CommRing K] : D.Small K P 1 1 := by
  have e : Fintype.card Unit ≤ 1 := by simp
  exact ⟨⟨Unit,inferInstance,fun _ => P,e,fun _ => h,by simp⟩,
    ⟨Unit,inferInstance,fun _ => P,fun _ => 1,e,fun _ => h,by simp⟩⟩

theorem free_small (K : Type*) [CommRing K] (t : Formula D) :
    D.Small K (fun _ => True) 1 1 :=
  Basic.small ⟨_,.free t⟩ K

theorem points (K : Type*) [CommRing K] (D : Diagram) (P : D.Out → Prop) :
    D.Small K P (D.volume P) (D.volume P) := by
  classical
  have i : Fintype.card {v // P v} ≤ D.volume P := (volume_card D P).ge
  have b (x : {v // P v}) : D.Basic (fun w => w = x.val) := ⟨_,.point _⟩
  refine ⟨⟨Subtype P,inferInstance,_,i,b,?_⟩,
    ⟨Subtype P,inferInstance,_,fun _ => 1,i,b,?_⟩⟩
  · intro w
    exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩,fun ⟨x,e⟩ => e.symm ▸ x.property⟩
  intro w
  by_cases q : P w
  · rw [sum_eq_single (⟨w,q⟩ : Subtype P)]
    · simp [flag,q]
    · intro v _ e
      have ne : w ≠ v.val := fun h => e (Subtype.ext h.symm)
      simp [flag,ne]
    · simp
  rw [sum_eq_zero]
  · simp [flag,q]
  intro v _
  have ne : w ≠ v.val := fun h => q (h.symm ▸ v.property)
  simp [flag,ne]

theorem Small.prod (x : D.Small K P i j) (y : E.Small K R k l) (a : Bool) :
    (node a D E).Small K (fun w => P w.1 ∧ R w.2) (i*k) (j*l) :=
  ⟨x.cover.prod y.cover a,(x.linear.prod y.linear a).congr fun _ => (flag_and K _ _).symm⟩

theorem Small.disjoint (x : D.Small K P i j) (y : D.Small K Q k l) (e : ∀ w, P w → ¬Q w) :
    D.Small K (fun w => P w ∨ Q w) (i+k) (j+l) := by
  refine ⟨x.cover.union y.cover,(x.linear.add y.linear).congr ?_⟩
  intro w
  have ne : ¬ (P w ∧ Q w) := fun h => e w h.1 h.2
  rw [flag_or]
  simp [flag,ne]

theorem Small.left (x : D.Small K P i j) (t : Formula E) (a : Bool) :
    (node a D E).Small K (fun w => P w.1) i j := by
  simpa only [and_true,mul_one] using x.prod (free_small K t) a

theorem Small.right (x : E.Small K R i j) (t : Formula D) (a : Bool) :
    (node a D E).Small K (fun w => R w.2) i j := by
  simpa only [true_and,one_mul] using (free_small K t).prod x a

theorem Small.cylinders (t : Formula D) (u : Formula E)
    (x : D.Small K P i j) (y : E.Small K R k l) (a : Bool) :
    (node a D E).Small K (fun w => P w.1 ∨ R w.2) (i+k) (j+l+j*l) := by
  have g := x.left u a
  have f := y.right t a
  refine ⟨g.cover.union f.cover,((g.linear.add f.linear).add (x.prod y a).linear.neg).congr ?_⟩
  intro w
  exact (sub_eq_add_neg ..).symm.trans (flag_or K _ _).symm

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
