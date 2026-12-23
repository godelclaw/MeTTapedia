import Mettapedia.Combinatorics.WitnessRigidity.PencilVolume

/-!
# A product estimate from repeated collisions with the same sum
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Pencil
open scoped Classical
open Finset Module
variable {I S V Y : Type*} [Fintype I] [DecidableEq I] [Fintype S] [Fintype V] [AddCommGroup V]

abbrev Source (I S V : Type*) := (I → S) × (I → V)

def tag (p : Source I S V × Source I S V) : (I → V) × (I → S × S) :=
  (p.1.2 + p.2.2,fun i => (p.1.1 i,p.2.1 i))

omit [Fintype I] [DecidableEq I] [Fintype S] [Fintype V] in
theorem recover (p q : Source I S V × Source I S V)
    (e : tag p = tag q) (g : p.1.2 = q.1.2) : p = q := by
  obtain ⟨a,b⟩ := Prod.mk.inj e
  have z : p.1.2 + p.2.2 = q.1.2 + q.2.2 := a
  rw [g] at z
  exact Prod.ext (Prod.ext (funext fun i => (Prod.mk.inj (congrFun b i)).1) g)
    (Prod.ext (funext fun i => (Prod.mk.inj (congrFun b i)).2) (add_left_cancel z))

def Tally (f : Source I S V → Y) (R : (I → V) → (I → V) → I → Finset (S × S)) :=
  ∀ s t y z u w, f (s,y) = f (t,z) → f (s,u) = f (t,w) → y + z = u + w →
    ∀ i, (s i,t i) ∈ R (y+z) (y-u) i

variable {f : Source I S V → Y} {R : (I → V) → (I → V) → I → Finset (S × S)}

theorem Tally.energy (h : Tally f R) :
    #((univ ×ˢ univ).filter fun p => f p.1 = f p.2) ≤ ∑ y, ∑ d, #(box (R y d)) := by
  let A (p : (I → V) × (I → S × S)) := univ.filter (fun d => p.2 ∈ box (R p.1 d))
  have g : ∑ p, #(A p) = ∑ y, ∑ d, #(box (R y d)) := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro y _
    simp only [A,card_filter]
    rw [sum_comm]
    simp
  rw [← g]
  apply compare _ tag (fun p => p.1.2) A
  · exact fun a _ b _ z u => recover a b z u
  rintro ⟨⟨s,y⟩,⟨t,z⟩⟩ m ⟨⟨s',u⟩,⟨t',w⟩⟩ n e
  obtain ⟨l,r⟩ := Prod.mk.inj e
  have a : s = s' := funext fun i => (Prod.mk.inj (congrFun r i)).1
  have b : t = t' := funext fun i => (Prod.mk.inj (congrFun r i)).2
  subst s' t'
  exact mem_filter.mpr ⟨mem_univ _,inside
    (h s t y z u w (mem_filter.mp m).2 (mem_filter.mp n).2 l)⟩

theorem Tally.bound (h : Tally f R) (cost : I → V → V → ℕ)
    (small : ∀ y d i, #(R y d i) ≤ cost i (y i) (d i)) :
    ((Fintype.card S * Fintype.card V) ^ Fintype.card I)^2 ≤
      #(univ.image f) * ∏ i, ∑ y, ∑ d, cost i y d := by
  have g : ∑ y, ∑ d, #(box (R y d)) ≤ ∏ i, ∑ y, ∑ d, cost i y d := by
    rw [Fintype.prod_sum (fun i y => ∑ d, cost i y d)]
    exact sum_le_sum fun y _ => limits (R y) (fun i => cost i (y i)) (small y)
  have e := (Orbit.collision univ f).trans (Nat.mul_le_mul_left _ (h.energy.trans g))
  simpa only [Source,card_univ,Fintype.card_prod,Fintype.card_fun,mul_pow,pow_two] using e

end Mettapedia.Combinatorics.WitnessRigidity.Pencil
