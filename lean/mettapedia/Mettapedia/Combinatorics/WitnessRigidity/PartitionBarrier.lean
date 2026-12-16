import Mettapedia.Combinatorics.WitnessRigidity.BoxPartitions
import Mettapedia.Combinatorics.WitnessRigidity.FiberHistory
import Mettapedia.Combinatorics.WitnessRigidity.SharpExpansion

/-!
# No bound on disjoint partitions at surplus two

Two crossing cylinders about a single point have volume
2^(n+1)−1 when each group has n bits. The two-box cover and
three-term linear expansion remain small while a disjoint
partition needs n+1 pieces.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {D E : Diagram} {P Q : D.Out → Prop} {R : E.Out → Prop}
  {a : Bool} {i j k : ℕ} {I : Type} [Fintype I]

def crossPoint (D : Diagram) (x : D.Out) (v : (node false D D).Out) :=
  v.1 = x ∨ v.2 = x

theorem crossPoint_tiles (t : Formula D) (x : D.Out) :
    (node false D D).Tiles (D.crossPoint x) (D.n+1) := by
  have p := Basic.tiles (D := D) ⟨0,.point x⟩
  have a := (puncture t x).prod p false
  have b := p.prod (Basic.tiles ⟨_,.free t⟩) false
  rw [mul_one] at a b
  apply (a.union b (fun _ i j => i.1 j.1)).congr
  intro v
  change (v.1 ≠ x ∧ v.2 = x ∨ v.1 = x ∧ True) ↔ (v.1 = x ∨ v.2 = x)
  tauto

theorem crossPoint_volume (t : Formula D) (x : D.Out) :
    (node false D D).volume (D.crossPoint x) + 1 = 2^(D.n+1) := by
  classical
  rw [volume_sum]
  change (∑ v : D.Out × D.Out, flag ℕ (v.1 = x ∨ v.2 = x)) + 1 = _
  rw [Fintype.sum_prod_type]
  have e (v : D.Out) :
      (∑ w, flag ℕ (v = x ∨ w = x)) = (if v = x then 2^D.n - 1 else 0) + 1 := by
    by_cases h : v = x
    · simp [flag,h,env_card t,Nat.sub_add_cancel (Nat.two_pow_pos D.n)]
    simp [flag,h]
  simp only [e,sum_add_distrib]
  simp [env_card t,pow_succ]
  have := Nat.two_pow_pos D.n
  omega

theorem singleton_zero (k : ℕ) :
    ∃ (D : Diagram) (x : D.Out), Formula D ∧ D.Full ∧ D.c = k ∧ D.n = k+1 ∧
      ∀ w, D.cut w = .inl false ↔ w = x := by
  obtain ⟨S,h⟩ := raw_history 0 k
  obtain ⟨D,t,n,i,g,_⟩ := h.realize
  have c : D.c = k := by simpa [raw] using i
  have p := g.fixed false
  have r : D.volume (D.cell (.inl false)) = 1 := p.volume_eq
  classical
  rw [volume_card,Fintype.card_eq_one_iff] at r
  obtain ⟨x,e⟩ := r
  refine ⟨D,x.val,t,g.full,c,by omega,fun w => ⟨?_,?_⟩⟩
  · intro l
    exact congrArg Subtype.val (e ⟨w,l⟩)
  rintro rfl
  exact x.property

/-- At fixed surplus two, a fiber can need arbitrarily many
pieces in a disjoint partition. This example attains the exact
number given by its binary digit count. -/
theorem partition_barrier (k : ℕ) :
    ∃ D, Formula D ∧ D.c = 2*k ∧ D.n = 2*k+2 ∧ D.count univ = 2^(2*k)+1 ∧
      (∀ m, D.Tiles (D.cell (.inl false)) m ↔ k+2 ≤ m) ∧
      D.Cover (D.cell (.inl false)) 2 ∧
      D.Expansion ℤ (fun w => flag ℤ (D.cell (.inl false) w)) 3 := by
  obtain ⟨D,x,t,h,d,e,u⟩ := singleton_zero k
  have q := Formula.node false t t
  have g : (node false D D).Full := h.join ⟨h.active,h.forced _⟩
  have c : (node false D D).c = 2*k := by change D.c+D.c = _; omega
  have n : (node false D D).n = 2*k+2 := by change D.n+D.n = _; omega
  have r : (node false D D).cell (.inl false) = D.crossPoint x := by
    funext w
    exact propext (absorb_iff.trans (or_congr (u w.1) (u w.2)))
  have v := g.surplus q ℤ (.inl false)
  rw [show (node false D D).n - (node false D D).c = 2 by omega] at v
  refine ⟨_,q,c,n,by rw [← c]; exact (full_iff q).mpr g,?_,v.cover,v.linear⟩
  intro m
  rw [r,← show D.n+1 = k+2 by omega]
  exact ⟨fun z => z.lower (crossPoint_volume t x),(crossPoint_tiles t x).weaken⟩

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
