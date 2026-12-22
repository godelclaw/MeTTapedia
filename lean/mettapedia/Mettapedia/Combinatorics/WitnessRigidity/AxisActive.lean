import Mettapedia.Combinatorics.WitnessRigidity.PeirceProduct
import Mettapedia.Combinatorics.WitnessRigidity.OrbitEnergy

/-!
# An exact collision count by ranks of active directions

For a commutative bilinear product write f(x) = x + x². A direction d
is active when it belongs to the range of multiplication by d. No
associativity is required.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Axis
open Finset Module Peirce
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {P : V →ₗ[K] V →ₗ[K] V} {x y d : V}

theorem difference (h : ∀ a b, P a b = P b a) :
    value P x = value P y ↔ P (x-y) (-(x+y)) = x-y := by
  simp only [value,map_sub,map_neg,map_add,LinearMap.sub_apply,h y x]
  constructor <;> intro t <;> linear_combination (norm := abel) -t

variable [Fintype K] [Fintype V] [NeZero (2 : K)]

def solutions (P : V →ₗ[K] V →ₗ[K] V) (d : V) :=
  univ.filter (fun z => P d z = d)

def cost (P : V →ₗ[K] V →ₗ[K] V) (d : V) :=
  if d ∈ (P d).range then Fintype.card K ^ finrank K (P d).ker else 0

omit [NeZero (2 : K)] in
theorem count (P : V →ₗ[K] V →ₗ[K] V) (d : V) :
    #(solutions P d) = cost P d := by
  unfold cost
  split_ifs with a
  · obtain ⟨z,t⟩ := LinearMap.mem_range.mp a
    rw [← size]
    apply card_bij' (fun y _ => y-z) (fun u _ => u+z)
    · intro y i
      exact mem_points.mpr (LinearMap.mem_ker.mpr
        (by rw [map_sub,t,(mem_filter.mp i).2,sub_self]))
    · intro u i
      exact mem_filter.mpr ⟨mem_univ _,by rw [map_add,t,
        LinearMap.mem_ker.mp (mem_points.mp i),zero_add]⟩
    · exact fun _ _ => sub_add_cancel _ _
    · exact fun _ _ => add_sub_cancel_right _ _
  rw [card_eq_zero]
  exact eq_empty_iff_forall_notMem.mpr (fun z i =>
    a (LinearMap.mem_range.mpr ⟨z,(mem_filter.mp i).2⟩))

def pairs (P : V →ₗ[K] V →ₗ[K] V) :=
  (univ ×ˢ univ).filter (fun p : V × V => value P p.1 = value P p.2)

omit [Fintype K] [Fintype V] in
theorem twice (x : V) : (2:K) • ((2:K)⁻¹ • x) = x := smul_inv_smul₀ two_ne_zero x

theorem exact_count (h : ∀ a b, P a b = P b a) :
    #(pairs P) = ∑ d, cost P d := by
  simp_rw [← count,← card_sigma]
  let g (p : V × V) : Σ _ : V, V := ⟨p.1-p.2,-(p.1+p.2)⟩
  apply card_bij (fun p _ => g p)
  · intro p i
    exact mem_sigma.mpr ⟨mem_univ _,mem_filter.mpr
      ⟨mem_univ _,(difference h).mp (mem_filter.mp i).2⟩⟩
  · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ t
    have a : x-y = u-v := congrArg Sigma.fst t
    have b : x+y = u+v := neg_inj.mp (congrArg (fun z : Σ _ : V, V => z.2) t)
    have r : (2:K) • x = (2:K) • u := by
      rw [two_smul,two_smul]
      linear_combination (norm := abel) a + b
    have s := smul_right_injective V (two_ne_zero : (2:K) ≠ 0) r
    rw [s] at a
    exact Prod.ext s (sub_right_inj.mp a)
  rintro ⟨d,z⟩ i
  have t : P d z = d := (mem_filter.mp (mem_sigma.mp i).2).2
  let y := (2:K)⁻¹ • (-z-d)
  have a : d+y-y = d := add_sub_cancel_right _ _
  have b : -(d+y+y) = z := by
    rw [add_assoc,← two_smul K y,show (2:K) • y = -z-d from twice _]
    abel
  refine ⟨(d+y,y),mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,
    (difference h).mpr ?_⟩,?_⟩
  · change P (d+y-y) (-(d+y+y)) = d+y-y
    rwa [a,b]
  change (⟨d+y-y,-(d+y+y)⟩ : Σ _ : V, V) = _
  rw [a,b]

end Mettapedia.Combinatorics.WitnessRigidity.Axis
