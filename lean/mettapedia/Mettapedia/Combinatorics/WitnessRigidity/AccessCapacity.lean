import Mettapedia.Combinatorics.WitnessRigidity.AccessExtensions

/-!
# Counting shared transcripts and independent extensions

The same transcript must work for every query block. Count it once.
Beyond the original promise, use a separate label for each block.
Compatibility of several labels per block reduces the available
capacity. A weighted version allows weights on entire label tuples.
-/

open Finset Mettapedia.Algebra.QuantaleWeakness
namespace Mettapedia.Combinatorics.WitnessRigidity.Access

variable {X I C H Y J K : Type*} [Field K] {V : Set (X → K)}
  {target : I → X → Y} {c : X → C} {read : I → C → H → Y}
  {S : Set X} {n a b w : ℕ}

def Separates (target : I → X → Y) : Prop :=
  ∀ x y, (∀ i, target i x = target i y) → x = y

def Covers (T : J → Finset I) : Prop := ∀ i, ∃ j, i ∈ T j

variable [Fintype H] [DecidableEq Y] [Fintype J] [DecidableEq J] {T : J → Finset I}

def packets (target : I → X → Y) (c : X → C) (read : I → C → H → Y)
    (T : J → Finset I) (x : X) :=
  Fintype.piFinset fun j => choices target c read (T j) x

theorem packets_count (x : X) :
    #(packets target c read T x) = ∏ j, bennettWeakness (choices target c read (T j) x) :=
  Fintype.card_piFinset _

theorem unique (sep : Separates target) (cover : Covers T) {x y : X} {u : J → H}
    (eq : c x = c y) (l : u ∈ packets target c read T x) (r : u ∈ packets target c read T y) :
    x = y := by
  apply sep
  intro i
  obtain ⟨j,hj⟩ := cover i
  have one := (mem_filter.mp (Fintype.mem_piFinset.mp l j)).2 i hj
  have two := (mem_filter.mp (Fintype.mem_piFinset.mp r j)).2 i hj
  rw [← one,← two,eq]

variable [Fintype X] [DecidableEq C]

theorem mass {R : Type*} [AddCommMonoid R] [Preorder R] [AddLeftMono R]
    (weight : C × (J → H) → R) (pos : ∀ a, 0 ≤ weight a)
    (sep : Separates target) (cover : Covers T) :
    ∑ x, ∑ u ∈ packets target c read T x, weight (c x,u) ≤
      ∑ a ∈ (univ.image c) ×ˢ univ, weight a := by
  classical
  rw [sum_sigma']
  refine sum_le_sum_of_injOn (fun p => (c p.1,p.2)) ?_ ?_ (fun _ _ => le_rfl) (fun a _ _ => pos a)
  · rintro ⟨x,u⟩ hx ⟨y,v⟩ hy e
    obtain ⟨he,hv⟩ := Prod.mk.inj e
    change u = v at hv
    subst v
    have same := unique sep cover (show c x = c y from he)
      (mem_sigma.mp hx).2 (mem_sigma.mp hy).2
    subst y
    rfl
  · intro a ha
    obtain ⟨p,_,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _),mem_univ _⟩

theorem capacity (sep : Separates target) (cover : Covers T)
    (many : ∀ x j, w ≤ bennettWeakness (choices target c read (T j) x)) :
    Fintype.card X * w ^ Fintype.card J ≤
      #(univ.image c) * (Fintype.card H) ^ Fintype.card J := by
  have a := mass (c := c) (read := read) (fun _ => (1:ℕ)) (fun _ => Nat.zero_le _) sep cover
  simp only [sum_const,nsmul_eq_mul,mul_one,card_product,card_univ,Fintype.card_fun,
    packets_count] at a
  refine le_trans ?_ a
  conv_lhs => rw [← card_univ,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun x _ => ?_
  simpa using (prod_le_prod' (s := univ) (f := fun _ => w) (fun j _ => many x j))

variable [Fintype I]

theorem Costs.capacity (cost : Costs V target c read a b) (full : Complete V n S)
    (sep : Separates target) (cover : Covers T) (ok : Abundant target c read S w)
    (price : ∀ j, #(T j) * (a+b) ≤ n) :
    Fintype.card X * w ^ Fintype.card J ≤
      #(univ.image c) * (Fintype.card H) ^ Fintype.card J :=
  Access.capacity sep cover (fun x j => cost.weakness full ok _ (price j) x)

theorem Costs.transcript (cost : Costs V target c read a b) (full : Complete V n S)
    (sep : Separates target) (cover : Covers T) (ok : Answered target c read S)
    (price : ∀ j, #(T j) * (a+b) ≤ n) :
    Fintype.card X ≤ #(univ.image c) * (Fintype.card H) ^ Fintype.card J := by
  simpa using cost.capacity full sep cover ok.abundant price

end Mettapedia.Combinatorics.WitnessRigidity.Access
