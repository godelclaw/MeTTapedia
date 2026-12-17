import Mettapedia.Combinatorics.WitnessRigidity.ProductHull

/-!
# Reading valid equations one order above a closure

Allow every equation below the first interesting degree for free.
On independent domains the remaining equations trace out sums of
local signals. Lower bounds on the degree for those signals now
apply to the number of global equations, including equations that
use mixed products.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Observation

variable {J K : Type*} [DecidableEq J] [Field K]
  {X : J → Type*} {V : ∀ j, Set (X j → K)} {P : ∀ j, X j → Prop}
  {f g : (∀ j, X j) → K} {d : ℕ} {a b : ∀ j, X j} {j : J}
variable [Fintype J] {Y : J → Type*} {p : ∀ j, Y j → X j} {W : ∀ j, Set (Y j → K)}
  {u : (∀ j, Y j) → K} {e : ℕ}

/-- Restrictions of equations vanishing on P to a test family p. -/
def traces {X Y : Type*} (V : Set (X → K)) (P : X → Prop) (n : ℕ) (p : Y → X) :
    Set (Y → K) :=
  {u | ∃ f ∈ power V n, (∀ x, P x → f x = 0) ∧ u = fun y => f (p y)}

def assemble (p : ∀ j, Y j → X j) (y : ∀ j, Y j) (j : J) := p j (y j)

/-- Exact description on the product of the test families. -/
theorem traces_product (base : All P b)
    (test : ∀ j y, Hull (V j) (P j) d (p j y)) :
    u ∈ traces (localReads V) (All P) (d+1) (assemble p) ↔
      ∃ q : ∀ j, Y j → K, (∀ j, q j ∈ traces (V j) (P j) (d+1) (p j)) ∧
        ∀ y, u y = ∑ j, q j (y j) := by
  constructor
  · rintro ⟨f,h,z,rfl⟩
    refine ⟨fun j y => restrictAt f j b (p j y),?_,fun y => ?_⟩
    · exact fun j => ⟨_,section_power h j b,fun _ e => z _ (update_all base e),rfl⟩
    exact split_on_hull h z base (a := assemble p y) (fun j => test j _)
  rintro ⟨q,h,e⟩
  choose g good valid read using h
  refine ⟨_,sum univ (fun j x => g j (x j)) (fun j _ => lift_local (good j)),?_,?_⟩
  · exact fun x hx => sum_eq_zero fun j _ => valid j _ (hx j)
  exact funext fun y => (e y).trans (sum_congr rfl fun j _ => congrFun (read j) _)

theorem traces_power (base : All P b) (test : ∀ j y, Hull (V j) (P j) d (p j y))
    (cheap : ∀ j, traces (V j) (P j) (d+1) (p j) ⊆ power (W j) e)
    (h : u ∈ traces (localReads V) (All P) (d+1) (assemble p)) :
    u ∈ power (localReads W) e := by
  obtain ⟨q,c,r⟩ := (traces_product base test).mp h
  rw [funext r]
  exact sum univ _ (fun j _ => lift_local (cheap j (c j)))

variable {A I : Type*} [Fintype I] [∀ j, Fintype (Y j)]
  {t : ∀ j, Y j → K} {k : J → ℕ}

omit [DecidableEq J] [∀ j, Fintype (Y j)] in
theorem tensor_binary (h : ∀ j y, t j y = 0 ∨ t j y = 1) (y : ∀ j, Y j) :
    tensor t y = 0 ∨ tensor t y = 1 := by
  by_cases z : ∃ j, t j (y j) = 0
  · obtain ⟨j,r⟩ := z
    exact Or.inl (prod_eq_zero (mem_univ j) r)
  exact Or.inr (prod_eq_one fun j _ => (h j _).resolve_left (fun e => z ⟨j,e⟩))

theorem equation_lower [Fintype K] (base : All P b)
    (test : ∀ j y, Hull (V j) (P j) d (p j y))
    (cheap : ∀ j, traces (V j) (P j) (d+1) (p j) ⊆ power (W j) e)
    (binary : ∀ j y, t j y = 0 ∨ t j y = 1)
    (hit : ∀ j y, t j y ≠ 0 ↔ P j (p j y))
    (lower : ∀ j, Detects (W j) (t j) (k j))
    (l : A → (∀ j, X j) → K) (q : I → (∀ j, X j) → K)
    (dl : ∀ i, l i ∈ power (localReads V) d)
    (dq : ∀ i, q i ∈ power (localReads V) (d+1))
    (system : ∀ x, All P x ↔ (∀ i, l i x = 0) ∧ ∀ i, q i x = 0) :
    ∑ j, k j ≤ Fintype.card I * ((Fintype.card K-1) * e) := by
  have v (i) : (fun y => q i (assemble p y)) ∈ power (localReads W) e :=
    traces_power base test cheap ⟨q i,dq i,fun x ok => ((system x).mp ok).2 i,rfl⟩
  apply (Detects.tensor_lower lower).finite_field _ v (tensor_binary binary)
  intro y
  have van (i) : l i (assemble p y) = 0 := (hull_product (a := assemble p y)).mpr
    (fun j => test j _) (l i) (dl i) (fun x ok => ((system x).mp ok).1 i)
  have he : tensor t y ≠ 0 ↔ All P (assemble p y) := by
    simp [tensor,prod_ne_zero_iff,All,hit,assemble]
  rw [he,system,and_iff_right van]

end Observation

end Mettapedia.Combinatorics.WitnessRigidity
