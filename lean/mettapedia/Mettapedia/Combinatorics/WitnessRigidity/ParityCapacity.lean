import Mettapedia.Combinatorics.WitnessRigidity.ParityFourier

/-!
# A capacity bound for independent parity blocks

For a block of length l one can charge any selection of at most
l-2 positions. Packing this capacity outside every subspace
controls every atom of the joint linear image.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

variable {V B : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
  [Fintype B] {J : B → Type*} [∀ b, Fintype (J b)]

def permitted (J : B → Type*) [∀ b, Fintype (J b)] (S : Finset (Sigma J)) : Prop :=
  ∃ A : ∀ b, Finset (J b), S = univ.sigma A ∧ ∀ b, #(A b) ≤ quota (Fintype.card (J b))

open scoped Classical in
noncomputable def capacity (a : (b : B) → J b → V) (W : Submodule F V) :=
  ∑ b, min (quota (Fintype.card (J b))) #{i | a b i ∉ W}

variable {t : ℕ} {a : (b : B) → J b → V}

omit [Module.Finite F V] in
theorem capacity_dense (bound : ∀ W : Submodule F V,
    t * (finrank F V - finrank F W) ≤ capacity a W) :
    Dense F (Sigma.uncurry a) (permitted J) t := by
  classical
  refine ⟨⟨fun _ => ∅,by ext; simp,by simp⟩,?_⟩
  rintro W _ ⟨A,rfl,cap⟩ live
  let T (b : B) := univ.filter (fun i => a b i ∉ W)
  have incl (b) : A b ⊆ T b := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,live ⟨b,i⟩ (mem_sigma.mpr ⟨mem_univ _,hi⟩)⟩
  choose D sub good sizes using fun b =>
    exists_subsuperset_card_eq (incl b) (le_min (cap b) (card_le_card (incl b))) (min_le_right _ _)
  refine ⟨univ.sigma D,sigma_mono (Subset.refl _) sub,⟨D,rfl,fun b =>
    (sizes b).le.trans (min_le_left _ _)⟩,?_,?_⟩
  · intro j h
    exact (mem_filter.mp (good j.fst (mem_sigma.mp h).2)).2
  rw [card_sigma]
  simp_rw [sizes]
  exact bound W

noncomputable def mass (a : (b : B) → J b → V) (f : V →ₗ[F] F) :=
  ∑ b, min (quota (Fintype.card (J b))) (active fun i => f (a b i))

omit [Module.Finite F V] in
theorem charge_mass (a : (b : B) → J b → V) (S : Finset (Sigma J)) (ok : permitted J S)
    (f : V →ₗ[F] F) : act (Sigma.uncurry a) S f ≤ mass a f := by
  classical
  obtain ⟨A,rfl,cap⟩ := ok
  unfold act mass
  rw [filter_sigma,card_sigma]
  refine sum_le_sum fun b _ => le_min ((card_le_card ?_).trans (cap b)) (card_le_card ?_)
  · intro j h
    simp only [mem_filter] at h
    exact h.1
  intro j h
  simp only [mem_filter] at h
  exact mem_filter.mpr ⟨mem_univ _,h.2⟩

def randomSum (a : (b : B) → J b → V) (y : ∀ b, Masks (J b)) :=
  ∑ b, ∑ i, spin F ((y b).val i) • a b i

variable [DecidableEq B] [∀ b, DecidableEq (J b)]

omit [Module.Finite F V] in
theorem block_decay (a : (b : B) → J b → V) (f : V →ₗ[F] F) :
    ‖𝔼 y, wave (f (randomSum a y))‖ ≤ (0.867 : ℝ)^mass a f := by
  have eq (y : ∀ b, Masks (J b)) : wave (f (randomSum a y)) =
      ∏ b, wave (∑ i, spin F ((y b).val i) * f (a b i)) := by
    unfold randomSum
    rw [map_sum,wave_sum]
    simp_rw [map_sum,map_smul,smul_eq_mul]
  simp_rw [eq]
  rw [independent (A := fun b => Masks (J b)) (fun b y =>
    wave (∑ i, spin F (y.val i) * f (a b i))),norm_prod,mass,← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun b _ => wave_block (fun i => f (a b i))

theorem capacity_bound (ht : 0 < t) (bound : ∀ W : Submodule F V,
    t * (finrank F V - finrank F W) ≤ capacity a W) (z : V) :
    (𝔼 y, hit (randomSum a y = z)) ≤ decayRate t ^ finrank F V :=
  (capacity_dense bound).atom ht (mass a) (charge_mass a) _ (block_decay a) z

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
