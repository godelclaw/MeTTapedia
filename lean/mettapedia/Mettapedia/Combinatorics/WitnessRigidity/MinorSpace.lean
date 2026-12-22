import Mettapedia.Combinatorics.WitnessRigidity.MinorRows

/-!
# The span of the minors obtained by replacing fixed rows
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Minor
open Finset MvPolynomial
open scoped Classical
open Jet Mass Tensor

variable {n k : ℕ}

def space (J : Square k (Test k)) (d : ℕ) : Submodule F (Test k) :=
  Submodule.span F {p | ∃ (M : Square k (Test k)) (S : Finset (Fin k)),
    #S = d ∧ (∀ i ∈ S, ∀ j, ∃ a : F, M i j = C a) ∧
    (∀ i ∉ S, ∀ j, M i j = J i j) ∧ p = M.det}

theorem patch_mem (J : Square k (Test k)) (A : Fin n → Square k F)
    (s : Pick k n) : (patch J A s).det ∈ space J (Finsupp.degree (index s)) := by
  apply Submodule.subset_span
  refine ⟨patch J A s,changed s,(index_degree s).symm,?_,?_,rfl⟩
  · intro i l j
    cases t : s i with
    | none => simp [changed,t] at l
    | some u => exact ⟨A u i j,by simp [patch,t]⟩
  intro i l j
  cases t : s i with
  | none => simp [patch,t]
  | some u => simp [changed,t] at l

theorem coefficient (J : Square k (Test k)) (A : Fin n → Square k F) (d : Power n) :
    (pencil J A).det.coeff d ∈ space J (Finsupp.degree d) := by
  rw [determinant,coeff_sum]
  apply Submodule.sum_mem
  intro s _
  rw [coeff_monomial]
  split_ifs with h
  · rw [← h]
    exact patch_mem _ _ _
  exact Submodule.zero_mem _

variable {Y Z : Type*}

def Good (f : Point k → Z) (J : Square k (Test k)) : Prop :=
  ∀ (d : ℕ) (p : Test k), p ∈ space J d → p ≠ 0 →
    Supports f (3^k * pay d * rate p.totalDegree)

theorem Good.refine {f : Point k → Y} {g : Point k → Z} {J : Square k (Test k)}
    (h : Good f J) (e : ∀ t u, g t = g u → f t = f u) : Good g J := by
  intro d p i z
  obtain ⟨μ,a,b,c⟩ := h d p i z
  refine ⟨μ,a,?_,c⟩
  intro v
  by_cases q : ∃ t, g t = v
  · obtain ⟨t,rfl⟩ := q
    refine le_trans ?_ (b (f t))
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => a _)
    intro w i
    exact mem_filter.mpr ⟨mem_univ _,e _ _ (mem_filter.mp i).2⟩
  push Not at q
  simp [q]

theorem assemble {f : Point n → Y} (h : Shared f)
    (g : Point (n+k) → Z) (read : Z → Y)
    (old : ∀ x t, read (g (join x t)) = f x)
    (M : Square k (Test (n+k))) (z : M.det ≠ 0)
    (l : ∀ i j, (M i j).totalDegree ≤ 1)
    (J : Point n → Square k (Test k)) (A : Fin n → Square k F)
    (e : ∀ x, (expandAt k x).mapMatrix M = pencil (J x) A)
    (loc : ∀ x, Good (g ∘ join x) (J x)) : Shared g := by
  apply transfer h g read old z (det_degree M l)
  intro x d
  apply loc x
  rw [extracted,RingHom.map_det,e]
  exact coefficient _ _ _

end Mettapedia.Combinatorics.WitnessRigidity.Minor
