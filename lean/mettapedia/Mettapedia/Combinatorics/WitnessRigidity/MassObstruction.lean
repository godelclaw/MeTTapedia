import Mettapedia.Combinatorics.WitnessRigidity.MassLayers

/-!
# What a smallest failure of the simultaneous test bound would imply

The minimality assumption concerns the weighted assertion. It is
stronger than the bare cardinality hypothesis.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mass
open Finset Module Peirce
open scoped Classical
open Jet

theorem Shared.refine {n : ℕ} {Y Z : Type*} {f : Point n → Y}
    (h : Shared f) {g : Point n → Z} (e : ∀ t v, g t = g v → f t = f v) : Shared g := by
  obtain ⟨μ,a,b,c⟩ := h
  refine ⟨μ,a,?_,c⟩
  intro z
  by_cases q : ∃ v, g v = z
  · obtain ⟨v,rfl⟩ := q
    refine le_trans ?_ (b (f v))
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => a _)
    intro w i
    exact mem_filter.mpr ⟨mem_univ _,e _ _ (mem_filter.mp i).2⟩
  push Not at q
  simp [q]

variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
  {K : Submodule F V} {B : V →ₗ[F] V →ₗ[F] V}

def Earlier (m : ℕ) : Prop :=
  ∀ n : ℕ, n < m → ∀ H : Point n →ₗ[F] Point n →ₗ[F] Point n,
    (∀ x y, H x y = H y x) → Traced H ⊥ n

theorem smaller (u : Earlier (finrank F V)) (h : ∀ x y, B x y = B y x)
    (l : 0 < finrank F K) : Traced B K (finrank F V - finrank F K) := by
  let n := finrank F V - finrank F K
  have t := Submodule.finrank_le K
  have r : finrank F (⊤ : Submodule F V) = finrank F K + n := by
    rw [finrank_top]; unfold n;omega
  obtain ⟨E,R,_,a⟩ := section_maps le_top r
  let H := restriction B E R
  obtain ⟨A,b⟩ := u n (by unfold n; omega) H
    (fun x y => congrArg (R ∘ K.mkQ) (h (E x) (E y)))
  have eq (x : Point n) : value H x = R (Plane.read K B (E x)) := by
    rw [Plane.read,value,value,map_add,map_add,a]
    rfl
  refine ⟨E.comp A,b.refine ?_⟩
  intro x y g
  simp only [Function.comp_apply,Plane.read,eq]
  exact congrArg ((⊥ : Submodule F (Point n)).mkQ ∘ R) g

theorem obstruction (u : Earlier (finrank F V)) (h : ∀ x y, B x y = B y x)
    (bad : ¬Traced B ⊥ (finrank F V))
    (i : Plane.Stable K B) (l : 0 < finrank F K) :
    3 ≤ finrank F K ∧ ∃ x ∈ K, B x x ≠ 0 := by
  have q : ¬Step B K ⊥ := by
    intro b
    have e := advance (smaller u h l) bot_le i h b
    rw [finrank_bot,tsub_zero] at e
    exact bad e
  unfold Step at q
  push Not at q
  rw [finrank_bot] at q
  obtain ⟨p,r,x,j,v⟩ := q
  exact ⟨by omega,x,j,v⟩

end Mettapedia.Combinatorics.WitnessRigidity.Mass
