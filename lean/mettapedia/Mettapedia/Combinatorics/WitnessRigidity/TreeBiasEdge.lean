import Mettapedia.Combinatorics.WitnessRigidity.TreeBiasDecay

/-!
# Inserting one edge under arbitrary intermediate deletions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TreeBias
open Finset DynamicCover Profile ColourBias ColourBias.Net
open scoped Classical

variable {V : Type*} {n k : ℕ}

variable {P : Family V} {G H : Net V} {u v w z : V}
variable {q : V → V → ℝ} {γ : ℝ}

noncomputable def remove (H : Net V) (u v : V) : Net V where
  adj a := (H.adj a).filter (fun b => ¬(a = u ∧ b = v) ∧ ¬(a = v ∧ b = u))
  out a h := H.out _ (mem_filter.mp h).1
  rev := by
    intro a b h
    obtain ⟨e,ne,ne'⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨H.rev e,mt And.symm ne',mt And.symm ne⟩

theorem remove_le (H : Net V) (u v : V) : remove H u v ≤ H :=
  fun _ => filter_subset _ _

def Colourings (H : Net V) : Family V := H.good (fun _ => True)

def fixed (u : V) (i : Colour) : Family V := fun x => x u = i

theorem edge (e : u ∈ H.adj v) (x : V → Colour) :
    Colourings H x ↔ Colourings (remove H u v) x ∧ x v ≠ x u := by
  constructor
  · intro h
    exact ⟨⟨trivial,fun i j a => h.2 i j (remove_le H u v i a)⟩,h.2 _ _ e⟩
  rintro ⟨h,ne⟩
  refine ⟨trivial,fun i j a => ?_⟩
  by_cases b : i = u ∧ j = v
  · rw [b.1,b.2]; exact ne.symm
  by_cases c : i = v ∧ j = u
  · rw [c.1,c.2]; exact ne
  exact h.2 i j (mem_filter.mpr ⟨a,b,c⟩)

theorem cut (sub : H ≤ G) (g : Clear G n) (e : u ∈ H.adj v) (i : Colour) :
    Cavity G (remove H u v) (fixed u i) n u v := by
  have E := sub v e
  refine ⟨E,fun a => (remove_le H u v a).trans (sub a),by simp [remove],?_⟩
  intro z hz x y eq hx
  exact (eq u (by rintro rfl; exact g _ _ E hz)).symm.trans hx

variable [Fintype V]

theorem fixed_mass (H : Net V) (u : V) (i : Colour) :
    mass (H.good (fixed u i)) = pin (Colourings H) u i := by
  apply equal
  intro x
  simp only [Net.good,fixed,Colourings,true_and]
  tauto

theorem edge_pin (e : u ∈ H.adj v) (i : Colour) :
    pin (Colourings H) u i = avoid ((remove H u v).good (fixed u i)) v i := by
  apply equal
  intro x
  rw [edge e]
  simp only [Net.good,fixed,Colourings,true_and]
  by_cases h : x u = i <;> simp [h,and_comm]

theorem Contract.edge_bound (cost : Contract G q γ) (g : Clear G (2*k)) (sub : H ≤ G)
    (e : u ∈ H.adj v) :
    mass (Colourings H) ≤ 2/3*(1+2*(γ^k * q u v)) * mass (Colourings (remove H u v)) := by
  rw [← partition (Colourings H) u,← partition (Colourings (remove H u v)) u,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← fixed_mass (remove H u v),edge_pin e]
  exact cost.conditional g (cut sub g e i) i

end Mettapedia.Combinatorics.WitnessRigidity.TreeBias
