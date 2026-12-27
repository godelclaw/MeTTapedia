import Mettapedia.Combinatorics.WitnessRigidity.BalancedCubeBranch

/-!
# A basis of indicators with bounded supports and one measured difference per coefficient
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalancedCube
open Finset JointTest FairCube BalanceTree RootPacking
open scoped Classical

variable {I : Type*}

noncomputable section

variable [Fintype I] {k : ℕ} {d : Vertex I → I}
    {T : Vertex I → Finset (Vec I)}

structure Expansion (k : ℕ) (d : Vertex I → I) (T : Vertex I → Finset (Vec I)) : Prop where
  bound : ∀ z, (T z).card ≤ k
  expand : ∀ f : Vec I → ℝ, ∀ x, f x - f blank =
    ∑ z, if x ∈ T z then delta d f z else 0

def Supported (I : Type*) [Fintype I] (k : ℕ) :=
  Fintype.card (Vec I) - 1 ≤ Fintype.card I * k

theorem basis (hk : Supported I k) (hp : 0 < k) : ∃ d T, Expansion (I := I) k d T := by
  have hc : Fintype.card (Vertex I) ≤ ∑ _ : I, k := by
    simpa [vertex_count,Supported] using hk
  obtain ⟨P,s,p,hs,h⟩ := ((fan I).expands unit_inj).cover (fun _ => hp) hc
  have ho : ∀ x, ∃ i, x ∈ P i := by
    intro x
    have hh := congrArg (fun S => x ∈ S) h
    simpa [mem_biUnion] using hh
  choose owner owns using ho
  have unique : ∀ i x, x ∈ P i → owner x = i :=
    fun i x hx => p.sep (owns x) hx
  choose dir cuts br using (fun i => branch (show Built edge (unit i) (P i) from p.ok i))
  let d := fun z => dir (owner z) z
  let T := fun z => (cuts (owner z) z).image Subtype.val
  have inside (z : Vertex I) := (br (owner z)).bounded z (owns z)
  refine ⟨d,T,fun z => ?_,fun f x => ?_⟩
  · have hh : (P (owner z)).card ≤ k := by rw [p.size]; exact hs _
    exact card_image_le.trans ((card_le_card (inside z)).trans hh)
  by_cases hx : x = blank
  · subst x
    have he (z : Vertex I) : blank ∉ T z := by
      intro hz
      obtain ⟨y,_,hy⟩ := mem_image.mp hz
      exact y.property hy
    simp [he]
  let a : Vertex I := ⟨x,hx⟩
  let i := owner a
  have he (z : Vertex I) : x ∈ T z ↔ a ∈ cuts (owner z) z := by
    refine ⟨fun h₀ => ?_,fun h₀ => mem_image.mpr ⟨a,h₀,rfl⟩⟩
    obtain ⟨y,hy,hy'⟩ := mem_image.mp h₀
    exact (show y = a from Subtype.ext hy') ▸ hy
  have incl (z : Vertex I) (hz : x ∈ T z) : z ∈ P i := by
    have hh : i = owner z := unique _ _ (inside z ((he z).mp hz))
    rw [hh]
    exact owns z
  rw [show f x - f blank = _ from (br i).expand f a (owns a)]
  refine Eq.trans ?_ (sum_subset (subset_univ (P i)) ?_)
  · apply sum_congr rfl
    intro z hz
    by_cases hh : a ∈ cuts i z <;> simp [he z,unique _ _ hz,delta,d,hh]
  · intro z _ hz
    exact ite_eq_right (mt (incl z) hz)

end

end Mettapedia.Combinatorics.WitnessRigidity.BalancedCube
