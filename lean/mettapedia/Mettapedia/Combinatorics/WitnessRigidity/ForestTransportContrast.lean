import Mettapedia.Combinatorics.WitnessRigidity.ForestTransportReading
import Mettapedia.Combinatorics.WitnessRigidity.ForestTransportAgreement

/-!
# The full population has the largest possible saving, even for binary cells
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
open Finset JointTest TreeTransport UniformTransport
open scoped Classical


open ObservationLaw

variable {X I : Type*} {σ : Palette I X} {m : ℕ}

theorem distinct (h : LocalForest left (right σ) m) (hm : 2 ≤ m)
    (x : X) (i j : I) (he : σ i x = σ j x) : i = j := by
  let s : Finset (I × X) := {(i,x),(j,x)}
  have hs : s.card ≤ m := le_trans (card_insert_le _ _) (by simpa using hm)
  obtain ⟨f,hf,hr,hi⟩ := h s hs (false,x)
  have hu (k : I) (hk : (k,x) ∈ s) : f (k,x) = (true,σ k x) :=
    (hf _ hk).resolve_left (hr _ hk)
  have hi' : (i,x) ∈ s := by simp [s]
  have hj' : (j,x) ∈ s := by simp [s]
  exact congrArg Prod.fst (hi hi' hj' (by rw [hu i hi',hu j hj',he]))

variable [Fintype X] [Fintype I]

def side (X : Type*) [Fintype X] (b : Bool) (x : Bool × X) : ℝ :=
  if x.1 = b then (Fintype.card X : ℝ)⁻¹ else 0

theorem side_law [Nonempty X] (b : Bool) : Law (side X b) := by
  refine ⟨fun z => by unfold side; split <;> positivity,?_⟩
  have hn := Fintype.card_ne_zero (α := X)
  cases b <;> simp [Fintype.sum_prod_type,side,hn]

omit [Fintype I] in
theorem same_reading (σ : Palette I X) (i : I) :
    Equal (side X false) (side X true) (reading σ i) (reading σ i) := by
  intro x
  simp [mass,side,Fintype.sum_prod_type,reading,Equiv.symm_apply_eq]

omit [Fintype I] in
theorem unique_reading (h : LocalForest left (right σ) m) (hm : 2 ≤ m) :
    UniqueHit (Z := fun _ => X) (reading σ) (reading σ) (side X false) (side X true) := by
  rintro ⟨b,x⟩ ⟨c,y⟩ hx hy i j hi hj
  cases b <;> cases c <;> simp [side] at hx hy
  simp [reading,Equiv.eq_symm_apply] at hi hj
  exact distinct h hm x i j (hi.trans hj.symm)

theorem exact_full [Nonempty X] (h : LocalForest left (right σ) m) (hm : 2 ≤ m)
    (hk : 1 < Fintype.card I) :
    saving (views σ) (side X false) (side X true) = (Fintype.card I : ℝ) - 1 :=
  (full_saving (Z := fun _ => X) (f := reading σ) (g := reading σ)
    (side_law _) (side_law _) hk).mpr ⟨same_reading σ,unique_reading h hm⟩

end Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
