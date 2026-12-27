import Mettapedia.Combinatorics.WitnessRigidity.BranchCountSeparation

/-!
# Lifting three partial involutions to simple graphs of large girth
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProfileLift
open Finset DynamicCover Profile ColourBias TreeBias BranchCount
open scoped Classical

variable {A R : Type} {n m : ℕ}

structure Base (A : Type) where
  step : A → Colour → A
  back : ∀ a i, step (step a i) i = a

namespace Base

variable (S : Base A) (T : Tree R (n+2))

def hop (x : A × R) (i : Colour) := (S.step x.1 i, T.gen i x.2)

theorem twice (x : A × R) (i : Colour) : S.hop T (S.hop T x i) i = x :=
  Prod.ext (S.back _ _) (T.inv _ _)

theorem unique (x : A × R) : Function.Injective (S.hop T x) := by
  intro i j e
  by_contra ne
  have eq : T.gen i x.2 = T.gen j x.2 := congrArg Prod.snd e
  have loop : follow T.gen x.2 [i,j] = x.2 := by
    rw [follow,follow,follow,eq,T.inv]
  have h := T.free x.2 [i,j] (by simp [Reduced,ne]) (by simp) loop
  contradiction

variable [DecidableEq A]

def ports (x : A) := univ.filter (fun i => S.step x i ≠ x)

theorem live {x : A} {i : Colour} : i ∈ S.ports x ↔ S.step x i ≠ x := by simp [ports]

theorem reverse {x : A} {i : Colour} (h : i ∈ S.ports x) : i ∈ S.ports (S.step x i) := by
  rw [live,back]
  exact (S.live.mp h).symm

noncomputable def lift : Net (A × R) where
  adj x := (S.ports x.1).image (S.hop T x)
  out x := by
    intro mem
    obtain ⟨i,hi,e⟩ := mem_image.mp mem
    exact S.live.mp hi (congrArg Prod.fst e)
  rev := by
    intro x y h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨i,S.reverse hi,S.twice T y i⟩

theorem member {x y : A × R} :
    y ∈ (S.lift T).adj x ↔ ∃ i ∈ S.ports x.1, S.hop T x i = y := mem_image

theorem links [Fintype A] [Fintype R] :
    incidences (S.lift T) = (∑ a, (S.ports a).card) * Fintype.card R := by
  have size (x) : ((S.lift T).adj x).card = (S.ports x.1).card :=
    card_image_of_injective _ (S.unique T x)
  simp [incidences,Fintype.sum_prod_type,size,sum_mul,Nat.mul_comm]

end Base

end Mettapedia.Combinatorics.WitnessRigidity.ProfileLift
