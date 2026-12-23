import Mettapedia.Combinatorics.WitnessRigidity.GraphFlatGraph

/-!
# The affine family on a flat graph detects the forbidden coordinates
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.GraphFlat
open scoped Classical
open Finset Module Cross Cross.Ternary
variable {I J U Y : Type*} [AddCommGroup Y] [Module F Y]
variable (e : U ≃ I ⊕ J) (D : Feedback I J)
variable (d : Y) (L : Word U →ₗ[F] Y) (B : Word U →ₗ[F] Word U →ₗ[F] Y)

theorem sums (s t : Vec I) :
    (2:F) • fromSums e (Pencil.middle s t) = fromSums e s + fromSums e t := by
  let _ : NeZero (2 : F) := ⟨by decide⟩
  funext i
  simp only [fromSums,Pi.add_apply,Pi.smul_apply]
  cases e i with
  | inl j => exact Prod.ext ((smul_zero (2:F)).trans (zero_add _).symm) (congrFun (Pencil.twice_middle s t) j)
  | inr _ => exact two_smul F _

theorem midpoint : Midpoint (part e D L B) := by
  intro s t
  apply LinearMap.ext
  intro x
  have z (H : Word U →ₗ[F] Word U →ₗ[F] Y) : (2:F) • H (fromSums e (Pencil.middle s t)) (graph e D x) =
      H (fromSums e s) (graph e D x) + H (fromSums e t) (graph e D x) := by
    rw [← LinearMap.smul_apply,← map_smul,sums,map_add,LinearMap.add_apply]
  simp only [part,jacobian,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.add_apply,smul_add,z]
  rw [two_smul]
  abel

theorem split (f : Flat e D B) (t y : Vec I) (a : Vec J) :
    eval d L B (point e D t y a) = obs (eval d L B ∘ fromSums e) (part e D L B) t y a := by
  rw [point,Cross.Ternary.expand,f,add_zero]
  rfl

theorem separates (f : Flat e D B)
    (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y) :
    Separates D (eval d L B ∘ fromSums e) (part e D L B) := by
  intro t y a h u b q
  apply (legal_iff e D t u b).mp
  by_contra v
  apply sep _ ((legal_iff e D t y a).mpr h) _ v
  rw [split e D d L B f,split e D d L B f,q]

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype U]

theorem sharp (f : Flat e D B)
    (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y) :
    2 ^ Fintype.card U ≤ (eval d L B '' {x | legal x}).ncard := by
  rw [Fintype.card_congr e,Fintype.card_sum]
  apply (bound (eval d L B ∘ fromSums e) (midpoint e D L B) (kernel (separates e D d L B f sep))).trans
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ ((Set.toFinite _).image _)
  intro x hx
  obtain ⟨p,_,rfl⟩ := mem_image.mp hx
  exact ⟨_,(legal_iff e D _ _ _).mpr (source_good D p),split e D d L B f _ _ _⟩

end Mettapedia.Combinatorics.WitnessRigidity.GraphFlat
