import Mettapedia.Combinatorics.WitnessRigidity.ResamplingRank

/-!
# Low-rank differences forced by a small legal image

The flat is supplied by the independent-column argument. Every
permitted choice of a full flat with injective derivative obeys the
rank obstruction. Only one such flat is needed here.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Resampling
open Finset Real Orbit

open Module Cross.Ternary
variable {I Y : Type*} [Fintype I] [DecidableEq I] [AddCommGroup Y] [Module F Y] [DecidableEq Y]

theorem ternary (d : Y) (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y)
    (G : Finset (Word I)) (cover : ∀ x, legal x → x ∈ G)
    (m : 0 < Fintype.card I)
    (small : Small (3^Fintype.card I) #(G.image (eval d L B)))
    (c : Word I) (hc : signs c) :
    ∃ E : (I → F) →ₗ[F] Word I,
      (∀ x, legal (c+E x)) ∧ Function.Injective (fun x => jacobian L B c (E x)) ∧
        (3^Fintype.card I)^2 ≤ 41 * #(G.image (eval d L B))^3 *
          #(low B E (fun x => eval d L B (c+E x))) := by
  classical
  have p : OnSlice d L B (0 : Word I →ₗ[F] F) c :=
    fun x i y j _ _ => sep x i y j
  obtain ⟨E,v,e⟩ := lines p hc
  have inj : Function.Injective (fun x => jacobian L B c (E x)) :=
    fun {_ _} a => e (Prod.ext a rfl)
  refine ⟨E,v,inj,?_⟩
  let f := fun x => eval d L B (c+E x)
  have a : univ.image f ⊆ G.image (eval d L B) := by
    intro y i
    obtain ⟨x,_,rfl⟩ := mem_image.mp i
    exact mem_image_of_mem _ (cover _ (v _))
  have eq : finrank F (I → F) = Fintype.card I := finrank_pi F
  rw [← eq] at m small ⊢
  exact rank_directions d L B c E inj f (fun _ => rfl) (card_le_card a) m small

end Mettapedia.Combinatorics.WitnessRigidity.Resampling
