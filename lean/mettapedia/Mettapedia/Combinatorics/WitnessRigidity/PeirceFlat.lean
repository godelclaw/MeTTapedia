import Mettapedia.Combinatorics.WitnessRigidity.PeirceEquality
import Mettapedia.Combinatorics.WitnessRigidity.OrbitSlice

/-!
# Testing a ternary quadratic on an affine subspace

Normalize the derivative by any linear left inverse. Polarization gives
a commutative product. When its multiplication operators commute, the
image bound is sharp. Equality of the original count forces the projected
product to split into field and dual-number factors.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Peirce
open Finset Module Cross.Ternary
open scoped Classical

variable {I U Y Z : Type*} [AddCommGroup U] [Module F U]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]
  {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {c : Word I} {d : Y} {M : Word I →ₗ[F] Z}

def normalized (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (E : U →ₗ[F] Word I) (R : Y →ₗ[F] U) : U →ₗ[F] U →ₗ[F] U where
  toFun x := -R.comp (((B + B.flip) (E x)).comp E)
  map_add' x y := by
    ext z
    simp only [map_add,LinearMap.neg_apply,LinearMap.comp_apply,LinearMap.add_apply]
    abel
  map_smul' t x := by
    ext z
    simp only [map_smul,RingHom.id_apply,LinearMap.smul_apply,LinearMap.neg_apply,
      LinearMap.comp_apply,smul_neg]

variable {E : U →ₗ[F] Word I} {R : Y →ₗ[F] U}

theorem diagonal (x : U) : normalized B E R x x = R (B (E x) (E x)) := by
  let z := R (B (E x) (E x))
  have p : -(z+z) = z := by
    rw [← two_smul F,← neg_smul,show -(2:F) = 1 by decide,one_smul]
  change -(R (B (E x) (E x) + B (E x) (E x))) = _
  rw [map_add]
  exact p

theorem commute (r : ∀ x y z, normalized B E R x (normalized B E R y z) =
    normalized B E R y (normalized B E R x z)) : Laws (normalized B E R) := by
  have t (x y : U) : normalized B E R x y = normalized B E R y x := by
    change -(R (B (E x) (E y) + B (E y) (E x))) = -(R (B (E y) (E x) + B (E x) (E y)))
    rw [add_comm]
  exact ⟨t,fun x y z => by rw [t _ z,r z x y,t z y]⟩

theorem project (d : Y) (j : ∀ x, R (jacobian L B c (E x)) = x) (x : U) :
    R (eval d L B (c + E x) - eval d L B c) = value (normalized B E R) x := by
  rw [expand,map_sub,map_add,map_add,j,value,diagonal]
  abel

variable [Fintype U] [DecidableEq Y]

theorem projected (G : Finset (Word I)) (g : ∀ x, c + E x ∈ G)
    (j : ∀ x, R (jacobian L B c (E x)) = x) :
    #((points (⊤ : Submodule F U)).image (value (normalized B E R))) ≤
      #(G.image (eval d L B)) := by
  let f (z : Y) := R (z - eval d L B c)
  refine le_trans (card_le_card ?_) (card_image_le (s := G.image (eval d L B)) (f := f))
  intro y i
  obtain ⟨x,_,rfl⟩ := mem_image.mp i
  exact mem_image.mpr ⟨_,mem_image_of_mem _ (g x),project d j x⟩

theorem sharp (G : Finset (Word I)) (g : ∀ x, c + E x ∈ G)
    (j : ∀ x, R (jacobian L B c (E x)) = x)
    (r : ∀ x y z, normalized B E R x (normalized B E R y z) =
      normalized B E R y (normalized B E R x z)) :
    let N := #(G.image (eval d L B))
    2 ^ finrank F U ≤ N ∧
      (4*N < 5*2 ^ finrank F U → Standard (normalized B E R) ⊤) := by
  intro N
  have t := projected (d := d) G g j
  have h := commute r
  have p : Closed (normalized B E R) ⊤ := fun _ _ _ _ => Submodule.mem_top
  have l := h.lower p
  have f := h.gap p
  rw [finrank_top] at l f
  refine ⟨l.trans t,fun a => ?_⟩
  apply h.standard p
  rw [finrank_top]
  exact f.resolve_right (fun k => a.not_ge (k.trans (Nat.mul_le_mul_left 4 t)))

omit [Fintype U] [DecidableEq Y] in
theorem inverse (i : Function.Injective (fun x => jacobian L B c (E x))) :
    ∃ R : Y →ₗ[F] U, ∀ x, R (jacobian L B c (E x)) = x := by
  obtain ⟨R,j⟩ := ((jacobian L B c).comp E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr i)
  exact ⟨R,fun x => LinearMap.congr_fun j x⟩

theorem failure [Fintype I] (G : Finset (Word I))
    (p : Orbit.OnSlice d L B M c) (a : signs c)
    (g : ∀ y, legal y → M y = M c → y ∈ G)
    (small : #(G.image (eval d L B)) < 2 ^ (Fintype.card I - finrank F M.range)) :
    ∃ (W : Submodule F (I → F)) (V : W →ₗ[F] Word I),
      Fintype.card I - finrank F M.range ≤ finrank F W ∧
      (∀ x, legal (c+V x) ∧ M (c+V x) = M c) ∧
      (∃ R : Y →ₗ[F] W, ∀ x, R (jacobian L B c (V x)) = x) ∧
      ∀ R : Y →ₗ[F] W, (∀ x, R (jacobian L B c (V x)) = x) →
        ∃ x y z, normalized B V R x (normalized B V R y z) ≠
          normalized B V R y (normalized B V R x z) := by
  obtain ⟨W,V,q,l,i⟩ := Orbit.measured p a
  refine ⟨W,V,q,l,inverse i,fun R j => ?_⟩
  by_contra! h
  exact small.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) q).trans
    (sharp (d := d) G (fun x => g _ (l x).1 (l x).2) j h).1)

end Mettapedia.Combinatorics.WitnessRigidity.Peirce
