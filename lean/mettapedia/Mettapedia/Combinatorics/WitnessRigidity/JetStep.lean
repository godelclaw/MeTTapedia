import Mettapedia.Combinatorics.WitnessRigidity.JetSpace

/-!
# Two kinds of consecutive ideals
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Jet
open Finset Module Peirce
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module F V] {n k : ℕ}
  {K T : Submodule F V} {B : V →ₗ[F] V →ₗ[F] V}

def Seen (B : V →ₗ[F] V →ₗ[F] V) (K : Submodule F V) (n : ℕ) :=
  ∃ E : Point n →ₗ[F] V, Wide (Plane.read K B ∘ E)

theorem changes (x e : V) (p : B e e ∉ T) :
    2 ≤ #(univ.image (fun i : F => Plane.read T B (x + i • e))) := by
  obtain ⟨l,u⟩ := Flag.dual (mt (Submodule.Quotient.mk_eq_zero T).mp p)
  change l (T.mkQ (B e e)) = 1 at u
  let r := l.comp T.mkQ
  have b : r (B e e) ≠ 0 := by change l _ ≠ 0; rw [u]; exact one_ne_zero
  have s := Flag.scalar (r (value B x)) (r (e + B x e + B e x)) _ b
  apply s.trans
  refine le_trans (card_le_card ?_) (card_image_le (f := l))
  intro z a
  obtain ⟨i,_,rfl⟩ := mem_image.mp a
  refine mem_image.mpr ⟨_,mem_image_of_mem _ (mem_univ i),?_⟩
  change r (value B (x + i • e)) = _
  simp only [value,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    pow_two]
  ring

theorem Seen.one (h : Seen B K n) (a : T ≤ K) (s : Plane.Stable K B)
    (b : ∀ x y, B x y = B y x) (e : V) (i : e ∈ K) (p : B e e ∉ T) :
    Seen B T (n+1) := by
  obtain ⟨E,h⟩ := h
  let U := (LinearMap.toSpanSingleton F V e).comp (LinearMap.proj 0 : Point 1 →ₗ[F] F)
  obtain ⟨G,g⟩ := extend E U
  have q (x : Point n) (c : F) : G (Fin.cons c x) = E x + c • e := by
    have m := g x (Fin.cons c (0 : Point 0))
    rw [join_cons] at m
    exact m
  refine ⟨G,h.trit _ (restrict a) ?_ ?_⟩
  · intro x c
    rw [Function.comp_apply, q]
    exact s.blind b _ _ (K.smul_mem c i)
  intro x
  simp only [Function.comp_apply,q]
  exact changes _ _ p

theorem Seen.zero [Fintype V] (h : Seen B K n) (a : T ≤ K) (s : Plane.Stable K B)
    (b : ∀ x y, B x y = B y x) (d : finrank F K = finrank F T + k)
    (z : ∀ e ∈ K, B e e ∈ T) : Seen B T (n+k) := by
  obtain ⟨E,h⟩ := h
  obtain ⟨U,R,u,r⟩ := section_maps a d
  obtain ⟨G,g⟩ := extend E U
  refine ⟨G,h.normal _ (restrict a) (old a b s E U G u g) (mixed B E U R) ?_⟩
  intro x t v eq
  have m (i : Point k) :
      R (Plane.read T B (G (join x i))) =
        R (Plane.read T B (E x)) + (i + mixed B E U R x i) := by
    have y : T.mkQ (B (U i) (U i)) = 0 := (Submodule.Quotient.mk_eq_zero T).mpr (z _ (u _))
    simp only [Plane.read, value,g,mixed_apply,map_add, LinearMap.add_apply,
      b (U i) (E x),y,map_zero,r]
    abel
  have l := congrArg R eq
  simp only [Function.comp_apply,m] at l
  exact add_left_cancel l

end Mettapedia.Combinatorics.WitnessRigidity.Jet
