import Mettapedia.Combinatorics.WitnessRigidity.PlaneRows

/-!
# Choosing axes when products have one direction

Write K² for the span of products of two elements of K. If it is
a line and K²K is nonzero, we can take a generator e of K² and a
second vector u with the properties needed for the row count.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Plane
open Finset Module Peirce Mettapedia.Combinatorics.WitnessRigidity.Flag
open scoped Classical

variable {V Y : Type*} [AddCommGroup V] [Module F V] [AddCommGroup Y] [Module F Y]
  {K T : Submodule F V} {B : V →ₗ[F] V →ₗ[F] V}

def Third (K : Submodule F V) (B : V →ₗ[F] V →ₗ[F] V) : Prop :=
  ∃ x ∈ K, ∃ y ∈ K, B (B x x) y ≠ 0

structure Axes (K : Submodule F V) (B : V →ₗ[F] V →ₗ[F] V) (e u : V) : Prop where
  inside : e ∈ K
  other : u ∈ K
  free : u ∉ Submodule.span F {e}
  one : ∀ a ∈ K, ∀ b ∈ K, B a b ∈ Submodule.span F {e}
  live : (B e e ≠ 0 ∧ B e u = 0) ∨ (B e e = 0 ∧ B e u ≠ 0)

theorem one (h : ∀ a b, B a b = B b a) (n : ¬Two K B) {x : V}
    (j : x ∈ K) (z : B x x ≠ 0) :
    ∀ a ∈ K, ∀ b ∈ K, B a b ∈ Submodule.span F {B x x} := by
  let L := Submodule.span F {B x x}
  have t (v : V) (p : v ∈ K) : B v v ∈ L := by
    by_contra q
    exact n ⟨x,j,v,p,z,q⟩
  intro a i b k
  have g : B a b = B a a + B b b - B (a+b) (a+b) := by
    simp only [map_add,LinearMap.add_apply,h b a]
    have r : -(B a b + B a b) = B a b := by
      rw [← two_smul F,← neg_smul,show -(2:F) = 1 by decide,one_smul]
    linear_combination (norm := abel) -r
  rw [g]
  exact L.sub_mem (L.add_mem (t a i) (t b k)) (t _ (K.add_mem i k))

theorem Third.axes [Fintype V] (r : Third K B) (h : ∀ a b, B a b = B b a)
    (n : ¬Two K B) (s : Stable K B) (dim : finrank F K = 2) :
    ∃ e u, Axes K B e u := by
  obtain ⟨x,i,y,j,t⟩ := r
  let e := B x x
  have k : e ∈ K := s x i x
  have q : e ≠ 0 := by
    intro b
    change B e y ≠ 0 at t
    exact t (by simp [b])
  have p := one h n i q
  by_cases a : B e e = 0
  · refine ⟨e,y,k,j,?_,p,Or.inr ⟨a,t⟩⟩
    intro l
    obtain ⟨b,d⟩ := Submodule.mem_span_singleton.mp l
    apply t
    change B e y = 0
    rw [← d,map_smul,a,smul_zero]
  let L := Submodule.span F {e}
  have c : ¬K ≤ L := by
    intro l
    have u := Submodule.finrank_mono l
    unfold L at u
    rw [finrank_span_singleton q,dim] at u
    omega
  obtain ⟨v,m,l⟩ := Set.not_subset.mp (show ¬(K : Set V) ⊆ L from c)
  obtain ⟨b,z⟩ := Submodule.mem_span_singleton.mp (p e k e k)
  obtain ⟨d,f⟩ := Submodule.mem_span_singleton.mp (p e k v m)
  have nb : b ≠ 0 := by
    intro g
    apply a
    rw [← z,g,zero_smul]
  refine ⟨e,v - (d/b) • e,k,K.sub_mem m (K.smul_mem _ k),?_,p,Or.inl ⟨a,?_⟩⟩
  · intro g
    apply l
    have o : (d/b) • e ∈ L := Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
    simpa using L.add_mem g o
  rw [map_sub,map_smul,← z,← f,smul_smul,div_mul_cancel₀ _ nb,sub_self]

theorem Axes.nonzero {e u : V} (a : Axes K B e u) (h : ∀ a b, B a b = B b a)
    (t : F) : B (e-t • u) (e-t • u) ≠ 0 ∨ B u (e-t • u) ≠ 0 := by
  by_contra! p
  obtain ⟨q,r⟩ := p
  rw [map_sub,map_smul,h _ u,r,smul_zero,sub_zero,h _ e,map_sub,map_smul] at q
  rcases a.live with ⟨n,l⟩|⟨n,l⟩
  · rw [l,smul_zero,sub_zero] at q
    exact n q
  rw [n,zero_sub,neg_eq_zero] at q
  rw [(smul_eq_zero.mp q).resolve_right l,zero_smul,sub_zero,h u e] at r
  exact l r

end Mettapedia.Combinatorics.WitnessRigidity.Plane
