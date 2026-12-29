import Mettapedia.Combinatorics.WitnessRigidity.ServiceLaw
import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingPower
import Mettapedia.Combinatorics.WitnessRigidity.ServiceExistence

/-!
# Transport of profiles and tightness along relabellings
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}
variable {X' Z' Y' : Type*} [Fintype X'] [Fintype Z'] [Preorder Y']
variable {d' : X' → Y'} {s' : Z' → Y'} {p' q' : ℕ} {a : Finset (X × X')}
variable {r : X → ℚ} {w : Z → ℚ} {r' : X' → ℚ} {w' : Z' → ℚ}

omit [Fintype X] [Fintype X'] in
theorem map_neighbors (f : X ≃ X') (g : Z ≃ Z')
    (he : ∀ x z, d' (f x) ≤ s' (g z) ↔ d x ≤ s z) (u : Finset X) :
    access d' s' (u.map f.toEmbedding) = (access d s u).map g.toEmbedding := by
  ext z'
  obtain ⟨z,rfl⟩ := g.surjective z'
  rw [mem_access]
  constructor
  · rintro ⟨x',hx',hle⟩
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hx'
    exact mem_map.mpr ⟨z,mem_access.mpr ⟨x,hx,(he x z).mp hle⟩,rfl⟩
  intro hz
  have hh : z ∈ access d s u := by simpa using hz
  obtain ⟨x,hx,hxz⟩ := mem_access.mp hh
  exact ⟨f x,mem_map.mpr ⟨x,hx,rfl⟩,(he x z).mpr hxz⟩

theorem Profile.recode (h : Profile d s r w) (f : X ≃ X') (g : Z ≃ Z')
    (he : ∀ x z, d' (f x) ≤ s' (g z) ↔ d x ≤ s z)
    (hr : ∀ x, r' (f x) = r x) (hw : ∀ z, w' (g z) = w z) :
    Profile d' s' r' w' := by
  constructor
  · intro x'
    obtain ⟨x,rfl⟩ := f.surjective x'
    rw [hr]
    exact h.positive _
  · intro z'
    obtain ⟨z,rfl⟩ := g.surjective z'
    rw [hw]
    exact h.nonneg _
  · intro x' z'
    obtain ⟨x,rfl⟩ := f.surjective x'
    obtain ⟨z,rfl⟩ := g.surjective z'
    rw [he,hr,hw]
    exact h.order _ _
  · intro u'
    let u := u'.map f.symm.toEmbedding
    have hu : u.map f.toEmbedding = u' := by simp [u,map_map]
    rw [← hu,map_neighbors f g he,card_map,sum_map]
    simpa only [Equiv.coe_toEmbedding,hw] using h.cover u
  intro F
  rw [← Equiv.sum_comp f,← Equiv.sum_comp g]
  simpa only [hr,hw] using h.balance F

omit [Fintype X] [Fintype X'] in
theorem tight_map (f : X ≃ X') (g : Z ≃ Z')
    (he : ∀ x z, d' (f x) ≤ s' (g z) ↔ d x ≤ s z) (u : Finset X) :
    Tight d' s' p q (u.map f.toEmbedding) ↔ Tight d s p q u := by
  simp only [Tight,map_neighbors f g he,card_map]

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
