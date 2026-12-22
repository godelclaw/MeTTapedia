import Mettapedia.Combinatorics.WitnessRigidity.ChoiceForest

/-!
# Obligations on arbitrary pairs of observations

The observer is allowed any number of output coordinates. Equality
of visible values depends only on the kernel of its linear part.
The charged population can be a proper subset of the input space.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Choice
open Submodule
variable {F V X Y Z : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup Y] [Module F Y]

def differences (φ : X → V) (R : X → X → Prop) : Set V :=
  {v | ∃ x y, R x y ∧ φ x - φ y = v}

def distinguishes (R : X → X → Prop) (P : X → Y) :=
  ∀ x y, R x y → P x ≠ P y

theorem admissible {R : X → X → Prop} {φ : X → V} (L : V →ₗ[F] Y) (b : Y) :
    Safe (differences φ R) L.ker ↔ distinguishes R (fun x => b + L (φ x)) := by
  constructor
  · intro h x y r e
    exact h _ ⟨x,y,r,rfl⟩ (LinearMap.mem_ker.mpr (by rw [map_sub,add_left_cancel e,sub_self]))
  · rintro h _ ⟨x,y,r,rfl⟩ m
    exact h x y r (by dsimp only; rw [sub_eq_zero.mp ((map_sub L _ _).symm.trans (LinearMap.mem_ker.mp m))])

theorem quotient_test {R : X → X → Prop} {φ : X → V} (K : Submodule F V) :
    Safe (differences φ R) K ↔ distinguishes R (view K φ) := by
  change _ ↔ distinguishes R (fun x => K.mkQ (φ x))
  simpa only [ker_mkQ,zero_add] using
    (admissible (R := R) (φ := φ) K.mkQ 0)

def opposite (G : Set X) (x y : X) := x ∈ G ∧ y ∉ G

omit [AddCommGroup Y] [Module F Y] in
theorem binary {P : X → Y} {G : Set X} :
    distinguishes (opposite G) P ↔ ∀ x y, P x = P y → x ∈ G → y ∈ G :=
  ⟨fun h x y e g => Classical.byContradiction fun n => h x y ⟨g,n⟩ e,
    fun h x y r e => r.2 (h x y e r.1)⟩

omit [AddCommGroup Y] [Module F Y] in
theorem range_subtype (P : X → Y) (G : Set X) :
    Set.range (fun x : G => P x) = P '' G := by
  ext
  exact ⟨fun ⟨x,h⟩ => ⟨x,x.property,h⟩,fun ⟨x,g,h⟩ => ⟨⟨x,g⟩,h⟩⟩

theorem kernel_card [Finite X] (L : V →ₗ[F] Y) (b : Y) (φ : X → V) :
    (Set.range (fun x => b + L (φ x))).ncard = (Set.range (view L.ker φ)).ncard := by
  have eq (x y) : b + L (φ x) = b + L (φ y) ↔ view L.ker φ x = view L.ker φ y := by
    rw [view_eq,LinearMap.mem_ker,map_sub,sub_eq_zero,add_right_inj]
  exact le_antisymm (range_mono fun x y => (eq x y).mpr)
    (range_mono fun x y => (eq x y).mp)

theorem lower [Finite Z] {φ : X → V} {R : X → X → Prop} {n : ℕ} (population : Z → X)
    (L : V →ₗ[F] Y) (b : Y) (h : distinguishes R (fun x => b + L (φ x)))
    (test : ∀ T : Forest Z, Safe (differences φ R) (T.requests F (φ ∘ population)) →
      T.edges + n ≤ Nat.card Z) :
    n ≤ (Set.range (fun z => b + L (φ (population z)))).ncard := by
  rw [← forest_iff] at test
  exact (test _ ((admissible L b).mpr h)).trans_eq (kernel_card L b (φ ∘ population)).symm

/-- Adding a direction fails exactly if the enlarged kernel contains
a forbidden difference with a nonzero coefficient on that direction. -/
theorem sumset {D : Set V} {K : Submodule F V} (s : Safe D K) (v : V) :
    v ∈ blocked D K ↔ ∃ a : F, a ≠ 0 ∧ ∃ x ∈ K, x + a • v ∈ D := by
  constructor
  · intro h
    change ¬ ∀ d ∈ D, d ∉ K ⊔ F ∙ v at h
    push Not at h
    obtain ⟨d,hd,m⟩ := h
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp m
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hy
    exact ⟨a,fun e => s _ hd (by simpa [e]),x,hx,hd⟩
  · rintro ⟨a,_,x,hx,hd⟩ h
    exact h _ hd (Submodule.mem_sup.mpr ⟨x,hx,_,mem_span_singleton.mpr ⟨a,rfl⟩,rfl⟩)

end Mettapedia.Combinatorics.WitnessRigidity.Choice
