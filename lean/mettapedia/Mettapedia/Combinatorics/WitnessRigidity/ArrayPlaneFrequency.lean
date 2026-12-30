import Mettapedia.Combinatorics.WitnessRigidity.ArrayPlaneOrbit

/-!
# Transitive point symmetries control each marginal of the selected family
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayPlane
open Finset Nibble Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}

variable {d s m q w u' : ℕ} {α β γ : ℝ}


variable {G A I : Type} [Fintype G] [Fintype A] [AddGroup G]
variable {P : Finset A} {f : G → A → A}

omit [Fintype G] [Fintype A] in
theorem Stable.compare (hs : Stable f P) (hi : ∀ t, Function.Injective (f t))
    (W : A → Finset G) (hw : ∀ t a x, x ∈ W a → t+x ∈ W (f t a)) (x y : G) :
    (P.filter (fun a => x ∈ W a)).card ≤ (P.filter (fun a => y ∈ W a)).card := by
  apply card_le_card_of_injOn (f (y-x)) _ (hi _).injOn
  intro a ha
  obtain ⟨ha,hx⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hs _ _ ha,by simpa using hw (y-x) a x hx⟩

omit [Fintype A] in
theorem Stable.total (hs : Stable f P) (hi : ∀ t, Function.Injective (f t))
    (W : A → Finset G) (hw : ∀ t a x, x ∈ W a → t+x ∈ W (f t a))
    (hc : ∀ a, (W a).card = m) (x : G) :
    Fintype.card G * (P.filter (fun a => x ∈ W a)).card ≤ P.card*m := by
  calc
    _ = ∑ _y : G, (P.filter (fun a => x ∈ W a)).card := by simp
    _ ≤ ∑ y : G, (P.filter (fun a => y ∈ W a)).card :=
      sum_le_sum fun y _ => hs.compare hi W hw x y
    _ = ∑ a ∈ P, (W a).card := by
      simp_rw [card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => by simp
    _ = P.card*m := by simp [hc]

variable [Fintype I]

omit [Fintype A] in
theorem Stable.load (hs : Stable f P) (hi : ∀ t, Function.Injective (f t))
    (W : A → Finset G) (hw : ∀ t a x, x ∈ W a → t+x ∈ W (f t a))
    (hc : ∀ a, (W a).card = m)
    (b : I ↪ ↥P) (x : G) :
    Fintype.card G * (univ.filter (fun i => x ∈ W (b i).val)).card ≤ P.card*m := by
  apply le_trans _ (hs.total hi W hw hc x)
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fun i => (b i).val)
  · intro i hi
    exact mem_filter.mpr ⟨(b i).property,(mem_filter.mp hi).2⟩
  exact (Subtype.val_injective.comp b.injective).injOn

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayPlane
