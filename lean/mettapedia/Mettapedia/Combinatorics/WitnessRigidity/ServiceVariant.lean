import Mettapedia.Combinatorics.WitnessRigidity.ServiceMixed

/-!
# Price detection for shared and separately edited product columns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z : Type*} [Fintype X] [Fintype Z] {n m : ℕ}
variable {R S : X → Z → Prop} {r : X → ℚ} {w : Z → ℚ} {P : X → Z → ℚ} {k : ℚ}

theorem shared_pattern (h : Profile ask (offers R) r w) (ha : Allocation ask (offers R) w P)
    (S : X → Z → Prop) (hk : 0 ≤ k) (G : Finset Z) :
    Better (joint n R) (joint n (shared R S G)) k ↔
      Pattern (arrows P R) (arrows P S) w k (fun _ : Fin n => G) := by
  rw [better_iff (joint_profile h n) (joint_allocation ha n)
    (show joint n R ≤ joint n (shared R S G) from fun _ _ he i => Or.inl (he i)) hk]
  let T (u v : Z) := arrows P R u v ∨ v ∈ G ∧ arrows P S u v
  have he : Arrow (independent n P) ask (offers (joint n (shared R S G))) =
      fun a b => ∀ i, T (a i) (b i) :=
    variant_arrows (S := S) ha (fun (b : Fin n → Z) i => b i ∈ G)
  unfold Crosses Reach
  rw [he]
  constructor
  · rintro ⟨a,b,ha₀,hb₀,hp⟩
    refine ⟨a,b,ha₀,hb₀,?_⟩
    clear hb₀
    induction hp with
    | refl => exact fun _ => Relation.ReflTransGen.refl
    | tail _ hl ih => exact fun i => Relation.ReflTransGen.tail (ih i) (hl i)
  rintro ⟨a,b,ha₀,hb₀,hp⟩
  have hw (i) : T (a i) (a i) := Or.inl (old_wait ha _ (h.factor_pos (hk.trans_lt ha₀) i))
  exact ⟨a,b,ha₀,hb₀,synchronize (fun _ _ h => h) hw hp⟩

def Indexed (R S : X → Z → Prop) (k : ℚ) (n m : ℕ) :=
  ∃ σ : Policy n Z, (edits σ).card ≤ m ∧ Better (joint n R) (mixed R S σ) k

def SharedCost (R S : X → Z → Prop) (k : ℚ) (n m : ℕ) :=
  ∃ G : Finset Z, G.card ≤ m ∧ Better (joint n R) (joint n (shared R S G)) k

theorem indexed_iff (h : Profile ask (offers R) r w) (ha : Allocation ask (offers R) w P)
    (S : X → Z → Prop) (hk : 0 ≤ k) :
    Indexed R S k n m ↔ Affordable (arrows P R) (arrows P S) w k n m := by
  unfold Indexed Affordable
  simp_rw [mixed_iff h ha S hk]

theorem shared_cost_iff (h : Profile ask (offers R) r w) (ha : Allocation ask (offers R) w P)
    (S : X → Z → Prop) (hk : 0 ≤ k) :
    SharedCost R S k n m ↔ GlobalCost (arrows P R) (arrows P S) w k n m := by
  unfold SharedCost GlobalCost
  simp_rw [shared_pattern h ha S hk]

theorem has_prices (hr : ∀ x, ∃ z, R x z) :
    ∃ r w P, Profile ask (offers R) r w ∧ Allocation ask (offers R) w P := by
  obtain ⟨r,w,h⟩ := (profile_iff (d := ask) (s := offers R)).mpr
    (by simpa only [offered] using hr)
  obtain ⟨P,hP⟩ := h.allocation
  exact ⟨r,w,P,h,hP⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
