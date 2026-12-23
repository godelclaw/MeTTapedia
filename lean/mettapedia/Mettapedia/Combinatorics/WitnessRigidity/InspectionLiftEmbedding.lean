import Mettapedia.Combinatorics.WitnessRigidity.InspectionLiftCapacity

/-!
# An unavoidable incidence matrix inside every verifier with a small opposing count
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W] {A : I → Type*}
variable {p : X → ℝ} {q : Y → ℝ} {f : X → ∀ i, A i} {g : Y → ∀ i, A i}
variable {t : (∀ i, A i) → W → Finset I} {w : (∀ i, A i) → W → ℝ}
variable {k r : ℕ}
variable {V : (∀ i, A i) → W → Prop}
open CompletionMoment
variable {x : X} {b : ℕ}
variable [DecidableEq W]
omit [DecidableEq W] in
theorem embedding (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (ht : Local t (unit V)) (hn : ¬ Exposes p q f g t (unit V) k)
    (hx : 0 < p x) (hd : mass p f (f x) ≠ mass q g (f x))
    (hb : ∀ y, 0 < q y → weak V (g y) ≤ k) :
    ∃ e : ↥((successes V (f x)).powersetCard k) ↪ I,
      ∀ s a, V (f x) a → (e s ∈ t (f x) a ↔ a ∉ s.val) := by
  let S := (successes V (f x)).powersetCard k
  choose e he using fun s : S => every_subset hp hq h ht hn hx hd hb s.property
  have hi : Function.Injective e := by
    intro s u hsu
    exact Subtype.ext ((he s).symm.trans ((congrArg (survivors t V (f x)) hsu).trans (he u)))
  refine ⟨⟨e,hi⟩,fun s a ha => ?_⟩
  change e s ∈ t (f x) a ↔ a ∉ s.val
  rw [← he s]
  simp [survivors,successes,ha]

omit [DecidableEq W] in
theorem rigid (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (ht : Local t (unit V)) (hn : ¬ Exposes p q f g t (unit V) k)
    (hx : 0 < p x) (hd : mass p f (f x) ≠ mass q g (f x))
    (hb : ∀ y, 0 < q y → weak V (g y) ≤ k)
    (hc : Fintype.card I = (weak V (f x)).choose k) :
    ∃ e : ↥((successes V (f x)).powersetCard k) ≃ I,
      ∀ s a, V (f x) a → (e s ∈ t (f x) a ↔ a ∉ s.val) := by
  obtain ⟨e,he⟩ := embedding hp hq h ht hn hx hd hb
  have hc' : Fintype.card ↥((successes V (f x)).powersetCard k) = Fintype.card I := by
    rw [Fintype.card_coe,card_powersetCard,hc]; rfl
  exact ⟨Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr
    ⟨e.injective,hc'⟩),he⟩

theorem conjunction (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (ht : Local t (unit V)) (hn : ¬ Exposes p q f g t (unit V) k)
    (hx : 0 < p x) (hd : mass p f (f x) ≠ mass q g (f x))
    (hb : ∀ y, 0 < q y → weak V (g y) ≤ k)
    {u : Finset W} (hu : u ⊆ successes V (f x)) :
    (weak V (f x) - u.card).choose k ≤ (common t (f x) u).card := by
  have he : (successes V (f x) \ u).powersetCard k ⊆
      (common t (f x) u).image (survivors t V (f x)) := by
    intro s hs
    obtain ⟨hm,hc⟩ := mem_powersetCard.mp hs
    obtain ⟨i,hi⟩ := every_subset hp hq h ht hn hx hd hb
      (mem_powersetCard.mpr ⟨hm.trans sdiff_subset,hc⟩)
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,fun j hj => ?_⟩,hi⟩
    by_contra hh
    have hh' : j ∈ s := hi ▸ mem_filter.mpr ⟨hu hj,hh⟩
    exact (mem_sdiff.mp (hm hh')).2 hj
  have hh := (card_le_card he).trans card_image_le
  rw [card_powersetCard,card_sdiff_of_subset hu] at hh
  exact hh

end Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
