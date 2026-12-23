import Mettapedia.Cybernetics.DistinctionCalculus.GradedChoice

/-!
# Matching certificates at the least expansion allowance
-/

noncomputable section
namespace Mettapedia.Cybernetics.DistinctionCalculus.Tolerance

open Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
open Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Finset
open scoped Classical
variable {X Y : Type*} {a : Tolerance X} {b : Tolerance Y} {δ : ℚ}
  {R : X → Y → Prop} {f : X → Y} {g : Y → X}


/-- A feasible choice rule and, for positive cost, a matching lower certificate. -/
structure GradeCertificate (a : Tolerance X) (b : Tolerance Y)
    (R : X → Y → Prop) (δ : ℚ) : Prop where
  nonnegative : 0 ≤ δ
  upper : a.Selectable b R δ
  lower : 0 < δ → ∃ g : Y → X, (∀ y, ¬ R (g y) y) ∧
    ∀ y v, g y ≠ g v → a.distance (g y) (g v) + δ ≤ b.distance y v

theorem GradeCertificate.optimal [Finite Y] [Nonempty Y]
    (h : GradeCertificate a b R δ) {ε : ℚ} (hε : 0 ≤ ε) :
    a.Selectable b R ε ↔ δ ≤ ε := by
  constructor
  · rintro ⟨f,hf⟩
    by_contra! hlt
    obtain ⟨g,hg,hb⟩ := h.lower (hε.trans_lt hlt)
    apply excluded ((rule_grade hε).mpr hf) (g := g)
    refine ⟨hg,?_⟩
    intro y v
    by_cases h : g y = g v
    · exact Or.inl h
    exact Or.inr (lt_of_lt_of_le (add_lt_add_right hlt _) (hb y v h))
  intro hle
  obtain ⟨f,hf,ha⟩ := h.upper
  exact ⟨f,hf,fun x u => (ha x u).trans (add_le_add_right hle _)⟩

theorem finite_scale [Finite Y] [Nonempty Y]
    (ha : Hierarchy a.distance) (hb : Hierarchy b.distance)
    (hR : ∀ x, ∃ y, R x y)
    (s : Finset ℚ) (hs : ∀ x u y v, b.distance y v - a.distance x u ∈ s) :
    ∃ δ, δ ≤ 1 ∧ GradeCertificate a b R δ := by
  let t : Finset ℚ := insert 0 (insert 1 s)
  let prices := t.filter (fun r => 0 ≤ r ∧ a.Selectable b R r)
  have one : (1 : ℚ) ∈ prices := by
    choose f hf using hR
    refine mem_filter.mpr ⟨by simp [t],zero_le_one,f,hf,?_⟩
    intro x u
    exact (b.distance_bounded _ _).trans (le_add_of_nonneg_left (a.distance_nonnegative _ _))
  obtain ⟨δ,hδ,hl⟩ := exists_min_image prices id ⟨1,one⟩
  obtain ⟨_,h₀,hw⟩ := mem_filter.mp hδ
  refine ⟨δ,hl 1 one,h₀,hw,?_⟩
  intro hpos
  let earlier := t.filter (· < δ)
  have zero : (0 : ℚ) ∈ earlier := mem_filter.mpr ⟨by simp [t],hpos⟩
  obtain ⟨ε,hε,he⟩ := exists_max_image earlier id ⟨0,zero⟩
  obtain ⟨het,helt⟩ := mem_filter.mp hε
  have hh : ¬ a.Selectable b R ε := fun hh =>
    helt.not_ge (hl ε (mem_filter.mpr ⟨het,he 0 zero,hh⟩))
  obtain ⟨g,hg,hc⟩ := not_not.mp
    (mt (grade_alternative (he 0 zero) (cuts (allowance_hierarchy ha ε) hb)).mpr hh)
  refine ⟨g,hg,?_⟩
  intro y v hn
  by_contra! hbad
  have hle : b.distance y v - a.distance (g y) (g v) ≤ ε :=
    he _ (mem_filter.mpr ⟨by simp [t,hs],by linarith⟩)
  have lt := (hc y v).resolve_left hn
  exact lt.not_ge (sub_le_iff_le_add'.mp hle)

theorem optimal_grade [Finite X] [Finite Y] [Nonempty Y]
    (ha : Hierarchy a.distance) (hb : Hierarchy b.distance) (hR : ∀ x, ∃ y, R x y) :
    ∃ δ, δ ≤ 1 ∧ GradeCertificate a b R δ := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let diff (z : X × X × Y × Y) := b.distance z.2.2.1 z.2.2.2 - a.distance z.1 z.2.1
  exact finite_scale ha hb hR (univ.image diff) (fun x u y v =>
    mem_image.mpr ⟨(x,u,y,v),mem_univ _,rfl⟩)

end Mettapedia.Cybernetics.DistinctionCalculus.Tolerance
