import Mettapedia.Combinatorics.WitnessRigidity.Covariance
import Mettapedia.Combinatorics.WitnessRigidity.Affine

/-!
# Rank one below three halves

An affine form is centered when its weighted average vanishes separately
over each assignment on the pivot. Work over the ternary field. If the
support is smaller than three halves of the minimum, the restrictions of
all centered affine forms to the support are proportional.

The proof uses the four directions in a ternary plane. A nontrivial
direction consumes at least a quarter of the pivot cells in its second
moment. Two such directions must interact on a double cell. The two
products gh and (g+h)(g-h) cannot both interact at the same double.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y y x z : Finset ι}
variable {f g h : Finset ι → F} {i j : ι}

/-- Strictly below three halves of the minimum at this pivot. -/
def Thin (f : Finset ι → F) (Y : Finset ι) : Prop := 2 * weight f < 3 * 2^Y.card

/-- An affine observable orthogonal to functions of the observed bits. -/
structure Centered (f : Finset ι → F) (Y : Finset ι) (g : Finset ι → F) : Prop where
  linear : LinearForm g
  zero : ∀ y ⊆ Y, face (fun x => f x * g x) Y y = 0

def Live (f g : Finset ι → F) : Prop := ∃ x, f x ≠ 0 ∧ g x ≠ 0

/-- Unnormalized conditional bilinear form. -/
def pairing (f : Finset ι → F) (Y : Finset ι) (g h : Finset ι → F) :
    Finset ι → F := face (fun x => f x * g x * h x) Y

omit [Fintype ι] [DecidableEq ι] in
theorem not_live (hl : ¬ Live f g) (hx : f x ≠ 0) : g x = 0 := by
  by_contra hn
  exact hl ⟨x,hx,hn⟩

theorem Centered.sub (hg : Centered f Y g) (hh : Centered f Y h) :
    Centered f Y (fun x => g x - h x) := by
  refine ⟨hg.linear.sub hh.linear, ?_⟩
  intro y hy
  simp only [face, mul_sub, sum_sub_distrib]
  exact sub_eq_zero.mpr ((hg.zero y hy).trans (hh.zero y hy).symm)

theorem Centered.add (hg : Centered f Y g) (hh : Centered f Y h) :
    Centered f Y (fun x => g x + h x) := by
  constructor
  · obtain ⟨a,b,e⟩ := hg.linear
    obtain ⟨c,d,k⟩ := hh.linear
    exact ⟨a+c, fun i => b i+d i, by intro x; dsimp; rw [e,k,sum_add_distrib]; ring⟩
  intro y hy
  simp only [face, mul_add, sum_add_distrib]
  change face (fun x => f x * g x) Y y + face (fun x => f x * h x) Y y = 0
  rw [hg.zero y hy, hh.zero y hy, add_zero]

theorem pairing_sum (f : Finset ι → F) (Y y : Finset ι) (g h : Finset ι → F) :
    pairing f Y g h y = ∑ x ∈ cell f Y y, f x * (g x * h x) := by
  unfold pairing
  simp_rw [mul_assoc]
  exact face_mul ..

theorem Pivot.pairing_lower (p : Pivot f Y) (hg : Centered f Y g) (hh : Centered f Y h)
    (hu : 0 < weight (pairing f Y g h)) : 2^Y.card ≤ 4 * weight (pairing f Y g h) := by
  have v := ((p.lower.mul_linear hg.linear).mul_linear hh.linear).project Y
  have hv := v.minimum hu
  have := pow_pred Y.card
  have := pow_pred (Y.card - 1)
  unfold pairing at *
  omega

theorem Pivot.double_sign (p : Pivot f Y) (hy : y ⊆ Y)
    (e : cell f Y y = {x,z}) (ne : x ≠ z) : f x = f z := by
  have hx : f x ≠ 0 := (mem_cell.mp (show x ∈ cell f Y y by simp [e])).1
  have hz : f z ≠ 0 := (mem_cell.mp (show z ∈ cell f Y y by simp [e])).1
  have hs := p.face_ne hy
  rw [face_eq_sum, e, sum_pair ne] at hs
  exact (show ∀ a b : F, a ≠ 0 → b ≠ 0 → a+b ≠ 0 → a=b by decide) _ _ hx hz hs

theorem Centered.single (hg : Centered f Y g) (hy : y ⊆ Y) (e : cell f Y y = {x}) :
    g x = 0 := by
  have h := hg.zero y hy
  rw [face_mul, e, sum_singleton] at h
  exact (mul_eq_zero.mp h).resolve_left (mem_cell.mp (show x ∈ cell f Y y by simp [e])).1

theorem Centered.double (hg : Centered f Y g) (p : Pivot f Y) (hy : y ⊆ Y)
    (e : cell f Y y = {x,z}) (ne : x ≠ z) : g z = -g x := by
  have h := hg.zero y hy
  rw [face_mul, e, sum_pair ne, p.double_sign hy e ne, ← mul_add] at h
  have hz : f z ≠ 0 := (mem_cell.mp (show z ∈ cell f Y y by simp [e])).1
  exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp h).resolve_left hz)

theorem Centered.pairing_double (hg : Centered f Y g) (hh : Centered f Y h) (p : Pivot f Y)
    (hy : y ⊆ Y) (e : cell f Y y = {x,z}) (ne : x ≠ z) :
    pairing f Y g h y = face f Y y * (g x * h x) := by
  rw [pairing_sum, face_eq_sum, e, sum_pair ne, sum_pair ne,
    hg.double p hy e ne, hh.double p hy e ne, neg_mul_neg, add_mul]

theorem Centered.pairing_single (hg : Centered f Y g) (hy : y ⊆ Y)
    (hc : (cell f Y y).card = 1) (h : Finset ι → F) : pairing f Y g h y = 0 := by
  obtain ⟨x,e⟩ := card_eq_one.mp hc
  rw [pairing_sum, e, sum_singleton, hg.single hy e, zero_mul, mul_zero]

theorem Pivot.self_live (p : Pivot f Y) (t : Thin f Y) (hg : Centered f Y g) (lg : Live f g) :
    0 < weight (pairing f Y g g) := by
  by_contra hn
  let k := fun x => f x * g x
  have bound (z : Finset ι) (hz : z ∈ Y.powerset) :
      (cell k Y z).card + 1 ≤ (cell f Y z).card := by
    have hs : cell k Y z ⊆ cell f Y z := by
      intro a ha
      obtain ⟨hu,he⟩ := mem_cell.mp ha
      exact mem_cell.mpr ⟨fun h₀ => hu (by simp [k,h₀]), he⟩
    by_contra! hle
    have eq := eq_of_subset_of_card_le hs (by omega)
    have he (a) (ha : a ∈ cell f Y z) : g a * g a = 1 := by
      rw [← eq] at ha
      have ne : g a ≠ 0 := fun h₀ => (mem_cell.mp ha).1 (by simp [k,h₀])
      exact (show ∀ u : F, u ≠ 0 → u*u = 1 by decide) _ ne
    apply hn
    rw [weight_pos]
    refine ⟨z, ?_⟩
    rw [pairing_sum, sum_congr rfl (g := f) (fun a ha => by rw [he a ha, mul_one]),
      ← face_eq_sum]
    exact p.face_ne (mem_powerset.mp hz)
  have hc := sum_le_sum bound
  rw [sum_add_distrib, sum_cell_card, sum_cell_card, sum_const_nat (m := 1) (fun _ _ => rfl),
    card_powerset] at hc
  obtain ⟨u,hu,gu⟩ := lg
  have hk : 0 < weight k := weight_pos.mpr ⟨u, mul_ne_zero hu gu⟩
  have := (p.lower.mul_linear hg.linear).minimum hk
  have := pow_pred Y.card
  unfold Thin at t
  unfold k at hc
  omega

/-- Two nonzero pairings must be simultaneously nonzero on some double fibre. -/
theorem Pivot.common_double {g' h' : Finset ι → F} (p : Pivot f Y) (t : Thin f Y)
    (hg : Centered f Y g) (hh : Centered f Y h) (hg' : Centered f Y g') (hh' : Centered f Y h')
    (ha : 0 < weight (pairing f Y g h)) (hb : 0 < weight (pairing f Y g' h')) :
    ∃ y ⊆ Y, (cell f Y y).card = 2 ∧ pairing f Y g h y ≠ 0 ∧ pairing f Y g' h' y ≠ 0 := by
  by_contra! hn
  have cap (u) (hu : u ∈ Y.powerset) :
      (if pairing f Y g h u ≠ 0 then 1 else 0 : ℕ) +
      (if pairing f Y g' h' u ≠ 0 then 1 else 0 : ℕ) + 1 ≤ (cell f Y u).card := by
    have hy := mem_powerset.mp hu
    have hc := card_pos.mpr (p.nonempty hy)
    specialize hn u hy
    by_cases h₁ : (cell f Y u).card = 1
    · simp [hg.pairing_single hy h₁, hg'.pairing_single hy h₁, h₁]
    split_ifs with h₂ h₃
    · have h₄ : (cell f Y u).card ≠ 2 := fun e => h₃ (hn e h₂)
      omega
    all_goals omega
  have hc := sum_le_sum cap
  rw [sum_add_distrib, sum_add_distrib, sum_cell_card, sum_const_nat (m := 1) (fun _ _ => rfl),
    card_powerset, sum_presence (pairing f Y g h) Y (fun _ he => face_zero_outside _ he),
    sum_presence (pairing f Y g' h') Y (fun _ he => face_zero_outside _ he)] at hc
  have := p.pairing_lower hg hh ha
  have := p.pairing_lower hg' hh' hb
  unfold Thin at t
  omega

theorem Pivot.mixed_live (p : Pivot f Y) (t : Thin f Y)
    (hg : Centered f Y g) (hh : Centered f Y h) (lg : Live f g) (lh : Live f h) :
    0 < weight (pairing f Y g h) := by
  obtain ⟨u,hu,hc,ha,hb⟩ := p.common_double t hg hg hh hh
    (p.self_live t hg lg) (p.self_live t hh lh)
  obtain ⟨a,b,ne,e⟩ := card_eq_two.mp hc
  rw [hg.pairing_double hg p hu e ne] at ha
  rw [hh.pairing_double hh p hu e ne] at hb
  have ag : g a ≠ 0 := fun h₀ => ha (by rw [h₀,zero_mul,mul_zero])
  have ah : h a ≠ 0 := fun h₀ => hb (by rw [h₀,zero_mul,mul_zero])
  refine weight_pos.mpr ⟨u, ?_⟩
  rw [hg.pairing_double hh p hu e ne]
  exact mul_ne_zero (p.face_ne hu) (mul_ne_zero ag ah)

/-- Rank at most one for restrictions of the space of centered affine forms. -/
theorem Pivot.rank_one (p : Pivot f Y) (t : Thin f Y)
    (hg : Centered f Y g) (hh : Centered f Y h) (lg : Live f g) (lh : Live f h) :
    (∀ x, f x ≠ 0 → g x = h x) ∨ (∀ x, f x ≠ 0 → g x = -h x) := by
  by_cases ls : Live f (fun x => g x - h x)
  · by_cases la : Live f (fun x => g x + h x)
    · obtain ⟨u,hu,hc,ha,hb⟩ := p.common_double t hg hh (hg.add hh) (hg.sub hh)
        (p.mixed_live t hg hh lg lh) (p.mixed_live t (hg.add hh) (hg.sub hh) la ls)
      obtain ⟨a,b,ne,e⟩ := card_eq_two.mp hc
      rw [hg.pairing_double hh p hu e ne] at ha
      rw [(hg.add hh).pairing_double (hg.sub hh) p hu e ne] at hb
      have ag : g a ≠ 0 := fun h₀ => ha (by rw [h₀,zero_mul,mul_zero])
      have ah : h a ≠ 0 := fun h₀ => ha (by rw [h₀,mul_zero,mul_zero])
      exfalso
      apply hb
      rcases slope_sign _ _ ag ah with he|he <;> simp [he]
    · exact Or.inr fun x hx => eq_neg_of_add_eq_zero_left (not_live la hx)
  · exact Or.inl fun x hx => sub_eq_zero.mp (not_live ls hx)

end Mettapedia.Combinatorics.WitnessRigidity
