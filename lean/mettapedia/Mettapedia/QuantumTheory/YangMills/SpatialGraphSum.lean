import Mettapedia.QuantumTheory.YangMills.WilsonPeriodCovariance
import Mettapedia.QuantumTheory.YangMills.WilsonBoundaryResponse

/-!
# Weighted sums of spatial graphs

Edges have their own labels, so parallel lines and loops need no conventions.
On deleting a longest edge, distribute the decay left after weighting to
every remaining edge. If no single deletion disconnects the graph, the
resulting summable kernels can be integrated one vertex at a time.
-/

noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SpatialGraphSum

variable {V E X : Type*} [DecidableEq E] [Fintype V] [Fintype X]

/-- Every component meets the pins, expressed by the cut criterion. -/
def Reaches (u v : E → V) (edges : Finset E) (pins : Finset V) : Prop :=
  ∀ A : Finset V, pins ⊆ A → A ≠ univ → ∃ e ∈ edges,
    (u e ∈ A ∧ v e ∉ A) ∨ (v e ∈ A ∧ u e ∉ A)

def fiber (pins : Finset V) (b : V → X) : Finset (V → X) :=
  univ.filter (fun x => ∀ i ∈ pins, x i = b i)

/-- A bound for several fixed values, with one row cost per unpinned vertex. -/
theorem sum_pinned (u v : E → V) (K : X → X → ℝ)
    (hs : ∀ a b, K a b = K b a) (hp : ∀ a b, 0 ≤ K a b) (hu : ∀ a b, K a b ≤ 1)
    {B : ℝ} (hb : 0 ≤ B) (hrow : ∀ a, ∑ z, K a z ≤ B)
    (edges : Finset E) (pins : Finset V) (b : V → X) (hc : Reaches u v edges pins) :
    ∑ x ∈ fiber pins b, ∏ e ∈ edges, K (x (u e)) (x (v e)) ≤
      B ^ (Fintype.card V - pins.card) := by
  induction edges using Finset.strongInductionOn generalizing pins b with
  | _ edges ih =>
    by_cases h : pins = univ
    · subst pins
      have hh : fiber univ b = {b} := by
        ext x
        simp [fiber, funext_iff]
      rw [hh, sum_singleton, card_univ, tsub_self, pow_zero]
      exact prod_le_one₀ (fun _ _ => hp _ _) (fun _ _ => hu _ _)
    obtain ⟨e, he, he'⟩ := hc pins (Subset.refl _) h
    obtain ⟨i, j, hi, hj, hu', hjk⟩ :
        ∃ i j, i ∈ pins ∧ j ∉ pins ∧ (u e ∈ insert j pins ∧ v e ∈ insert j pins) ∧
          ∀ x : V → X, K (x (u e)) (x (v e)) = K (x i) (x j) := by
      rcases he' with he' | he'
      · exact ⟨u e, v e, he'.1, he'.2, ⟨mem_insert_of_mem he'.1, mem_insert_self _ _⟩, fun _ => rfl⟩
      · exact ⟨v e, u e, he'.1, he'.2, ⟨mem_insert_self _ _, mem_insert_of_mem he'.1⟩, fun _ => hs _ _⟩
    have hnext : Reaches u v (edges.erase e) (insert j pins) := by
      intro A hA hn
      obtain ⟨a, ha, ha'⟩ := hc A ((subset_insert _ _).trans hA) hn
      have hne : a ≠ e := by
        rintro rfl
        exact ha'.elim (fun k => k.2 (hA hu'.2)) (fun k => k.2 (hA hu'.1))
      exact ⟨a, mem_erase.mpr ⟨hne, ha⟩, ha'⟩
    let d := Fintype.card V - (insert j pins).card
    have hd : Fintype.card V - pins.card = d + 1 := by
      have h₁ := card_le_univ (insert j pins)
      unfold d
      rw [card_insert_of_notMem hj] at h₁ ⊢
      omega
    rw [hd, pow_succ', ← sum_fiberwise (fiber pins b) (fun x => x j)]
    calc
      _ ≤ ∑ z : X, K (b i) z * B ^ d := by
        apply sum_le_sum
        intro z _
        have hh : {x ∈ fiber pins b | x j = z} = fiber (insert j pins) (Function.update b j z) := by
          ext x
          simp only [fiber, mem_filter, mem_univ, true_and, forall_mem_insert, Function.update_self]
          have heq (k) (hk : k ∈ pins) : Function.update b j z k = b k :=
            Function.update_of_ne (by rintro rfl; contradiction) _ _
          exact ⟨fun ⟨a,c⟩ => ⟨c, fun k hk => (a k hk).trans (heq k hk).symm⟩,
            fun ⟨c,a⟩ => ⟨fun k hk => (a k hk).trans (heq k hk), c⟩⟩
        refine le_trans ?_ (mul_le_mul_of_nonneg_left
          (ih (edges.erase e) (erase_ssubset he) _ (Function.update b j z) hnext) (hp (b i) z))
        rw [← hh, mul_sum]
        apply sum_le_sum
        intro x hx
        have hpin := (mem_filter.mp (mem_filter.mp hx).1).2 i hi
        rw [← mul_prod_erase _ _ he, hjk x, hpin, (mem_filter.mp hx).2]
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hrow _) (pow_nonneg hb _)

/-- Removing the longest line and assigning a fraction of its spare powers
to each other line. This inequality is pointwise in every placement. -/
theorem remove_longest (edges : Finset E) (r : E → ℝ) (hr : ∀ i, 1 ≤ r i)
    {d s δ : ℝ} (hδ : 0 ≤ δ) {e : E} (he : e ∈ edges)
    (hmax : ∀ i ∈ edges, r i ≤ r e) (hpay : s + δ * (edges.card - 1 : ℕ) ≤ d) :
    r e ^ s * ∏ i ∈ edges, r i ^ (-d) ≤ ∏ i ∈ edges.erase e, r i ^ (-d-δ) := by
  have hp (i) : 0 < r i := zero_lt_one.trans_le (hr i)
  rw [← mul_prod_erase edges _ he, ← mul_assoc, ← Real.rpow_add (hp _)]
  simp_rw [sub_eq_add_neg, Real.rpow_add (hp _) (-d) (-δ)]
  rw [prod_mul_distrib, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => (Real.rpow_pos_of_pos (hp i) _).le)
  calc
    _ ≤ r e ^ (-δ * ↑(edges.erase e).card) := by
      apply Real.rpow_le_rpow_of_exponent_le (hr e)
      rw [card_erase_of_mem he, neg_mul]
      linarith
    _ = ∏ _i ∈ edges.erase e, r e ^ (-δ) := by
      rw [prod_const, Real.rpow_mul_natCast (hp _).le]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => (Real.rpow_pos_of_pos (hp _) _).le)
      (fun i hi => Real.rpow_le_rpow_of_nonpos (hp i)
        (hmax _ (mem_of_mem_erase hi)) (neg_nonpos.mpr hδ))

/-- Uniform in the site space. The weight may include the total length of a
spanning tree to power s, bounding each tree edge by the longest edge.
The extra exponent δ is needed only in a single spatial row. -/
theorem bridgeless (u v : E → V) (edges : Finset E) (hne : edges.Nonempty)
    (pins : Finset V) (b : V → X) (hc : ∀ e ∈ edges, Reaches u v (edges.erase e) pins)
    (r : X → X → ℝ) (hr : ∀ a z, 1 ≤ r a z) (hsym : ∀ a z, r a z = r z a)
    {d s δ B A : ℝ} (hd : 0 ≤ d) (hδ : 0 ≤ δ) (hpay : s + δ * (edges.card - 1 : ℕ) ≤ d)
    (hb : 0 ≤ B) (hrow : ∀ a, ∑ z, r a z ^ (-d-δ) ≤ B)
    (W : (V → X) → ℝ) (ha : 0 ≤ A)
    (hw : ∀ x e, e ∈ edges → (∀ i ∈ edges, r (x (u i)) (x (v i)) ≤ r (x (u e)) (x (v e))) →
      W x ≤ A * r (x (u e)) (x (v e)) ^ s) :
    ∑ x ∈ fiber pins b, W x * ∏ i ∈ edges, r (x (u i)) (x (v i)) ^ (-d) ≤
      A * edges.card * B ^ (Fintype.card V - pins.card) := by
  have hp (a z) : 0 < r a z := zero_lt_one.trans_le (hr a z)
  let K := fun a z => r a z ^ (-d-δ)
  have kp (a z) : 0 ≤ K a z := (Real.rpow_pos_of_pos (hp _ _) _).le
  have ku (a z) : K a z ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (hr a z) (by linarith)
  have ks (a z) : K a z = K z a := by unfold K; rw [hsym a z]
  calc
    _ ≤ ∑ x ∈ fiber pins b, A * ∑ e ∈ edges, ∏ i ∈ edges.erase e, K (x (u i)) (x (v i)) := by
      apply sum_le_sum
      intro x _
      let t := fun i => r (x (u i)) (x (v i))
      obtain ⟨e, he, hm⟩ := exists_max_image edges t hne
      refine (mul_le_mul_of_nonneg_right (hw x e he hm)
        (prod_nonneg fun i _ => (Real.rpow_pos_of_pos (hp _ _) _).le)).trans ?_
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ ha
      refine (remove_longest edges t (fun i => hr _ _) hδ he hm hpay).trans ?_
      exact single_le_sum (f := fun a => ∏ i ∈ edges.erase a, K (x (u i)) (x (v i)))
        (fun a _ => prod_nonneg (fun _ _ => kp _ _)) he
    _ ≤ _ := by
      rw [← mul_sum, sum_comm, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ ha
      refine (sum_le_sum (s := edges) (fun e he =>
        sum_pinned u v K ks kp ku hb hrow _ pins b (hc e he))).trans ?_
      simp [nsmul_eq_mul]

section FourDimensions

open StrongCouplingCrossing WilsonPeriodCovariance WilsonBoundaryResponse

variable {n : ℕ}

theorem summable_row (p : Plaquette 4 n) {δ : ℝ} (hδ : 0 < δ) :
    ∑ q, radius p q ^ ((-4 : ℝ) - δ) ≤ rowConstant (4 - δ) := by
  have h := weighted_row p (s := 4-δ) (C := 1) (by linarith) zero_le_one
    (fun q => 1 / radius p q ^ 8) (fun q => by rw [abs_of_pos (by have := radius_pos p q; positivity)])
  rw [one_mul] at h
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro q _
  have hr := radius_pos p q
  rw [abs_of_pos (by positivity), show (-4:ℝ)-δ = 4-δ-((8:ℕ):ℝ) by norm_num; ring,
    Real.rpow_sub_natCast hr.ne']
  ring

def treeWeight (s : ℝ) (p q t : Plaquette 4 n) :=
  (1 + threeTreeLength (linkAt p 0) (linkAt q 0) (linkAt t 0)) ^ s

private def following (i : Fin 3) : Fin 3 := i + 1

private theorem triangle_connected :
    ∀ e ∈ (univ : Finset (Fin 3)), Reaches id following (univ.erase e) {0} := by
  intro e _ A h hne
  have h0 : (0 : Fin 3) ∈ A := h (mem_singleton_self _)
  have hc : (1 : Fin 3) ∉ A ∨ (2 : Fin 3) ∉ A := by
    by_contra! h'
    exact hne (eq_univ_iff_forall.mpr fun i => by fin_cases i <;> simp [h0,h'.1,h'.2])
  fin_cases e <;> simp only [mem_erase, mem_univ, and_true, id_eq] <;> (
    by_cases h1 : (1 : Fin 3) ∈ A <;> by_cases h2 : (2 : Fin 3) ∈ A <;>
      first
      | exact ⟨0, by decide, Or.inl ⟨h0,h1⟩⟩
      | exact ⟨2, by decide, Or.inr ⟨h0,h2⟩⟩
      | exact ⟨1, by decide, Or.inl ⟨h1,h2⟩⟩
      | exact ⟨1, by decide, Or.inr ⟨h2,h1⟩⟩
      | tauto)

private lemma fiber_three (p : X) (f : (Fin 3 → X) → ℝ) :
    ∑ x ∈ fiber {0} (fun _ => p), f x = ∑ q, ∑ t, f ![p, q, t] := by
  rw [← Fintype.sum_prod_type (fun a : X × X => f ![p,a.1,a.2])]
  refine sum_bij (fun (x : Fin 3 → X) _ => (x 1, x 2)) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro x hx y hy he
    simp [fiber] at hx hy
    funext i
    fin_cases i
    · exact hx.trans hy.symm
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
  · intro a _
    exact ⟨![p,a.1,a.2], by simp [fiber], rfl⟩
  · intro x hx
    simp [fiber] at hx
    exact congrArg f (show x = ![p,x 1,x 2] by funext i; fin_cases i <;> simp [hx])

/-- Double row for the four-dimensional marginal triangle, including
coincidences. The shortest-tree exponent may be arbitrarily close to four. -/
theorem triangle (p : Plaquette 4 n) {s : ℝ} (hs : 0 ≤ s) (h4 : s < 4) :
    ∑ q, ∑ t, treeWeight s p q t * (radius p q ^ (-4:ℝ) * radius q t ^ (-4:ℝ) *
      radius t p ^ (-4:ℝ)) ≤ 2 ^ s * 3 * rowConstant (4 - (4-s)/2) ^ 2 := by
  let δ := (4-s)/2
  have hδ : 0 < δ := by unfold δ; linarith
  have hb : 0 ≤ rowConstant (4-δ) := by unfold rowConstant; positivity
  have hr (a z : Plaquette 4 n) : 1 ≤ radius a z := by unfold radius; simp
  have hsym (a z : Plaquette 4 n) : radius a z = radius z a := by
    unfold radius
    rw [dist_comm]
  let W := fun x : Fin 3 → Plaquette 4 n => treeWeight s (x 0) (x 1) (x 2)
  have hw (x : Fin 3 → Plaquette 4 n) (e : Fin 3) (_ : e ∈ (univ : Finset (Fin 3)))
      (hm : ∀ i ∈ (univ : Finset (Fin 3)), radius (x i) (x (following i)) ≤
        radius (x e) (x (following e))) :
      W x ≤ 2 ^ s * radius (x e) (x (following e)) ^ s := by
    let a := radius (x e) (x (following e))
    have h₁ : radius (x 0) (x 1) ≤ a := hm 0 (mem_univ _)
    have h₂ : radius (x 0) (x 2) ≤ a := (hsym _ _).trans_le (hm 2 (mem_univ _))
    rw [← Real.mul_rpow (by norm_num) (le_trans zero_le_one (hr _ _))]
    have ht := threeTreeLength_nonneg (linkAt (x 0) 0) (linkAt (x 1) 0) (linkAt (x 2) 0)
    unfold W treeWeight
    apply Real.rpow_le_rpow (by positivity) _ hs
    apply le_trans (add_le_add_right (min_le_left _ _) 1)
    change _ ≤ 2 * a
    unfold radius at h₁ h₂
    linarith
  have h := bridgeless id following univ univ_nonempty {0} (fun _ => p)
    triangle_connected radius hr hsym (d := 4) (s := s) (by norm_num) hδ.le
    (by norm_num; unfold δ; linarith) hb (fun a => summable_row a hδ) W (by positivity) hw
  rw [fiber_three] at h
  simpa [Fin.prod_univ_three, W, following, δ, mul_assoc, mul_comm, mul_left_comm] using h

end FourDimensions

end Mettapedia.QuantumTheory.YangMills.SpatialGraphSum
