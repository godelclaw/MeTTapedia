import Mettapedia.QuantumTheory.YangMills.TransferOrder

/-!
# Reflection across a pair of bonds with different strengths

Consider a periodic product with arbitrary site weights and symmetric
positive semidefinite bond kernels. Replacing two opposite kernels by
a common upper bound gives a reflection estimate. The two reflected
systems duplicate their internal site weights, so there is no assumption
that different slices have the same weight.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset Mettapedia.Analysis
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.CompactTransferGap.BondReflection

open IntegralKernel (integrable_continuous_fun)
open StrongCouplingTransferGap.CyclicMatrix (residueEquiv)

section Pair

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [IsProbabilityMeasure μ]

def pairing (K : C(X × X, ℝ)) (F G : C(X, ℝ)) :=
  ∫ p, F p.1 * G p.2 * K p ∂μ.prod μ

/-- Quadratic forms for the difference of the two arcs and the increase
in the crossing kernel give the two sources of positivity. -/
theorem pairing_order {K L : C(X × X, ℝ)}
    (hk : PositiveKernel (fun x y => K (x,y)))
    (hl : PositiveKernel (fun x y => L (x,y) - K (x,y))) (F G : C(X, ℝ)) :
    2 * pairing μ K F G ≤ pairing μ L F F + pairing μ L G G := by
  let D := fun p : X × X => (F p.1 - G p.1) * (F p.2 - G p.2) * K p
  let H (U : C(X, ℝ)) := fun p : X × X => U p.1 * U p.2 * (L p - K p)
  have ih (U : C(X, ℝ)) : Integrable (H U) (μ.prod μ) :=
    integrable_continuous_fun _ (by unfold H; fun_prop)
  have hD : 0 ≤ ∫ p, D p ∂μ.prod μ :=
    ((PositiveKernel.outer fun x => F x - G x).mul hk).integral_nonneg μ
      (by change Continuous D; unfold D; fun_prop)
  have hH (U : C(X, ℝ)) : 0 ≤ ∫ p, H U p ∂μ.prod μ :=
    ((PositiveKernel.outer U).mul hl).integral_nonneg μ
      (by change Continuous (H U); unfold H; fun_prop)
  have swap : pairing μ K F G = pairing μ K G F := by
    unfold pairing
    rw [← MeasureTheory.integral_prod_swap (μ := μ) (ν := μ)
      (fun p => F p.1 * G p.2 * K p)]
    refine integral_congr_ae (ae_of_all _ fun ⟨x,y⟩ => ?_)
    change F y * G x * K (y,x) = _
    rw [hk.symm y x,mul_comm (F y)]
  have he : pairing μ L F F + pairing μ L G G - (pairing μ K F G + pairing μ K G F) =
      (∫ p, D p ∂μ.prod μ) + ((∫ p, H F p ∂μ.prod μ) + ∫ p, H G p ∂μ.prod μ) := by
    have hi (A : C(X × X, ℝ)) (U V : C(X, ℝ)) :
        Integrable (fun p : X × X => U p.1 * V p.2 * A p) (μ.prod μ) :=
      integrable_continuous_fun _ (by fun_prop)
    have id' : Integrable D (μ.prod μ) := integrable_continuous_fun _ (by unfold D; fun_prop)
    unfold pairing
    erw [← integral_add (hi L F F) (hi L G G), ← integral_add (hi K F G) (hi K G F),
      ← integral_sub ((hi L F F).add (hi L G G)) ((hi K F G).add (hi K G F)),
      ← integral_add (ih F) (ih G),← integral_add id' ((ih F).add (ih G))]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply, D, H]
    ring
  linarith only [swap,he,hD,hH F,hH G]

end Pair

abbrev Circle (n : ℕ) := ZMod ((n+1)+(n+1))

variable {n : ℕ}

def address (t : Circle n) : Fin (n+1) ⊕ Fin (n+1) ≃ Circle n :=
  (((Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv).trans
    (residueEquiv _)).trans (Equiv.addLeft (t+1))

def left (t : Circle n) (i : Fin (n+1)) := address t (.inl i)
def right (t : Circle n) (i : Fin (n+1)) := address t (.inr i)

theorem left_eq (t : Circle n) (i : Fin (n+1)) : left t i = t + 1 + i.val := rfl

theorem right_eq (t : Circle n) (i : Fin (n+1)) : right t i = t - i.val := by
  change t+1 + (((n+1 + i.rev.val : ℕ) : Circle n)) = _
  have hn : n+1+i.rev.val + (i.val+1) = n+1+(n+1) := by
    rw [Fin.val_rev]
    omega
  have he : (((n+1+i.rev.val : ℕ) : Circle n)) + (i.val + 1) = 0 := by
    rw [← Nat.cast_add_one,← Nat.cast_add,hn]
    exact ZMod.natCast_self _
  linear_combination he

theorem left_step (t : Circle n) (i : Fin n) :
    left t i.castSucc + 1 = left t i.succ := by
  simp [left_eq,add_assoc]

theorem right_step (t : Circle n) (i : Fin n) :
    right t i.succ + 1 = right t i.castSucc := by
  simp [right_eq,sub_add_eq_sub_sub]

theorem right_zero (t : Circle n) : right t 0 = t := by simp [right_eq]

theorem left_end (t : Circle n) :
    left t (Fin.last n) + 1 = right t (Fin.last n) := by
  have he := (ZMod.natCast_self ((n+1)+(n+1)))
  push_cast at he
  rw [left_eq,right_eq,Fin.val_last]
  linear_combination he

theorem right_end (t : Circle n) : right t 0 + 1 = left t 0 := by simp [left_eq,right_zero]

variable {I J : Type*}

def stitch (t : Circle n) (a b : Fin (n+1) → I) (i : Circle n) :=
  Sum.elim a b ((address t).symm i)

@[simp] theorem stitch_left (t : Circle n) (a b : Fin (n+1) → I) (i : Fin (n+1)) :
    stitch t a b (left t i) = a i := by simp [stitch,left]

@[simp] theorem stitch_right (t : Circle n) (a b : Fin (n+1) → I) (i : Fin (n+1)) :
    stitch t a b (right t i) = b i := by simp [stitch,right]

def bonds (t : Circle n) (r : J) (h k : Fin n → J) :=
  stitch t (Fin.snoc h r) (Fin.cons r k)

abbrev Half (n : ℕ) (X : Type*) := Fin (n+1) → X

variable {X : Type*} [MeasurableSpace X]

def join (t : Circle n) : (Half n X × Half n X) ≃ᵐ (Circle n → X) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (n+1) ⊕ Fin (n+1) => X)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Circle n => X) (address t))

theorem join_left (t : Circle n) (uv : Half n X × Half n X) (i : Fin (n+1)) :
    join t uv (left t i) = uv.1 i := by
  unfold join left
  rw [MeasurableEquiv.trans_apply,MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

theorem join_right (t : Circle n) (uv : Half n X × Half n X) (i : Fin (n+1)) :
    join t uv (right t i) = uv.2 i := by
  unfold join right
  rw [MeasurableEquiv.trans_apply,MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

variable [TopologicalSpace X] [SecondCountableTopology X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

omit [BorelSpace X] in
theorem preserving_join (t : Circle n) :
    MeasurePreserving (join t)
      ((Measure.pi fun _ : Fin (n+1) => μ).prod (Measure.pi fun _ : Fin (n+1) => μ))
      (Measure.pi fun _ : Circle n => μ) :=
  (measurePreserving_piCongrLeft (fun _ : Circle n => μ) (address t)).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin (n+1) ⊕ Fin (n+1) => μ))

variable (G : I → C(X, ℝ)) (K : J → C(X × X, ℝ))

def cycle {N : ℕ} [NeZero N] (a : ZMod N → I) (b : ZMod N → J) :=
  ∫ u, ((∏ i, G (a i) (u i)) * ∏ i, K (b i) (u i, u (i+1)))
    ∂Measure.pi (fun _ : ZMod N => μ)

def arc (a : Fin (n+1) → I) (h : Fin n → J) : C(Half n X, ℝ) :=
  ⟨fun u => (∏ i, G (a i) (u i)) * ∏ i, K (h i) (u i.castSucc,u i.succ),
    by fun_prop⟩

def ends (n : ℕ) (j k : J) : C(Half n X × Half n X, ℝ) :=
  ⟨fun p => K j (p.1 0,p.2 0) * K k (p.1 (Fin.last n),p.2 (Fin.last n)),
    by fun_prop⟩

theorem split_prod {M : Type*} [CommMonoid M] (t : Circle n) (f : Circle n → M) :
    ∏ i, f i = (∏ i, f (left t i)) * ∏ i, f (right t i) := by
  rw [← (address t).prod_comp f,Fintype.prod_sum_type]
  rfl

omit [BorelSpace X] in
/-- The two arcs start at opposite ends of one bond and meet again at the
antipodal bond. The second arc is traversed in reverse. -/
theorem cut (hs : ∀ j, PositiveKernel (fun x y => K j (x,y)))
    (t : Circle n) (a : Circle n → I) (b : Circle n → J) :
    cycle μ G K a b =
      pairing (Measure.pi fun _ : Fin (n+1) => μ)
        (ends K n (b (right t 0)) (b (left t (Fin.last n))))
        (arc G K (a ∘ left t) (fun i : Fin n => b (left t i.castSucc)))
        (arc G K (a ∘ right t) (fun i : Fin n => b (right t i.succ))) := by
  unfold cycle pairing
  rw [← (preserving_join μ t).integral_comp']
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [split_prod t (fun i => G (a i) (join t p i)),
    split_prod t (fun i => K (b i) (join t p i,join t p (i+1))),
    Fin.prod_univ_castSucc (fun i => K (b (left t i)) (join t p (left t i), join t p (left t i+1))),
    Fin.prod_univ_succ (fun i => K (b (right t i)) (join t p (right t i), join t p (right t i+1)))]
  simp only [join_left,join_right,left_step,right_step,left_end,right_end]
  have rev (i : Fin n) : K (b (right t i.succ)) (p.2 i.succ,p.2 i.castSucc) =
      K (b (right t i.succ)) (p.2 i.castSucc,p.2 i.succ) := (hs _).symm _ _
  rw [(hs (b (right t 0))).symm (p.2 0) (p.1 0)]
  simp only [rev,arc,ends,ContinuousMap.coe_mk,Function.comp_apply]
  ring

omit [MeasurableSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem ends_order (r : J) (hs : ∀ j, PositiveKernel (fun x y => K j (x,y)))
    (ho : ∀ j, PositiveKernel (fun x y => K r (x,y) - K j (x,y))) (j k : J) :
    PositiveKernel (fun x y => ends K n r r (x,y) - ends K n j k (x,y)) := by
  let f := fun u : Half n X => u 0
  let g := fun u : Half n X => u (Fin.last n)
  convert (((ho j).pull f).mul ((hs r).pull g)).add
    (((hs j).pull f).mul ((ho k).pull g)) using 1
  funext u v
  simp only [ends, ContinuousMap.coe_mk, f, g]
  ring

def mirror (t : Circle n) (r : J) (a : Fin (n+1) → I) (h : Fin n → J) :=
  (stitch t a a, bonds t r h h)

def keepLeft (t : Circle n) (r : J) (m : (Circle n → I) × (Circle n → J)) :=
  mirror t r (m.1 ∘ left t) (fun i : Fin n => m.2 (left t i.castSucc))

def keepRight (t : Circle n) (r : J) (m : (Circle n → I) × (Circle n → J)) :=
  mirror t r (m.1 ∘ right t) (fun i : Fin n => m.2 (right t i.succ))

omit [BorelSpace X] in
theorem mirror_eq (hs : ∀ j, PositiveKernel (fun x y => K j (x,y)))
    (t : Circle n) (r : J) (a : Fin (n+1) → I) (h : Fin n → J) :
    Function.uncurry (cycle μ G K) (mirror t r a h) =
      pairing (Measure.pi fun _ : Fin (n+1) => μ) (ends K n r r)
        (arc G K a h) (arc G K a h) := by
  unfold Function.uncurry mirror
  rw [cut μ G K hs t]
  simp [Function.comp_def,bonds]

variable [CompactSpace X]

theorem reflect_le (r : J) (hs : ∀ j, PositiveKernel (fun x y => K j (x,y)))
    (ho : ∀ j, PositiveKernel (fun x y => K r (x,y) - K j (x,y)))
    (t : Circle n) (m : (Circle n → I) × (Circle n → J)) :
    2 * cycle μ G K m.1 m.2 ≤
      Function.uncurry (cycle μ G K) (keepLeft t r m) +
      Function.uncurry (cycle μ G K) (keepRight t r m) := by
  unfold keepLeft keepRight
  rw [mirror_eq μ G K hs,mirror_eq μ G K hs,cut μ G K hs t]
  exact pairing_order _ (((hs _).pull (fun u : Half n X => u 0)).mul
    ((hs _).pull (fun u : Half n X => u (Fin.last n))))
    (ends_order K r hs ho _ _) _ _

theorem split_sum (t : Circle n) (f : Circle n → ℕ) :
    ∑ i, f i = ((∑ i : Fin n, f (left t i.castSucc)) + f (left t (Fin.last n))) +
      (f (right t 0) + ∑ i : Fin n, f (right t i.succ)) := by
  rw [← (address t).sum_comp f,Fintype.sum_sum_type]
  change ((∑ i, f (left t i)) + ∑ i, f (right t i)) = _
  rw [Fin.sum_univ_castSucc (fun i => f (left t i)),Fin.sum_univ_succ (fun i => f (right t i))]

def count (r : J) (b : Circle n → J) : ℕ := ∑ i, if b i = r then 0 else 1

theorem count_mirror (t : Circle n) (r : J) (a : Fin (n+1) → I) (h : Fin n → J) :
    count r (mirror t r a h).2 = 2 * ∑ i, if h i = r then 0 else 1 := by
  unfold count
  rw [split_sum t]
  simp [mirror,bonds,two_mul]

theorem count_lt (t : Circle n) (r : J) (m : (Circle n → I) × (Circle n → J))
    (h : m.2 t ≠ r) :
    count r (keepLeft t r m).2 + count r (keepRight t r m).2 < 2 * count r m.2 := by
  unfold keepLeft keepRight
  rw [count_mirror,count_mirror]
  unfold count
  rw [split_sum t,right_zero,ite_eq_right h]
  omega

variable [Fintype I] [Fintype J]

/-- A maximizer with the fewest non-reference bonds uses only reference
bonds. Reflection at a defect would yield a pair of maximizers of strictly
smaller mean defect count. -/
theorem maximize (r : J) (hs : ∀ j, PositiveKernel (fun x y => K j (x,y)))
    (ho : ∀ j, PositiveKernel (fun x y => K r (x,y) - K j (x,y)))
    (a : Circle n → I) (b : Circle n → J) :
    ∃ c : Circle n → I, cycle μ G K a b ≤ cycle μ G K c (fun _ => r) := by
  let val : (Circle n → I) × (Circle n → J) → ℝ := Function.uncurry (cycle μ G K)
  obtain ⟨z,_,hz⟩ := univ.exists_max_image val ⟨(a,b),mem_univ _⟩
  let S := univ.filter (fun m => val m = val z)
  have he : S.Nonempty := ⟨z, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  obtain ⟨m,hm,hmin⟩ := S.exists_min_image (fun m => count r m.2) he
  have eq : val m = val z := (mem_filter.mp hm).2
  have hmax (u) : val u ≤ val m := eq.symm ▸ hz u (mem_univ u)
  have hb : m.2 = fun _ => r := by
    funext t
    by_contra ht
    have hr : 2 * val m ≤ val (keepLeft t r m) + val (keepRight t r m) :=
      reflect_le μ G K r hs ho t m
    have hl : keepLeft t r m ∈ S := mem_filter.mpr ⟨mem_univ _, by
      linarith only [hr,eq,hmax (keepLeft t r m),hmax (keepRight t r m)]⟩
    have hg : keepRight t r m ∈ S := mem_filter.mpr ⟨mem_univ _, by
      linarith only [hr,eq,hmax (keepLeft t r m),hmax (keepRight t r m)]⟩
    exact (count_lt t r m ht).not_ge ((two_mul _).le.trans
      (Nat.add_le_add (hmin _ hl) (hmin _ hg)))
  refine ⟨m.1, ?_⟩
  rw [← hb]
  exact hmax (a,b)

/-- Restore all bonds on an even cycle. Site labels can be duplicated or
dropped, but the new weights are drawn solely from the original family. -/
theorem restore {N : ℕ} [NeZero N] (hne : Even N) (r : J)
    (hs : ∀ j, PositiveKernel (fun x y => K j (x,y)))
    (ho : ∀ j, PositiveKernel (fun x y => K r (x,y) - K j (x,y)))
    (a : ZMod N → I) (b : ZMod N → J) :
    ∃ c : ZMod N → I, cycle μ G K a b ≤ cycle μ G K c (fun _ => r) := by
  obtain ⟨k,hk⟩ := hne
  have hn := NeZero.ne N
  cases k with
  | zero => omega
  | succ k =>
    subst N
    exact maximize μ G K r hs ho a b

end Mettapedia.QuantumTheory.YangMills.CompactTransferGap.BondReflection
