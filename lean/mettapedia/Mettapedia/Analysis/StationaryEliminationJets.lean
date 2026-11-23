import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Third and fourth derivatives of a stationary elimination

The value along a stationary graph inherits the cubic tensor on its first
lifts. The quartic tensor subtracts the three pairings of vertical cubic
forces through the inverse vertical Hessian.
-/

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology ContDiff

namespace Mettapedia.Analysis.StationaryEliminationJets

variable {X Y E F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def graph (g : X → Y) (x : X) : X × Y := (x, g x)

def lift (g : X → Y) (x u : X) : X × Y := (u, fderiv ℝ g x u)

def vertical (y : Y) : X × Y := (0, y)

abbrev second (H : E → F) (z u v : E) : F :=
  iteratedFDeriv ℝ 2 H z ![u, v]

abbrev third (H : E → ℝ) (z u v w : E) : ℝ :=
  iteratedFDeriv ℝ 3 H z ![u, v, w]

abbrev fourth (H : E → ℝ) (z u v w r : E) : ℝ :=
  iteratedFDeriv ℝ 4 H z ![u, v, w, r]

private lemma graph_hasFDerivAt {g : X → Y} {x : X} (hg : DifferentiableAt ℝ g x) :
    HasFDerivAt (graph g) ((ContinuousLinearMap.id ℝ X).prod (fderiv ℝ g x)) x :=
  (hasFDerivAt_id x).prodMk hg.hasFDerivAt

private lemma graph_contDiffAt {g : X → Y} {x : X} {n : ℕ∞ω}
    (hg : ContDiffAt ℝ n g x) : ContDiffAt ℝ n (graph g) x :=
  contDiffAt_id.prodMk hg

private lemma lift_hasFDerivAt {g : X → Y} {x u : X} (hg : ContDiffAt ℝ 2 g x) :
    HasFDerivAt (fun z => lift g z u)
      ((0 : X →L[ℝ] X).prod (fderiv ℝ (fun z => fderiv ℝ g z u) x)) x := by
  have h := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hu := (h.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).differentiableAt
  exact (hasFDerivAt_const u x).prodMk hu.hasFDerivAt

private lemma fderiv_evaluate {H : E → ℝ} {G : X → E} {x v : X} {n : ℕ}
    (m : Fin n → X → E) (hH : DifferentiableAt ℝ (iteratedFDeriv ℝ n H) (G x))
    (hG : DifferentiableAt ℝ G x) (hm : ∀ i, DifferentiableAt ℝ (m i) x) :
    fderiv ℝ (fun y => iteratedFDeriv ℝ n H (G y) (fun i => m i y)) x v =
      iteratedFDeriv ℝ (n + 1) H (G x) (Fin.cons (fderiv ℝ G x v) (fun i => m i x)) +
      ∑ i, iteratedFDeriv ℝ n H (G x)
        (Function.update (fun j => m j x) i (fderiv ℝ (m i) x v)) := by
  classical
  have h := ((hH.hasFDerivAt.comp x hG.hasFDerivAt).continuousMultilinearMap_apply
    fun i => (hm i).hasFDerivAt).fderiv
  simp only [Function.comp_apply] at h
  rw [h, iteratedFDeriv_succ_apply_left]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    sum_apply, ContinuousMultilinearMap.apply_apply,
    ContinuousMultilinearMap.toContinuousLinearMap_apply, Fin.cons_zero, Fin.tail_cons]

private lemma first_deriv_const_eval {H : E → F} {G : X → E} {x v : X} (u : E)
    (hH : ContDiffAt ℝ 2 H (G x)) (hG : DifferentiableAt ℝ G x) :
    fderiv ℝ (fun z => fderiv ℝ H (G z) u) x v =
      second H (G x) (fderiv ℝ G x v) u := by
  have h := (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd := ((h.hasFDerivAt.comp x hG.hasFDerivAt).clm_apply
    (hasFDerivAt_const u x)).fderiv
  simp only [Function.comp_apply] at hd
  rw [hd]
  simp [iteratedFDeriv_two_apply]

private lemma first_vertical_deriv {H : X × Y → ℝ} {g : X → Y} {x : X}
    (hH : ContDiffAt ℝ 2 H (graph g x)) (hg : DifferentiableAt ℝ g x)
    (hs : ∀ᶠ z in 𝓝 x, ∀ y : Y, fderiv ℝ H (graph g z) (vertical y) = 0)
    (u : X) (y : Y) : second H (graph g x) (lift g x u) (vertical y) = 0 := by
  have hz : (fun z => fderiv ℝ H (graph g z) (vertical y)) =ᶠ[𝓝 x] fun _ => 0 :=
    hs.mono fun z hz => hz y
  have hd := first_deriv_const_eval (G := graph g) (x := x) (v := u) (vertical y)
    hH (graph_hasFDerivAt hg).differentiableAt
  rw [(graph_hasFDerivAt hg).fderiv] at hd
  rw [hz.fderiv_eq] at hd
  simpa [lift] using hd.symm

private lemma fderiv_second {H : E → ℝ} {G u v : X → E} {x s : X}
    (hH : ContDiffAt ℝ 3 H (G x)) (hG : DifferentiableAt ℝ G x)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    fderiv ℝ (fun z => second H (G z) (u z) (v z)) x s =
      third H (G x) (fderiv ℝ G x s) (u x) (v x) +
      (second H (G x) (fderiv ℝ u x s) (v x) +
        second H (G x) (u x) (fderiv ℝ v x s)) := by
  let m : Fin 2 → X → E := ![u, v]
  have hms : ∀ i, DifferentiableAt ℝ (m i) x := by
    intro i
    fin_cases i
    · exact hu
    · exact hv
  have h := fderiv_evaluate (H := H) (G := G) (x := x) (v := s) m
    (hH.differentiableAt_iteratedFDeriv (m := 2) (by norm_num)) hG hms
  have hm (z : X) : (fun i => m i z) = ![u z, v z] := by
    funext i
    fin_cases i <;> rfl
  have hc : Fin.cons (fderiv ℝ G x s) (![u x, v x] : Fin 2 → E) =
      ![fderiv ℝ G x s, u x, v x] := by
    funext i
    fin_cases i <;> rfl
  have hu' : Function.update (![u x, v x] : Fin 2 → E) 0 (fderiv ℝ u x s) =
      ![fderiv ℝ u x s, v x] := by
    funext i
    fin_cases i <;> simp
  have hv' : Function.update (![u x, v x] : Fin 2 → E) 1 (fderiv ℝ v x s) =
      ![u x, fderiv ℝ v x s] := by
    funext i
    fin_cases i <;> simp
  simp only [hm, hc, Fin.sum_univ_two, m, Matrix.cons_val_zero, Matrix.cons_val_one,
    hu', hv'] at h
  exact h

private lemma second_symm {H : E → ℝ} {z : E} (hH : ContDiffAt ℝ 2 H z) (u v : E) :
    second H z u v = second H z v u := by
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (hH.isSymmSndFDerivAt (by simp)).eq u v

private lemma eventual_first {H : X × Y → ℝ} {g : X → Y} {x : X}
    (hH : ContDiffAt ℝ 2 H (graph g x)) (hg : ContDiffAt ℝ 1 g x)
    (hs : ∀ᶠ z in 𝓝 x, ∀ y : Y, fderiv ℝ H (graph g z) (vertical y) = 0)
    (v : X) :
    (fun z => fderiv ℝ (H ∘ graph g) z v) =ᶠ[𝓝 x]
      fun z => fderiv ℝ H (graph g z) (v, 0) := by
  have hH' := (graph_contDiffAt hg).continuousAt.eventually (hH.eventually (by norm_num))
  filter_upwards [hH', hg.eventually (by norm_num), hs] with z hh hz hstat
  rw [((hh.differentiableAt (by norm_num)).hasFDerivAt.comp z
    (graph_hasFDerivAt (hz.differentiableAt (by norm_num)))).fderiv]
  change fderiv ℝ H (graph g z) (v, fderiv ℝ g z v) = _
  rw [show (v, fderiv ℝ g z v) = (v, 0) + vertical (fderiv ℝ g z v) by simp [vertical],
    map_add, hstat, add_zero]

/-- The second derivative is the original Hessian on the two stationary lifts. -/
theorem second_apply {H : X × Y → ℝ} {g : X → Y} {x : X}
    (hH : ContDiffAt ℝ 2 H (graph g x)) (hg : ContDiffAt ℝ 2 g x)
    (hs : ∀ᶠ z in 𝓝 x, ∀ y : Y, fderiv ℝ H (graph g z) (vertical y) = 0)
    (u v : X) :
    second (H ∘ graph g) x u v = second H (graph g x) (lift g x u) (lift g x v) := by
  have hd := hg.differentiableAt (by norm_num)
  have hf := hH.comp x (graph_contDiffAt hg)
  have he := eventual_first hH (hg.of_le (by norm_num)) hs v
  have h := first_deriv_const_eval (G := graph g) (x := x) (v := u) (v, 0)
    hH (graph_hasFDerivAt hd).differentiableAt
  rw [(graph_hasFDerivAt hd).fderiv] at h
  have hz := first_vertical_deriv hH hd hs u (fderiv ℝ g x v)
  calc
    second (H ∘ graph g) x u v = fderiv ℝ (fun z => fderiv ℝ (H ∘ graph g) z v) x u := by
      exact (hf.differentiableAt_iteratedFDeriv (m := 1)
        (by norm_num)).iteratedFDeriv_succ_apply_left'.trans (by
          simp [iteratedFDeriv_one_apply])
    _ = second H (graph g x) (lift g x u) (v, 0) := by
      rw [he.fderiv_eq]
      exact h
    _ = second H (graph g x) (lift g x u) (lift g x v) := by
      simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hz ⊢
      rw [show lift g x v = (v, 0) + vertical (fderiv ℝ g x v) by simp [lift, vertical],
        map_add, hz, add_zero]

private lemma derivative_lift {g : X → Y} {x a b : X} (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (fun z => lift g z b) x a = vertical (second g x a b) := by
  rw [(lift_hasFDerivAt (u := b) hg).fderiv]
  have h := first_deriv_const_eval (G := id) (x := x) (v := a) b hg differentiableAt_id
  simp only [id, fderiv_id, ContinuousLinearMap.id_apply] at h
  change (0, fderiv ℝ (fun z => fderiv ℝ g z b) x a) = _
  rw [h, vertical]

private lemma eventual_second {H : X × Y → ℝ} {g : X → Y} {x : X}
    (hH : ContDiffAt ℝ 3 H (graph g x)) (hg : ContDiffAt ℝ 3 g x)
    (hs : ∀ᶠ z in 𝓝 x, ∀ y : Y, fderiv ℝ H (graph g z) (vertical y) = 0)
    (u v : X) : (fun z => second (H ∘ graph g) z u v) =ᶠ[𝓝 x]
      fun z => second H (graph g z) (lift g z u) (lift g z v) := by
  have hH' := (graph_contDiffAt hg).continuousAt.eventually
    (hH.eventually (by norm_num))
  filter_upwards [hH', hg.eventually (by norm_num), eventually_eventually_nhds.2 hs]
    with z hH₃ hg₃ hs'
  exact second_apply (hH₃.of_le (by norm_num)) (hg₃.of_le (by norm_num)) hs' u v

/-- The third derivative is the original cubic tensor on the stationary lifts. -/
theorem third_apply {H : X × Y → ℝ} {g : X → Y} {x : X}
    (hH : ContDiffAt ℝ 3 H (graph g x)) (hg : ContDiffAt ℝ 3 g x)
    (hs : ∀ᶠ z in 𝓝 x, ∀ y : Y, fderiv ℝ H (graph g z) (vertical y) = 0)
    (r u v : X) :
    third (H ∘ graph g) x r u v =
      third H (graph g x) (lift g x r) (lift g x u) (lift g x v) := by
  have hH₂ : ContDiffAt ℝ 2 H (graph g x) := hH.of_le (by norm_num)
  have hg₂ : ContDiffAt ℝ 2 g x := hg.of_le (by norm_num)
  have hd := hg₂.differentiableAt (by norm_num)
  have hf := hH.comp x (graph_contDiffAt hg)
  have he := eventual_second hH hg hs u v
  have h := fderiv_second (s := r) hH (graph_hasFDerivAt hd).differentiableAt
    (lift_hasFDerivAt (u := u) hg₂).differentiableAt
    (lift_hasFDerivAt (u := v) hg₂).differentiableAt
  calc
    third (H ∘ graph g) x r u v = fderiv ℝ (fun z => second (H ∘ graph g) z u v) x r := by
      exact (hf.differentiableAt_iteratedFDeriv (m := 2)
        (by norm_num)).iteratedFDeriv_succ_apply_left'
    _ = third H (graph g x) (lift g x r) (lift g x u) (lift g x v) := by
      rw [he.fderiv_eq, h, (graph_hasFDerivAt hd).fderiv, derivative_lift hg₂,
        derivative_lift hg₂, second_symm hH₂ (vertical (second g x r u)) (lift g x v),
        first_vertical_deriv hH₂ hd hs, first_vertical_deriv hH₂ hd hs]
      simp [lift]

private lemma second_vertical_deriv {H : X × Y → ℝ} {g : X → Y} {x : X}
    (hH : ContDiffAt ℝ 3 H (graph g x)) (hg : ContDiffAt ℝ 2 g x)
    (hs : ∀ᶠ z in 𝓝 x, ∀ y : Y, fderiv ℝ H (graph g z) (vertical y) = 0)
    (r u : X) (q : Y) :
    third H (graph g x) (lift g x r) (lift g x u) (vertical q) +
      second H (graph g x) (vertical (second g x r u)) (vertical q) = 0 := by
  have hH' := (graph_contDiffAt hg).continuousAt.eventually
    (hH.eventually (by norm_num))
  have he : (fun z => second H (graph g z) (lift g z u) (vertical q)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hH', hg.eventually (by norm_num), eventually_eventually_nhds.2 hs]
      with z hh hz hstat
    exact first_vertical_deriv (hh.of_le (by norm_num)) (hz.differentiableAt (by norm_num))
      hstat u q
  have hd := hg.differentiableAt (by norm_num)
  have h := fderiv_second (s := r) hH (graph_hasFDerivAt hd).differentiableAt
    (lift_hasFDerivAt (u := u) hg).differentiableAt (differentiableAt_const (c := vertical q))
  rw [he.fderiv_eq, (graph_hasFDerivAt hd).fderiv, derivative_lift hg] at h
  simpa [lift, iteratedFDeriv_two_apply] using h.symm

private lemma fderiv_third {H : E → ℝ} {G u v w : X → E} {x s : X}
    (hH : ContDiffAt ℝ 4 H (G x)) (hG : DifferentiableAt ℝ G x)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hw : DifferentiableAt ℝ w x) :
    fderiv ℝ (fun z => third H (G z) (u z) (v z) (w z)) x s =
      fourth H (G x) (fderiv ℝ G x s) (u x) (v x) (w x) +
      (third H (G x) (fderiv ℝ u x s) (v x) (w x) +
        third H (G x) (u x) (fderiv ℝ v x s) (w x) +
        third H (G x) (u x) (v x) (fderiv ℝ w x s)) := by
  let m : Fin 3 → X → E := ![u, v, w]
  have hms : ∀ i, DifferentiableAt ℝ (m i) x := by
    intro i
    fin_cases i
    · exact hu
    · exact hv
    · exact hw
  have h := fderiv_evaluate (H := H) (G := G) (x := x) (v := s) m
    (hH.differentiableAt_iteratedFDeriv (m := 3) (by norm_num)) hG hms
  have hm (z : X) : (fun i => m i z) = ![u z, v z, w z] := by
    funext i
    fin_cases i <;> rfl
  have hc : Fin.cons (fderiv ℝ G x s) (![u x, v x, w x] : Fin 3 → E) =
      ![fderiv ℝ G x s, u x, v x, w x] := by
    funext i
    fin_cases i <;> rfl
  have hu' : Function.update (![u x, v x, w x] : Fin 3 → E) 0 (fderiv ℝ u x s) =
      ![fderiv ℝ u x s, v x, w x] := by
    funext i
    fin_cases i <;> simp
  have hv' : Function.update (![u x, v x, w x] : Fin 3 → E) 1 (fderiv ℝ v x s) =
      ![u x, fderiv ℝ v x s, w x] := by
    funext i
    fin_cases i <;> simp
  have hw' : Function.update (![u x, v x, w x] : Fin 3 → E) 2 (fderiv ℝ w x s) =
      ![u x, v x, fderiv ℝ w x s] := by
    funext i
    fin_cases i <;> simp
  simp only [hm, hc, Fin.sum_univ_three, m, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hu', hv', hw'] at h
  exact h

/-- The cubic force in a vertical direction, with the other two directions fixed. -/
def verticalForce (H : X × Y → ℝ) (z u v : X × Y) : Y →L[ℝ] ℝ :=
  (iteratedFDeriv ℝ 3 H z).toContinuousLinearMap ![u, v, 0] 2 ∘L
    ContinuousLinearMap.inr ℝ X Y

@[simp] theorem verticalForce_apply (H : X × Y → ℝ) (z u v : X × Y) (q : Y) :
    verticalForce H z u v q = third H z u v (vertical q) := by
  classical
  simp only [verticalForce, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousMultilinearMap.toContinuousLinearMap_apply, vertical]
  congr 1
  funext i
  fin_cases i <;> simp

private lemma third_cycle {H : E → ℝ} {z : E} (hH : ContDiffAt ℝ ω H z) (u v w : E) :
    third H z w u v = third H z u v w := by
  let σ := (Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 0 1)
  have h : (![u, v, w] : Fin 3 → E) ∘ σ = ![w, u, v] := by
    funext i
    fin_cases i <;> rfl
  simpa only [h, third] using hH.iteratedFDeriv_comp_perm (![u, v, w]) σ

private lemma third_swap_last {H : E → ℝ} {z : E} (hH : ContDiffAt ℝ ω H z) (u v w : E) :
    third H z u w v = third H z u v w := by
  let σ := Equiv.swap (1 : Fin 3) 2
  have h : (![u, v, w] : Fin 3 → E) ∘ σ = ![u, w, v] := by
    funext i
    fin_cases i <;> rfl
  simpa only [h, third] using hH.iteratedFDeriv_comp_perm (![u, v, w]) σ

/-- The quartic derivative subtracts the vertical response in each pair partition. -/
theorem fourth_apply {H : X × Y → ℝ} {g : X → Y} {x : X}
    (hH : ContDiffAt ℝ ω H (graph g x)) (hg : ContDiffAt ℝ 4 g x)
    (hs : ∀ᶠ z in 𝓝 x, ∀ y : Y, fderiv ℝ H (graph g z) (vertical y) = 0)
    (resolve : (Y →L[ℝ] ℝ) → Y)
    (hresolve : ∀ (f : Y →L[ℝ] ℝ) (q : Y),
      second H (graph g x) (vertical (resolve f)) (vertical q) = f q)
    (r u v w : X) :
    fourth (H ∘ graph g) x r u v w =
      fourth H (graph g x) (lift g x r) (lift g x u) (lift g x v) (lift g x w) -
        verticalForce H (graph g x) (lift g x r) (lift g x u)
          (resolve (verticalForce H (graph g x) (lift g x v) (lift g x w))) -
        verticalForce H (graph g x) (lift g x r) (lift g x v)
          (resolve (verticalForce H (graph g x) (lift g x u) (lift g x w))) -
        verticalForce H (graph g x) (lift g x r) (lift g x w)
          (resolve (verticalForce H (graph g x) (lift g x u) (lift g x v))) := by
  have hH₄ : ContDiffAt ℝ 4 H (graph g x) := hH.of_le (by simp)
  have hH₃ : ContDiffAt ℝ 3 H (graph g x) := hH₄.of_le (by norm_num)
  have hH₂ : ContDiffAt ℝ 2 H (graph g x) := hH₄.of_le (by norm_num)
  have hg₂ : ContDiffAt ℝ 2 g x := hg.of_le (by norm_num)
  have hd := hg₂.differentiableAt (by norm_num)
  have hf := hH₄.comp x (graph_contDiffAt hg)
  have hH' := (graph_contDiffAt hg).continuousAt.eventually
    (hH₄.eventually (by norm_num))
  have he : (fun z => third (H ∘ graph g) z u v w) =ᶠ[𝓝 x]
      fun z => third H (graph g z) (lift g z u) (lift g z v) (lift g z w) := by
    filter_upwards [hH', hg.eventually (by norm_num), eventually_eventually_nhds.2 hs]
      with z hz hg' hstat
    exact third_apply (hz.of_le (by norm_num)) (hg'.of_le (by norm_num)) hstat u v w
  have h := fderiv_third (s := r) hH₄ (graph_hasFDerivAt hd).differentiableAt
    (lift_hasFDerivAt (u := u) hg₂).differentiableAt
    (lift_hasFDerivAt (u := v) hg₂).differentiableAt
    (lift_hasFDerivAt (u := w) hg₂).differentiableAt
  have contact (b a₁ a₂ : X) :
      third H (graph g x) (lift g x a₁) (lift g x a₂) (vertical (second g x r b)) =
        -verticalForce H (graph g x) (lift g x r) (lift g x b)
          (resolve (verticalForce H (graph g x) (lift g x a₁) (lift g x a₂))) := by
    let f := verticalForce H (graph g x) (lift g x a₁) (lift g x a₂)
    have hc := second_vertical_deriv hH₃ hg₂ hs r b (resolve f)
    rw [second_symm hH₂ _ (vertical (resolve f)), hresolve f] at hc
    rw [verticalForce_apply]
    dsimp only [f] at hc
    rw [verticalForce_apply] at hc
    linarith only [hc]
  calc
    fourth (H ∘ graph g) x r u v w =
        fderiv ℝ (fun z => third (H ∘ graph g) z u v w) x r := by
      exact (hf.differentiableAt_iteratedFDeriv (m := 3)
        (by norm_num)).iteratedFDeriv_succ_apply_left'
    _ = _ := by
      rw [he.fderiv_eq, h, (graph_hasFDerivAt hd).fderiv, derivative_lift hg₂,
        derivative_lift hg₂, derivative_lift hg₂, third_cycle hH _ _ (vertical (second g x r u)),
        third_swap_last hH _ _ (vertical (second g x r v)),
        contact u v w, contact v u w, contact w u v]
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, lift]
      ring

end Mettapedia.Analysis.StationaryEliminationJets
