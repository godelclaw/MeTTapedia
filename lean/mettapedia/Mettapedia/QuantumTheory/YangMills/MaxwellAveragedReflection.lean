/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.MaxwellAveragedSoft

/-!
# Reflections of the full-cell Maxwell block

Coarse reflection in coordinate `r` with parameter `a` acts by
`x r ↦ a - x r`. It intertwines the fine reflection with parameter
`2a + 1`: the two sites in that coordinate are interchanged. Links in
direction `r` reverse orientation. The reflection preserves the
Maxwell energy and each soft mismatch in a finite history.
-/

noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.MaxwellAveragedReflection

open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open MaxwellAveragedBlock

variable {n : ℕ}

def site (r : Fin 4) (a : ZMod (n + 3)) (x : Site 4 n) : Site 4 n :=
  fun i => if i = r then a - x i else x i

@[simp] private lemma site_site (r : Fin 4) (a : ZMod (n + 3)) (x : Site 4 n) :
    site r a (site r a x) = x := by
  funext i
  by_cases hi : i = r <;> simp [site, hi]

private lemma site_sub_parameter (r : Fin 4) (a : ZMod (n + 3)) (x : Site 4 n) :
    site r (a - 1) x = site r a x - step r := by
  funext i
  by_cases hi : i = r <;> simp [site, step, hi]
  ring

private lemma site_add_step (r μ : Fin 4) (a : ZMod (n + 3)) (x : Site 4 n) :
    site r a (x + step μ) = if μ = r then site r a x - step r else site r a x + step μ := by
  funext i
  by_cases hm : μ = r
  · subst μ
    by_cases hi : i = r <;> simp [site, step, hi]
    ring
  · by_cases hi : i = r
    · subst i
      simp [site, step, hm, Ne.symm hm]
    · simp [site, hi, hm]

def link (r : Fin 4) (a : ZMod (n + 3)) (l : Link 4 n) : Link 4 n :=
  (site r (if l.2 = r then a - 1 else a) l.1, l.2)

def field (r : Fin 4) (a : ZMod (n + 3)) (A : Link 4 n → ℝ) (l : Link 4 n) : ℝ :=
  if l.2 = r then -A (link r a l) else A (link r a l)

theorem link_involutive (r : Fin 4) (a : ZMod (n + 3)) :
    Function.Involutive (link r a) := by
  rintro ⟨x, μ⟩
  exact Prod.ext (site_site r _ x) rfl

theorem field_involutive (r : Fin 4) (a : ZMod (n + 3)) :
    Function.Involutive (field r a) := by
  intro A
  funext ⟨x, μ⟩
  by_cases h : μ = r <;> simp [field, h, link]

private def cellReflection (r : Fin 4) : Cell 4 ≃ Cell 4 :=
  Equiv.piCongrRight (fun i => if i = r then Equiv.swap 0 1 else Equiv.refl (Fin 2))

private lemma cellReflection_cast (r : Fin 4) (ε : Cell 4) :
    ((cellReflection r ε r).val : ZMod (doubleIndex n + 3)) =
      1 - ((ε r).val : ZMod (doubleIndex n + 3)) := by
  have h : ε r = 0 ∨ ε r = 1 := by omega
  rcases h with h | h <;> simp [cellReflection, h]

private lemma reflected_cellPoint (r : Fin 4) (a : ZMod (n + 3))
    (x : Site 4 n) (ε : Cell 4) :
    site r (doubleCoordinate n a + 1) (cellPoint x ε) =
      cellPoint (site r a x) (cellReflection r ε) := by
  funext i
  by_cases h : i = r
  · subst i
    simp only [site, ite_true, cellPoint, cellOffset, doubleSite, Pi.add_apply,
      map_sub, cellReflection_cast]
    ring
  · simp [site, cellPoint, cellOffset, doubleSite, cellReflection, h]

/-- The full-cell average intertwines reflections about the matching axes. -/
theorem block_reflect (r : Fin 4) (a : ZMod (n + 3)) (A : Link 4 (doubleIndex n) → ℝ) :
    block (field r (doubleCoordinate n a + 1) A) = field r a (block A) := by
  funext l
  obtain ⟨x, μ⟩ := l
  let f := doubleCoordinate n a + 1
  by_cases hm : μ = r
  · subst μ
    let y := site r (a - 1) x
    have hy : y + step r = site r a x := by
      dsimp [y]
      rw [site_sub_parameter, sub_add_cancel]
    have hpoint (ε : Cell 4) :
        site r f (cellPoint x ε) =
          cellPoint y (cellReflection r ε) + step r + step r := by
      rw [show f = doubleCoordinate n a + 1 by rfl, reflected_cellPoint, ←hy, cellPoint_step]
    have hh : field r a (block A) (x, r) = -(block A (y, r)) := by
      simp [field, link, y]
    rw [hh]
    change (1/16:ℝ) * (∑ ε : Cell 4,
      (field r f A (cellPoint x ε, r) + field r f A (cellPoint x ε + step r, r))) =
      -(block A (y, r))
    have hr (z : Site 4 (doubleIndex n)) : field r f A (z, r) = -A (site r f z - step r, r) := by
      simp [field, link, site_sub_parameter]
    simp only [hr, site_add_step, hpoint, ite_true, add_sub_cancel_right]
    have hs : (∑ ε : Cell 4,
        -(A (cellPoint y (cellReflection r ε) + step r, r) +
          A (cellPoint y (cellReflection r ε), r))) =
        -(∑ ε : Cell 4, (A (cellPoint y ε, r) + A (cellPoint y ε + step r, r))) := by
      rw [sum_neg_distrib]
      congr 1
      rw [←(cellReflection r).sum_comp
        (fun ε => A (cellPoint y ε, r) + A (cellPoint y ε + step r, r))]
      exact sum_congr rfl (fun _ _ => add_comm _ _)
    simp_rw [← neg_add]
    rw [hs, mul_neg]
    rfl
  · simp only [block, field, link, hm, ite_false, site_add_step, reflected_cellPoint]
    congr 1
    exact (cellReflection r).sum_comp
      (fun ε => A (cellPoint (site r a x) ε, μ) + A (cellPoint (site r a x) ε + step μ, μ))

def plaquette (r : Fin 4) (a : ZMod (n + 3)) (p : Plaquette 4 n) : Plaquette 4 n :=
  (site r (if p.2.1.1 = r ∨ p.2.1.2 = r then a - 1 else a) p.1, p.2)

private lemma plaquette_involutive (r : Fin 4) (a : ZMod (n + 3)) :
    Function.Involutive (plaquette r a) := by
  rintro ⟨x, plane⟩
  exact Prod.ext (site_site r _ x) rfl

theorem curl_reflect (r : Fin 4) (a : ZMod (n + 3)) (A : Link 4 n → ℝ)
    (p : Plaquette 4 n) :
    curl (field r a A) p =
      if p.2.1.1 = r ∨ p.2.1.2 = r then -curl A (plaquette r a p)
      else curl A (plaquette r a p) := by
  obtain ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ := p
  have hne : μ ≠ ν := ne_of_lt hlt
  by_cases hm : μ = r
  · subst μ
    have hn : ν ≠ r := Ne.symm hne
    simp only [curl, curlAt, field, link, plaquette, hn, or_false, ite_true, ite_false,
      site_sub_parameter, site_add_step, sub_add_cancel]
    abel
  · by_cases hn : ν = r
    · subst ν
      simp only [curl, curlAt, field, link, plaquette, hm, false_or, ite_true, ite_false,
        site_sub_parameter, site_add_step, sub_add_cancel]
      abel
    · simp [curl, curlAt, field, link, plaquette, hm, hn, site_add_step]

theorem energy_reflect (r : Fin 4) (a : ZMod (n + 3)) (A : Link 4 n → ℝ) :
    energy (field r a A) = energy A := by
  let e : Plaquette 4 n ≃ Plaquette 4 n :=
    ⟨plaquette r a, plaquette r a, plaquette_involutive r a, plaquette_involutive r a⟩
  unfold energy
  simp_rw [curl_reflect]
  have h (p : Plaquette 4 n) :
      (if p.2.1.1 = r ∨ p.2.1.2 = r then -curl A (plaquette r a p)
        else curl A (plaquette r a p)) ^ 2 = curl A (e p) ^ 2 := by
    change _ = curl A (plaquette r a p) ^ 2
    split_ifs <;> ring
  simpa only [h] using e.sum_comp (fun p => curl A p ^ 2)

theorem mass_reflect (r : Fin 4) (a : ZMod (n + 3)) (A : Link 4 n → ℝ) :
    MaxwellAveragedGap.mass (field r a A) = MaxwellAveragedGap.mass A := by
  let e : Link 4 n ≃ Link 4 n :=
    ⟨link r a, link r a, link_involutive r a, link_involutive r a⟩
  unfold MaxwellAveragedGap.mass
  have h (l : Link 4 n) : field r a A l ^ 2 = A (e l) ^ 2 := by
    change (if l.2 = r then -A (link r a l) else A (link r a l)) ^ 2 = A (link r a l) ^ 2
    split_ifs <;> ring
  simpa only [h] using e.sum_comp (fun l => A l ^ 2)

private lemma field_sub (r : Fin 4) (a : ZMod (n + 3)) (A B : Link 4 n → ℝ) :
    field r a (A - B) = field r a A - field r a B := by
  funext l
  by_cases h : l.2 = r
  · simp [field, h]
    ring
  · simp [field, h]

open MaxwellAveragedSoft (History finest coarse penalty mismatch)

def levelAxis (n : ℕ) (a : ZMod (n + 3)) : (j : ℕ) → ZMod (scaleIndex n j + 3)
  | 0 => a
  | j + 1 => doubleCoordinate (scaleIndex n j) (levelAxis n a j) +
      (1 : ZMod (doubleIndex (scaleIndex n j) + 3))

def history (n : ℕ) (r : Fin 4) (a : ZMod (n + 3)) : (j : ℕ) → History n j → History n j
  | 0, A => field r a A
  | j + 1, h => (field r (levelAxis n a (j + 1)) h.1, history n r a j h.2)

theorem history_coarse (n : ℕ) (r : Fin 4) (a : ZMod (n + 3)) (j : ℕ) (h : History n j) :
    coarse n j (history n r a j h) = field r a (coarse n j h) := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih h.2

theorem history_involutive (n : ℕ) (r : Fin 4) (a : ZMod (n + 3)) (j : ℕ) :
    Function.Involutive (history n r a j) := by
  induction j with
  | zero => exact field_involutive r a
  | succ j ih =>
    rintro ⟨A, h⟩
    exact Prod.ext (field_involutive r _ A) (ih h)

private lemma history_finest (n : ℕ) (r : Fin 4) (a : ZMod (n + 3)) (j : ℕ) (h : History n j) :
    finest n j (history n r a j h) = field r (levelAxis n a j) (finest n j h) := by
  cases j <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem history_penalty (n : ℕ) (r : Fin 4) (a : ZMod (n + 3)) (j : ℕ) (h : History n j) :
    penalty (fun _ => block) n j (history n r a j h) = penalty (fun _ => block) n j h := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rcases h with ⟨A, h⟩
    change Link 4 (doubleIndex (scaleIndex n j)) → ℝ at A
    simp only [penalty, mismatch, history, levelAxis]
    rw [ih, history_finest, block_reflect (n := scaleIndex n j), ← field_sub, mass_reflect]

/-- A reflection preserves the full Maxwell and soft penalty of every history. -/
theorem history_cost (n : ℕ) (r : Fin 4) (a : ZMod (n + 3)) (j : ℕ) (h : History n j) (α : ℝ) :
    energy (finest n j (history n r a j h)) + α * penalty (fun _ => block) n j (history n r a j h) =
      energy (finest n j h) + α * penalty (fun _ => block) n j h := by
  rw [history_finest, energy_reflect, history_penalty]

end Mettapedia.QuantumTheory.YangMills.MaxwellAveragedReflection
