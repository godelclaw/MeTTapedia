import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportAssignment

/-!
# Integer prices and the size of a worst population

If a penalty is within strictly less than one observation unit per atom
of an integer target, some uniform subpopulation reaches that target.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
open Finset JointTest TreeTransport
open scoped Classical


variable {X Y : Type*} [Fintype X] [Fintype Y]

def Integral (d : X → Y → ℝ) : Prop := ∀ x y, ∃ z : ℤ, d x y = z

omit [Fintype X] [Fintype Y] in
theorem Integral.add {d e : X → Y → ℝ} (hd : Integral d) (he : Integral e) : Integral (d+e) := by
  intro x y
  obtain ⟨i,hi⟩ := hd x y
  obtain ⟨j,hj⟩ := he x y
  exact ⟨i+j,by simp [hi,hj]⟩

variable {s : Finset X} {t : Finset Y} {c d e : X → Y → ℝ}

theorem Integral.value_grid (hd : Integral d) (hs : s.Nonempty) (hst : s.card = t.card) :
    ∃ n : ℤ, (s.card : ℝ) * value (uniform s) (uniform t) d = n := by
  obtain ⟨a,_,_,_,ha⟩ := assignment hs hst d
  choose z hz using hd
  refine ⟨∑ w ∈ a, z w.1 w.2,?_⟩
  rw [ha,cost_mark]
  simp [hz]

theorem excess_grid (hc : Integral c) (hd : Integral d) (he : Integral e)
    (hs : s.Nonempty) (hst : s.card = t.card) :
    ∃ n : ℤ, (s.card : ℝ) * excess c d e (uniform s) (uniform t) = n := by
  obtain ⟨x,hx⟩ := hc.value_grid hs hst
  obtain ⟨y,hy⟩ := hd.value_grid hs hst
  obtain ⟨z,hz⟩ := he.value_grid hs hst
  exact ⟨x-y-z,by simp [excess,mul_sub,hx,hy,hz]⟩

variable {p : X → ℝ} {q : Y → ℝ}

theorem threshold (hp : Law p) (hq : Law q) (hc : Integral c) (hd : Integral d)
    (he : Integral e) {m : ℕ} (hm : min (live p).card (live q).card ≤ m)
    {k : ℤ} (h : (m : ℝ) * (k - excess c d e p q) < 1) :
    ∃ s ⊆ live p, ∃ t ⊆ live q, s.Nonempty ∧ s.card = t.card ∧ s.card ≤ m ∧
      (k : ℝ) ≤ excess c d e (uniform s) (uniform t) := by
  obtain ⟨s,hs,t,ht,h₁,h₂,hu⟩ := uniform_witness hp hq c d e
  have hn := (le_min (card_le_card hs) (h₂.le.trans (card_le_card ht))).trans hm
  obtain ⟨z,hz⟩ := excess_grid hc hd he h₁ h₂
  refine ⟨s,hs,t,ht,h₁,h₂,hn,?_⟩
  by_contra! hbad
  have hpos : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr h₁
  have hl : z < s.card * k := by
    have hh := mul_lt_mul_of_pos_left hbad hpos
    rw [hz] at hh
    exact_mod_cast hh
  have hh : (1:ℝ) ≤ s.card * (k - excess c d e (uniform s) (uniform t)) := by
    rw [mul_sub,hz]
    exact_mod_cast (show (1:ℤ) ≤ s.card * k - z by omega)
  exact h.not_ge (hh.trans (mul_le_mul (by exact_mod_cast hn) (sub_le_sub_left hu _)
    (sub_nonneg.mpr hbad.le) (by positivity)))


end Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
