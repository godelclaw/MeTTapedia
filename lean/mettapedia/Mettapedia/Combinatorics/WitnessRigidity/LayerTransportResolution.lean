import Mettapedia.Combinatorics.WitnessRigidity.LayerTransportPrecision

/-!
# A visibly different marginal must differ by at least one unit of the sample
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport ObservationLaw
open scoped Classical


variable {X Y Z : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {m : ℕ}

theorem mass_cost (hp : Law p) (hq : Law q) (f : X → Z) (g : Y → Z) (z : Z) :
    mass p f z - mass q g z ≤ value p q (miss f g) ∧
    mass q g z - mass p f z ≤ value p q (miss f g) := by
  obtain ⟨π,hπ,he⟩ := attained hp hq (miss f g)
  rw [← he,mass_event,mass_event,← hπ.left,← hπ.right,← mean_sub,← mean_sub]
  constructor <;> apply mean_mono hπ.nn <;> rintro ⟨x,y⟩ <;>
    simp only [Pi.sub_apply,Function.uncurry,bit,miss] <;> split_ifs <;> first | linarith | grind

theorem Counts.mass (h : Counts m p) (f : X → Z) (z : Z) :
    ∃ a : ℕ, (m:ℝ) * ObservationLaw.mass p f z = a := by
  choose v hv using h
  refine ⟨∑ x, if f x = z then v x else 0,?_⟩
  simp [ObservationLaw.mass,mul_sum,mul_ite,hv]

theorem resolved (hp : Law p) (hq : Law q) (hc : Counts m p) (hd : Counts m q)
    (hm : 0 < m) {f : X → Z} {g : Y → Z}
    (h : (m:ℝ) * value p q (miss f g) < 1) : Equal p q f g := by
  intro z
  have hn : (0:ℝ) < m := by positivity
  obtain ⟨x,hx⟩ := hc.mass f z
  obtain ⟨y,hy⟩ := hd.mass g z
  obtain ⟨hl,hr⟩ := mass_cost hp hq f g z
  have h₁ := (mul_le_mul_of_nonneg_left hl hn.le).trans_lt h
  have h₂ := (mul_le_mul_of_nonneg_left hr hn.le).trans_lt h
  rw [mul_sub,hx,hy,sub_lt_iff_lt_add,add_comm] at h₁ h₂
  have hu : x < y+1 := by exact_mod_cast h₁
  have hv : y < x+1 := by exact_mod_cast h₂
  apply mul_left_cancel₀ hn.ne'
  rw [hx,hy,show x = y by omega]

omit [Fintype X] in
theorem Counts.of_uniform {s : Finset X} : Counts s.card (uniform s) := by
  intro x
  by_cases hn : s.Nonempty
  · have hh := congrFun (uniform_scale s hn) x
    refine ⟨if x ∈ s then 1 else 0,?_⟩
    simpa [mark] using hh
  exact ⟨0,by simp [not_nonempty_iff_eq_empty.mp hn]⟩

end Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
