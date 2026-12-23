import Mettapedia.Combinatorics.WitnessRigidity.AtomTransportCenter

/-!
# Translating by an invisible signed vector leaves every error unchanged
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.AtomTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport ObservationLaw LayerTransport
open scoped Classical


variable {X Z : Type*} [Fintype X] {n : ℕ}

theorem mass_scale (p : X → ℝ) (f : X → Z) (z : Z) (a : ℝ) :
    mass (a • p) f z = a * mass p f z := by
  simp [mass,mul_sum,mul_ite]

theorem unchanged {f : X → Z} {u v : X → ℝ} (h : Equal u v f f) (p q : X → ℝ)
    (a : ℝ) (z : Z) :
    mass (p - a • u) f z - mass (q - a • v) f z = mass p f z - mass q f z := by
  rw [mass_sub,mass_sub,mass_scale,mass_scale,h z]
  ring

variable {p q u v : World n → ℝ}

theorem shift_read (p q : World n → ℝ) (i : Fin 3) (l : Level n) (x : Fin 3) :
    shiftErr p q i l x = |mass p (shift i) (l,x) - mass q (shift i) (l,x)| := by
  rw [shiftErr,shift_mass,shift_mass,change,change]
  congr 1
  ring

theorem link_read (p q : World n → ℝ) (i : Fin n) (b : Bool) :
    linkErr p q i b = |mass p link (.inl (i,b)) - mass q link (.inl (i,b))| := by
  rw [linkErr,link_mass,link_mass,change,change,change]
  congr 1
  ring

theorem subtract (hp : Law p) (hq : Law q)
    (hu : ∀ i, Equal u v (read n i) (read n i)) (a : ℝ)
    (he : (p - a • u) (Fin.last n,false,2) = (q - a • v) (Fin.last n,false,2)) :
    ∑ z, |(p - a • u) z - (q - a • v) z| ≤ 8 * (fee p q 0 + fee p q 1) + 6 * fee p q 2 := by
  have hh := pinned he
  have h₀ : Equal u v (shift 1) (shift 1) := hu 0
  have h₁ : Equal u v (shift 2) (shift 2) := hu 1
  have h₂ : Equal u v link link := hu 2
  simp only [noise,shift_read,link_read,unchanged h₀,unchanged h₁,unchanged h₂] at hh
  simp only [← shift_read,← link_read,sum_add_distrib] at hh
  have ha : (∑ l, ∑ x, shiftErr p q 1 l x) ≤ 2 * fee p q 0 := shift_bound hp hq 1
  have hb : (∑ l, ∑ x, shiftErr p q 2 l x) ≤ 2 * fee p q 1 := shift_bound hp hq 2
  have hc : (∑ i, ∑ b, linkErr p q i b) ≤ 2 * fee p q 2 := link_bound hp hq
  linarith

end Mettapedia.Combinatorics.WitnessRigidity.AtomTransport
