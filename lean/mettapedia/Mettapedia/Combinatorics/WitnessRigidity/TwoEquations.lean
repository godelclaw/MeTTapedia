import Mettapedia.Combinatorics.WitnessRigidity.ZeroSets

/-!
# Two nonlinear equations suffice in the physical coordinates

All further equations are affine. Outside the exceptional conference
orbit one nonlinear equation suffices, in particular throughout
the strict interval for signed ternary functions.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Finset ι → F} {d m : ℕ}
variable {η : Type*} [Fintype η] [DecidableEq η]
variable {A : ι → ι → F} {r : Finset η → Finset ι} {S : Finset ι} {P : Prop}

theorem Spin.Conference.density (h : Spin.Conference f) :
    8 * weight f = 3 * 2^Fintype.card ι := by
  obtain ⟨v,e,d,u⟩ := h
  have he := u.1
  have b := (u.reads le_rfl (by decide : 6 ≤ 8)).weight d (by decide)
  rw [show (Packed.eval 6 Packed.conference Packed.axis).score = 96 by decide +kernel,
    show weight (fun x => e * f x) = weight f by simp [weight,he]] at b
  omega

def Exceptional (f : Finset ι → F) (m : ℕ) : Prop :=
  ∃ S : Finset ι, S.card = m+2 ∧ AffineProjection (twist f) S ∧
    Spin.Conference (Spin.lift (projected (twist f) S))

theorem Exceptional.weight_eq (h : Exceptional f m) : 2 * weight f = 3 * 2^m := by
  obtain ⟨S,hc,a,c⟩ := h
  have b := c.density
  rw [Spin.weight_lift,Fintype.card_option,pow_succ,a.projected_weight,weight_twist] at b
  have eq : 2^Fintype.card ι = 2^(Fintype.card ι-S.card) * (2^m * 4) := by
    conv => lhs; rw [← Nat.sub_add_cancel (card_le_univ S),pow_add]
    rw [hc,pow_add,show (2:ℕ)^2 = 4 by decide]
  rw [eq] at b
  apply mul_left_cancel₀ (ne_of_gt (Nat.two_pow_pos (Fintype.card ι-S.card)))
  nlinarith only [b]

/-- At most two nonlinear equations together with affine equations. -/
def Presentation (f : Finset ι → F) (P : Prop) : Prop :=
  ∃ (E : ι → Finset ι → F) (g h : Finset ι → F),
    (∀ i, LinearForm (E i)) ∧ DegreeLE g 2 ∧ DegreeLE h 2 ∧
    (∀ x, f x ≠ 0 ↔ (∀ i, E i x = 0) ∧ g x = 0 ∧ h x = 0) ∧
    ((∀ x, h x = 0) ∨ P)

theorem one_equation {g : Finset ι → F} (h : Cost g 2) (e : ∀ x, f x ≠ 0 ↔ g x = 0) :
    Presentation f P :=
  ⟨fun _ _ => 0,g,fun _ => 0,fun _ => LinearForm.const _,h.degree,
    ((Cost.constant _).mono (by decide)).degree,fun x => by simp [e x],Or.inl (fun _ => rfl)⟩

theorem DegreeLE.two_equations (h : DegreeLE f d) (hn : Fintype.card ι = d+m)
    (t : 2 * weight f ≤ 3 * 2^m) : Presentation f (Exceptional f m) := by
  by_cases pos : 0 < weight f
  · by_cases hm : m+2 ≤ Fintype.card ι
    · have v : Vanishes (twist f) m := by
        simpa only [hn,Nat.add_sub_cancel_left] using degree_iff.mp h
      obtain ⟨S,hc,a,g,lf⟩ := v.project_two hm (by rwa [weight_twist]) (by rwa [weight_twist])
      have w : 0 < weight (projected (twist f) S) := by
        rw [a.projected_weight,weight_twist]
        exact Nat.mul_pos (Nat.two_pow_pos _) pos
      obtain ⟨u,z,hu,hz,e,rare⟩ := g.light_tests w lf
      obtain ⟨E,he,eq⟩ := a.equations
      refine ⟨E,u,z,he,hu.degree,hz.degree,?_,rare.imp_right (fun b => ⟨S,hc,a,b⟩)⟩
      intro x
      rw [← twist_ne,eq,e]
    have b := h.cost.mono (by omega : d ≤ 1)
    apply one_equation (((Cost.constant (1:F)).mono (by decide : 0 ≤ 2)).sub (b.mul b))
    exact fun x => (show ∀ x : F, x ≠ 0 ↔ 1 - x*x = 0 by decide) _
  apply one_equation ((Cost.constant (1:F)).mono (by decide : 0 ≤ 2))
  intro x
  have : f x = 0 := by
    by_contra hx
    exact pos (weight_pos.mpr ⟨x,hx⟩)
  simp [this]

theorem DegreeLE.one_equation (h : DegreeLE f d) (hn : Fintype.card ι = d+m)
    (t : 2 * weight f < 3 * 2^m) :
    ∃ (E : ι → Finset ι → F) (g : Finset ι → F), (∀ i, LinearForm (E i)) ∧
      DegreeLE g 2 ∧ ∀ x, f x ≠ 0 ↔ (∀ i, E i x = 0) ∧ g x = 0 := by
  obtain ⟨E,g,z,he,hg,_,e,rare⟩ := h.two_equations hn t.le
  have zz := rare.resolve_right (fun c => t.ne c.weight_eq)
  exact ⟨E,g,he,hg,fun x => by simpa [zz] using e x⟩

end Mettapedia.Combinatorics.WitnessRigidity
