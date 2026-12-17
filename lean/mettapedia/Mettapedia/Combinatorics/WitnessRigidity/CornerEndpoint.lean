import Mettapedia.Combinatorics.WitnessRigidity.CornerLinear
import Mettapedia.Combinatorics.WitnessRigidity.CornerCatalogue

/-!
# Stability of all near-minimum ternary supports

The bound is inclusive and the table can be signed. Below three
halves one affine inequation after projection suffices. At equality
the extra coordinate requires the three-eighths classification.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Corner

open Spin

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : Finset ι → Prop}
  {x y a b c u v w z : Finset ι} {L : Finset ι → F} {m d : ℕ}
variable {S Y : Finset ι} {f g : Finset ι → F}

omit [DecidableEq ι] in
theorem Closed.equations (h : Closed P) : ∃ r, Rows P r := by
  classical
  have source (x) : ∃ L : Finset ι → F, LinearForm L ∧
      (∀ y, P y → L y = 0) ∧ (L x = 0 → P x) := by
    by_cases ok : P x
    · exact ⟨_,LinearForm.const 0,fun _ _ => rfl,fun _ => ok⟩
    have e : ¬ Hull P x := fun a => ok (h _ a)
    unfold Hull at e
    push Not at e
    obtain ⟨L,lin,z,ne⟩ := e
    exact ⟨L,lin,z,fun r => (ne r).elim⟩
  choose L lin z hit using source
  let e := (Fintype.equivFin (Finset ι)).symm
  refine ⟨_,fun i => L (e i),fun _ => lin _,fun x => ⟨fun hx _ => z _ x hx,?_⟩⟩
  intro g
  exact hit x (by simpa using g (e.symm x))

theorem quadratic_stable (h : DegreeLE f 2) (w : 8 * weight f = 3 * 2^Fintype.card ι) :
    Stable fun x => f x ≠ 0 := by
  obtain ⟨A,q⟩ := lift_form h
  apply lower
  exact stable_signs (f := lift f) q (by rw [weight_lift,Fintype.card_option,pow_succ]; omega)

theorem at_endpoint (h : Vanishes f m) (hm : m+2 ≤ Fintype.card ι)
    (t : 2 * weight f = 3 * 2^m) : Stable fun x => f x ≠ 0 := by
  obtain ⟨S,hc,b,hd,_⟩ := h.project_two hm (by have := Nat.two_pow_pos m; omega) t.le
  apply of_projection b
  apply quadratic_stable hd
  rw [b.projected_weight,hc]
  calc
    _ = 2^(Fintype.card ι - (m+2)) * ((2 * weight f) * 4) := by ring
    _ = 3 * (2^(Fintype.card ι - (m+2)) * 2^(m+2)) := by rw [t,pow_add]; ring
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel hm]

theorem stable (h : DegreeLE f d) (hn : Fintype.card ι = d+m)
    (t : 2 * weight f ≤ 3 * 2^m) : Stable fun x => f x ≠ 0 := by
  by_cases pos : 0 < weight f
  · by_cases hm : m+2 ≤ Fintype.card ι
    · have v : Vanishes (twist f) m := by
        simpa only [hn,Nat.add_sub_cancel_left] using degree_iff.mp h
      have g : Stable fun x => twist f x ≠ 0 := by
        rcases t.eq_or_lt with e|e
        · exact at_endpoint v hm (by rwa [weight_twist])
        exact strict_stable v (by rwa [weight_twist]) (by rwa [weight_twist])
      simpa only [twist_ne] using g
    exact linear_stable (h.cost.mono (by omega : d ≤ 1)).degree
  apply Stable.of_closed
  intro x hx
  have g : (1:F) = 0 := hx _ (LinearForm.const 1) (fun y hy =>
    (pos (weight_pos.mpr ⟨y,hy⟩)).elim)
  exact (one_ne_zero g).elim

theorem equations_iff (h : DegreeLE f d) (hn : Fintype.card ι = d+m)
    (t : 2 * weight f ≤ 3 * 2^m) :
    (∃ r, Rows (fun x => f x ≠ 0) r) ↔ ∀ y, ¬ AtPoint (fun x => f x ≠ 0) y := by
  rw [← (stable h hn t).closed_iff]
  exact ⟨fun ⟨_,a⟩ => Closed.of_rows a,Closed.equations⟩

theorem strict_indicator (h : DegreeLE f d) (hf : Indicator f) (hn : Fintype.card ι = d+m)
    (t : 2 * weight f < 3 * 2^m) : Closed fun x => f x ≠ 0 := by
  by_cases pos : 0 < weight f
  · have v := degree_iff.mp h
    rw [hn,Nat.add_sub_cancel_left] at v
    have lo := v.minimum (by rwa [weight_twist])
    rw [weight_twist] at lo
    exact Closed.of_rows ((hf.rows_iff hn h lo t).mpr (show d ≤ 2*d by omega))
  intro x hx
  have g : (1:F) = 0 := hx _ (LinearForm.const 1) (fun y hy =>
    (pos (weight_pos.mpr ⟨y,hy⟩)).elim)
  exact (one_ne_zero g).elim

end Corner

end Mettapedia.Combinatorics.WitnessRigidity
