import Mettapedia.Combinatorics.WitnessRigidity.SpinEquations
import Mettapedia.Combinatorics.WitnessRigidity.TernaryEndpoint

/-!
# From quadratic inequations to at most two quadratic equations

A light ternary quadratic has support cut out by a single quadratic
equation except possibly in the conference orbit. In that orbit two
equations suffice. The description survives affine substitution.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Finset ι → F} {d m : ℕ}
variable {η : Type*} [Fintype η] [DecidableEq η]
variable {A : ι → ι → F} {r : Finset η → Finset ι} {S : Finset ι} {P : Prop}

/-- The second test vanishes identically unless P holds. -/
def TwoTests (f : Finset ι → F) (P : Prop) : Prop :=
  ∃ g h : Finset ι → F, Cost g 2 ∧ Cost h 2 ∧
    (∀ x, f x ≠ 0 ↔ g x = 0 ∧ h x = 0) ∧ ((∀ x, h x = 0) ∨ P)

theorem one_test {g : Finset ι → F} (h : Cost g 2) (e : ∀ x, f x ≠ 0 ↔ g x = 0) :
    TwoTests f P :=
  ⟨g,fun _ => 0,h,(Cost.constant _).mono (by decide),fun x => by simp [e x],Or.inl (fun _ => rfl)⟩

namespace Spin
open Packed

def Conference (f : Finset ι → F) : Prop :=
  ∃ (v : Frame ι) (e : F), Distinct v 6 ∧ Represents v 6 conference e f

def AffineSigns (r : Finset η → Finset ι) : Prop :=
  ∀ i, LinearForm (fun x => spin i (r x))

omit [Fintype ι] in
theorem AffineSigns.val (h : AffineSigns r) (v : Frame ι) (i : ℕ) :
    Cost (fun x => v.val (r x) i) 1 :=
  ((h _).mul_right _).cost

theorem AffineSigns.linear (h : AffineSigns r) (a : ι → F) :
    Cost (fun x => Spin.linear a (r x)) 1 :=
  (LinearForm.sum (u := fun i x => spin i (r x) * a i) (fun i _ => (h i).mul_right _)).cost

theorem Quadratic.small_tests (q : Quadratic f A) (pos : 0 < weight f) (lf : Light f)
    (small : (vertices A).card ≤ 6) (h : AffineSigns r) :
    TwoTests (fun x => f (r x)) (Conference f) := by
  have hn : 0 < (vertices A).card := by
    by_contra! h
    obtain ⟨x,hx⟩ := weight_pos.mp pos
    exact hx (light_zero q lf (Nat.eq_zero_of_le_zero h) x)
  obtain ⟨i,_⟩ := card_pos.mp hn
  let _ : Nonempty ι := ⟨i⟩
  have le : (vertices A).card ≤ 8 := by omega
  obtain ⟨t,ht,v,e,u⟩ := catalogue_covers q lf rfl le
  have p := pair_test hn small ht
  let y := fun x => v.val (r x)
  have hc : ∀ i, i < (vertices A).card → Cost (fun x => y x i) 1 := fun i _ => h.val v i
  refine ⟨_,_,eval_cost hc (complementary t).1,eval_cost hc (complementary t).2,?_,?_⟩
  · intro x
    have eq := Packed.complement p le v (r x)
    rw [u.2,mul_ne_zero_iff, and_iff_right u.1] at eq
    exact eq
  rcases single_or_rare p with hz|⟨sz,rfl⟩
  · exact Or.inl (fun x => by rw [hz]; rfl)
  right
  refine ⟨v,e,?_,?_⟩
  · exact (u.covers q rfl).2.mono sz.ge
  rwa [← sz]

theorem Factored.one_test (hf : Factored f A) (q : Quadratic f A) (h : AffineSigns r) :
    TwoTests (fun x => f (r x)) P := by
  obtain ⟨i,j,a,_,ha,e,_⟩ := hf.formula q
  have u := ((h i).add ((h j).mul_right a)).cost
  have v := h.linear (A i)
  apply WitnessRigidity.one_test ((u.mul u).add
    (((Cost.constant (1:F)).mono (by decide : 0 ≤ 2)).sub (v.mul v)))
  intro x
  rw [e]
  exact (show ∀ x y a l : F, x ≠ 0 → y ≠ 0 → a ≠ 0 →
    ((a*y-x)*l ≠ 0 ↔ (x+y*a)*(x+y*a) + (1-l*l) = 0) by decide)
    _ _ _ _ (spin_ne _ _) (spin_ne _ _) ha

theorem Quadratic.tests (q : Quadratic f A) (pos : 0 < weight f) (lf : Light f)
    (h : AffineSigns r) : TwoTests (fun x => f (r x)) (Conference f) := by
  by_cases small : (vertices A).card ≤ 6
  · exact q.small_tests pos lf small h
  have big : 7 ≤ (vertices A).card := by omega
  rcases (q.light_classification pos lf).shape big with u|u
  · exact u.one_test q h
  obtain ⟨e,a,he,_,eq⟩ := q.clique_formula u big lf
  apply one_test ((h.linear a).mono (by decide : 1 ≤ 2))
  intro x
  rw [eq]
  exact (show ∀ e l : F, e ≠ 0 → (e*(l*l-1) ≠ 0 ↔ l = 0) by decide) _ _ he

theorem fixed_signs : AffineSigns (ι := Option ι) (fun x => encode (false,x)) := by
  intro i
  cases i with
  | none => simpa [spin,encode] using (LinearForm.const (ι := ι) (1:F))
  | some i =>
    rw [show (fun x => spin (some i) (encode (false,x))) = spin i by funext x; simp [spin,encode]]
    exact spin_linear i

end Spin

theorem DegreeLE.light_tests (h : DegreeLE f 2) (pos : 0 < weight f)
    (lf : 8 * weight f ≤ 3 * 2^Fintype.card ι) :
    TwoTests f (Spin.Conference (Spin.lift f)) := by
  obtain ⟨A,q⟩ := Spin.lift_form h
  have t := q.tests (by rw [Spin.weight_lift]; omega)
    (by rw [Spin.Light,Spin.weight_lift,Fintype.card_option,pow_succ]; omega) Spin.fixed_signs
  have e : (fun x => Spin.lift f (Spin.encode (false,x))) = f := by
    funext x
    rw [Spin.lift,Spin.decode_encode]
  rwa [e] at t

end Mettapedia.Combinatorics.WitnessRigidity
