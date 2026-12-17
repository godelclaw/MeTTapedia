import Mettapedia.Combinatorics.WitnessRigidity.CornerEndpoint

/-!
# An affine equation system or a binary NAND

Allow signed substitutions with constants and identification of
variables. These are precisely the total affine maps of Boolean
cubes over the ternary field. A missing corner is equivalent to a
single substitution realizing NAND.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Corner

open Spin

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : Finset ι → Prop}
  {x y a b c u v w z : Finset ι} {L : Finset ι → F} {m d : ℕ}
variable {S Y : Finset ι} {f g : Finset ι → F}
variable {J : Type*} [Fintype J] [DecidableEq J] {T : Finset J → Prop}

def Minor (P : Finset ι → Prop) (T : Finset J → Prop) :=
  ∃ p : Finset J → Finset ι, AffineBits F p ∧ ∀ x, P (p x) ↔ T x

def Nand (i j : J) (x : Finset J) := ¬ (i ∈ x ∧ j ∈ x)

omit [Fintype ι] in
theorem signed_iff {p : Finset J → Finset ι} : AffineBits F p ↔
    ∀ i, ∃ (r : Option J) (b : Bool), ∀ z, bit F i (p z) = flip b (read r z) := by
  constructor
  · intro h i
    obtain ⟨r,b,_,e⟩ := (h i).literal (Y := univ) (fun _ _ => bit_ok _ _)
    exact ⟨r,b,fun z => by rw [← e z (subset_univ _),flip_twice]⟩
  intro h i
  obtain ⟨r,b,e⟩ := h i
  have g : LinearForm (read r) := by
    cases r with
    | none => exact LinearForm.const _
    | some j => exact LinearForm.bit F j
  simp_rw [e]
  cases b
  · exact g
  exact (LinearForm.const _).sub g

omit [Fintype ι] [Fintype J] [DecidableEq J] in
theorem constant (b : ¬ P x) : Minor P (fun _ : Finset J => False) :=
  ⟨fun _ => x,fun _ => LinearForm.const _,fun _ => iff_false_intro b⟩

omit [Fintype ι] [Fintype J] in
theorem pin (a : P x) (b : ¬ P y) (i : J) : Minor P (fun z => i ∉ z) := by
  refine ⟨fun z => if i ∈ z then y else x,?_,?_⟩
  · intro j
    have e (z : Finset J) : bit F j (if i ∈ z then y else x) =
        bit F j x + bit F i z * (bit F j y - bit F j x) := by
      by_cases h : i ∈ z <;> simp [h,bit]
    simp_rw [e]
    exact (LinearForm.const _).add ((LinearForm.bit _ _).mul_right _)
  intro z
  by_cases h : i ∈ z <;> simp [h,a,b]

omit [Fintype J] in
theorem AtPoint.nand (h : AtPoint P y) (i j : J) : Minor P (Nand i j) := by
  obtain ⟨bad,a,b,c,ha,hb,hc,r⟩ := h
  let p (z : Finset J) := if i ∈ z then (if j ∈ z then y else a) else (if j ∈ z then b else c)
  refine ⟨p,?_,?_⟩
  · intro k
    let l := bit F k
    have eq : l y = l a + l b - l c := r.apply (LinearForm.bit F k)
    have e (z) : bit F k (p z) =
        l c + bit F i z * (l a - l c) + bit F j z * (l b - l c) := by
      change l (p z) = _
      by_cases u : i ∈ z <;> by_cases v : j ∈ z <;>
        simp only [p,u,v,ite_true,ite_false,bit,eq] <;> ring
    simp_rw [e]
    exact ((LinearForm.const _).add ((LinearForm.bit _ _).mul_right _)).add
      ((LinearForm.bit _ _).mul_right _)
  intro z
  by_cases u : i ∈ z <;> by_cases v : j ∈ z <;> simp [p,Nand,u,v,ha,hb,hc,bad]

omit [Fintype J] [DecidableEq J] in
theorem Minor.closed (h : Minor P T) (g : Closed P) : Closed T := by
  obtain ⟨p,r,e⟩ := h
  intro z hz
  apply (e z).mp
  apply g
  intro L hL zero
  exact hz _ (hL.comp r) (fun t ht => zero _ ((e t).mpr ht))

theorem nand_iff : Minor P (Nand (0 : Fin 2) 1) ↔ ∃ y, AtPoint P y := by
  constructor
  · rintro ⟨p,r,e⟩
    refine ⟨p {0,1},?_,p {0},p {1},p ∅,?_,?_,?_,?_⟩
    · simp [e,Nand]
    · simp [e,Nand]
    · simp [e,Nand]
    · simp [e,Nand]
    have eq : Rectangle ({0} : Finset (Fin 2)) {1} ∅ {0,1} := by
      intro i
      fin_cases i <;> decide
    exact fun i => eq.apply ((spin_linear i).comp r)
  rintro ⟨_,h⟩
  exact h.nand _ _

theorem dichotomy (h : DegreeLE f d) (hn : Fintype.card ι = d+m)
    (t : 2 * weight f ≤ 3 * 2^m) :
    (∃ r, Rows (fun x => f x ≠ 0) r) ↔ ¬ Minor (fun x => f x ≠ 0) (Nand (0 : Fin 2) 1) := by
  rw [equations_iff h hn t,nand_iff,not_exists]

end Corner

end Mettapedia.Combinatorics.WitnessRigidity
