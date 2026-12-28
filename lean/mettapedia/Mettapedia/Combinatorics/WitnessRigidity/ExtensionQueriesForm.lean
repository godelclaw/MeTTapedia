import Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueriesRigidity

/-!
# A normal form tested only at zero and the coordinate tables
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueries
open Finset
open scoped Classical

variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]

noncomputable section

variable {R : Type*} [CommRing R] [CharP R 2] [Nontrivial R]

variable {E : (Finset V → R) → Finset V → Finset W → R}
  {D : Finset V → Finset W → Finset (Finset V)} {f : Finset V → R} {q : ℕ}
  {d : (Finset V → R) → Finset V → Finset W → Finset (Finset V)}

def unitTable (a x : Finset V) : R := if x = a then 1 else 0

def Correct (E : (Finset V → R) → Finset V → Finset W → R) (f : Finset V → R) :=
  Fixed (E f) ∧ ∀ s, E f s univ = f s

structure Form (E : (Finset V → R) → Finset V → Finset W → R)
    (d : (Finset V → R) → Finset V → Finset W → Finset (Finset V)) : Prop where
  constant : ∀ f, d f = d 0
  partition : ∀ s, ∃ c : Finset V → Finset W, ∀ t, d 0 s t = s.powerset.filter (fun a => c a = t)
  affine : ∀ f s t, E f s t = E 0 s t + ∑ a ∈ d 0 s t, f a
  zero : Correct E 0
  test : ∀ a, Correct E (unitTable a)

theorem Optimal.form (h : Optimal E d) : Form E d :=
  ⟨fun x => h.constant x 0,
    fun s => (h.tight s 0).partition (h.fixed.detects s),
    h.affine,⟨h.fixed.fixed _,h.fixed.read _⟩,
    fun _ => ⟨h.fixed.fixed _,h.fixed.read _⟩⟩

omit [CharP R 2] [Nontrivial R] in
theorem Form.combination (h : Form E d) (f : Finset V → R) (s : Finset V) (t : Finset W) :
    E f s t = E 0 s t + ∑ a, (E (unitTable a) s t - E 0 s t) * f a := by
  rw [h.affine f]
  congr 1
  have he (a) : (E (unitTable a) s t - E 0 s t) * f a =
      if a ∈ d 0 s t then f a else 0 := by
    rw [h.affine (unitTable a)]
    simp [unitTable,ite_mul]
  simp_rw [he]
  simp

omit [CharP R 2] [Nontrivial R] in
theorem Form.section (h : Form E d) : Section E := by
  constructor
  · intro f s t
    simp only [h.combination f,sum_add_distrib]
    rw [h.zero.1 s t]
    congr 1
    conv_lhs =>
      arg 2
      ext a
      rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    simp only [← sum_mul,sum_sub_distrib,(h.test a).1 s t,h.zero.1 s t]
  intro f s
  rw [h.combination f]
  simp [h.zero.2,fun a => (h.test a).2 s, unitTable,ite_mul]

omit [CharP R 2] [Nontrivial R] in
theorem Form.optimal (h : Form E d) : Optimal E d := by
  refine ⟨h.section,?_,?_⟩
  · intro f s t g he
    rw [h.constant f] at he
    rw [h.affine f,h.affine g,sum_congr rfl he]
  intro f
  rw [h.constant f,← total_rows]
  apply sum_le_sum
  intro s _
  obtain ⟨c,hc⟩ := h.partition s
  simp [hc,sum_card_fiberwise_eq_card_filter]

theorem optimal_iff : Optimal E d ↔ Form E d := ⟨Optimal.form,Form.optimal⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueries
