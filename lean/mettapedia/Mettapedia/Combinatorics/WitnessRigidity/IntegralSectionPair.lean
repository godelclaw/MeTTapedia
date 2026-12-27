import Mettapedia.Combinatorics.WitnessRigidity.IntegralSectionLift

/-!
# Two coordinates and a common alphabet
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
open Finset SignedMarginal
open LocalDistribution (Agrees)
open scoped Classical

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → ℤ}
variable {F : Visible V}

noncomputable section

namespace Pair

variable [DecidableEq A]

def word (i j : A) (b : Bool) := if b then j else i
def point (i j : A) := atom (word i j)

def left (o i : A) : Law Bool A :=
  point o o + ∑ x ∈ univ.erase i, (point i x - point o x)

def right (o j : A) : Law Bool A :=
  ((Fintype.card A : ℤ) - 2) • point o j + (point j j - point j o)

def cell (o : A) (a : Bool → A) := left o (a false) + right o (a true)

def coupling (o : A) : Operator Bool A := lift (cell o)

theorem forget (o : A) {u v : Law Bool A}
    (h : Realizes (boundary univ) (observe u) v) : coupling o u = coupling o v := by
  have hh (i : Bool) : boundary univ ({i} : Finset Bool) :=
    ⟨subset_univ _,fun hi => by simpa using hi (mem_univ (!i))⟩
  unfold coupling cell
  rw [lift_add,lift_add,unary h false (hh _) (left o),unary h true (hh _) (right o)]

omit [DecidableEq A] in
theorem rectangle (i j l m : A) (s : Finset Bool) (hs : boundary univ s) (a : Bool → A) :
    observe (point i j - point l j) s a = observe (point i m - point l m) s a := by
  have he (u v : Law Bool A) : observe (u-v) s a = observe u s a - observe v s a := by
    simp [observe,sum_sub_distrib]
  rw [he,he]
  by_cases h : true ∈ s
  · have hn : false ∉ s := fun hh => hs.2 (by rintro (_|_) _ <;> assumption)
    have hh (x : A) : Agrees s (word i x) (word l x) := by
      rintro (_|_) hu
      · contradiction
      · rfl
    have hu (x : A) : observe (point i x) s a = observe (point l x) s a := by
      simp only [point,observe_atom]
      have hv : Agrees s (word i x) a ↔ Agrees s (word l x) a :=
        ⟨fun g b hb => (hh x b hb).symm.trans (g b hb),
          fun g b hb => (hh x b hb).trans (g b hb)⟩
      simp only [hv]
    rw [hu,hu m,sub_self,sub_self]
  · have hu (x : A) : observe (point x j) s a = observe (point x m) s a := by
      have hh : Agrees s (word x j) (word x m) := by
        rintro (_|_) hu
        · rfl
        · contradiction
      have hv : Agrees s (word x j) a ↔ Agrees s (word x m) a :=
        ⟨fun g b hb => (hh b hb).symm.trans (g b hb),
          fun g b hb => (hh b hb).trans (g b hb)⟩
      simp only [point,observe_atom,hv]
    rw [hu,hu l]

end Pair

end

end Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
