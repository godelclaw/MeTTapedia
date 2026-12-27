import Mettapedia.Combinatorics.WitnessRigidity.BlockGluingCrossing

/-!
# One unrestricted block and three incompatible pair laws
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BlockGluing
open Finset TournamentOrder Quantile
open scoped Classical

variable {A I K M : Type*} {R : A → A → Prop}
variable [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

noncomputable section

namespace Correlations

def free (_ : Unit) (_ _ : Bool) := True

def complete (i j : Fin 3) (_ : Unit) := i ≠ j

def fair (d : M) (_ : Fin 3) (_ : Bool) := d

theorem unrestricted {d : M} (hd : 0 ≤ d) :
    Admits (A := fun _ : Fin 3 => Bool) (Agrees free complete) (fair d) (d+d) := by
  have hr : Realizes (A := fun _ : Fin 3 => Bool) univ (fun _ : Bool => d)
      (fun z _ => z) (fair d) (d+d) := by
    refine ⟨fun _ _ => hd,by rw [Fintype.sum_bool],?_⟩
    intro i a
    rw [mass,sum_filter,Fintype.sum_bool]
    cases a <;> simp [fair]
  exact hr.admits fun _ _ _ _ _ _ => trivial

/-- Each pair separately can have the law of (Z, not Z) for a fair bit Z. -/
theorem opposite {d : M} (hd : 0 ≤ d) (i j : Fin 3) :
    Coupled (· ≠ ·) (fair d i) (fair d j) (d+d) := by
  have he (k : Fin 3) : fair d k = two d (node false true (by decide)) := by
    funext a
    cases a <;> simp [two,node_mem,fair]
  rw [he i,he j]
  have hs : two d (node false true (by decide)) = two d (node true false (by decide)) :=
    congrArg (two d) (node_swap false true (by decide))
  have hh := Crossing.match_two (R := (· ≠ ·)) d hd (show false ≠ true by decide)
    (show true ≠ false by decide) (by decide) (by decide)
  rwa [← hs] at hh

variable {Ω : Type*}

def agree (s : Finset Ω) (w : Ω → M) (f : Ω → Fin 3 → Bool) (i j : Fin 3) :=
  ∑ z ∈ s with f z i = f z j, w z

/-- At least one of the three pairs agrees on every atom, with no fairness
hypothesis. This rules out even approximate reproduction below one third. -/
theorem lower (s : Finset Ω) (w : Ω → M) (f : Ω → Fin 3 → Bool)
    (hn : ∀ z ∈ s, 0 ≤ w z) :
    ∑ z ∈ s, w z ≤ agree s w f 0 1 + agree s w f 1 2 + agree s w f 0 2 := by
  simp only [agree,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro z hz
  cases h0 : f z 0 <;> cases h1 : f z 1 <;> cases h2 : f z 2 <;>
    simp <;> exact hn z hz

theorem incompatible {s : Finset Ω} {w : Ω → M} {f : Ω → Fin 3 → Bool} {d : M}
    (hd : 0 < d) (h : Realizes (A := fun _ : Fin 3 => Bool) s w f (fair d) (d+d)) :
    ¬ ∀ i j, i ≠ j → agree s w f i j = 0 := by
  intro all
  have hh := lower s w f h.nn
  rw [h.total,all 0 1 (by decide),all 1 2 (by decide),all 0 2 (by decide),
    zero_add,zero_add] at hh
  exact (add_pos hd hd).not_ge hh

/-- Choose the exceptional position and its bit. -/
def one_out (z : Fin 3 × Bool) (i : Fin 3) := if i = z.1 then z.2 else !z.2

theorem sharp :
    Realizes (A := fun _ : Fin 3 => Bool) univ (fun _ => (1 : ℤ)) one_out (fair 3) 6 ∧
    ∀ i j, i ≠ j → agree univ (fun _ => (1 : ℤ)) one_out i j = 2 := by
  refine ⟨⟨fun _ _ => Int.zero_lt_one.le,by decide,?_⟩,by decide⟩
  intro i a
  rw [mass,sum_filter,Fintype.sum_prod_type]
  have aux (k : Fin 3) : (∑ b : Bool, @ite ℤ (one_out (k,b) i = a) (Classical.propDecidable _) 1 0) = 1 := by
    rw [Fintype.sum_bool]
    by_cases h : i = k <;> cases a <;> simp [one_out,h]
  simp_rw [aux]
  change (∑ _ : Fin 3, (1:ℤ)) = 3
  decide

end Correlations

end

end Mettapedia.Combinatorics.WitnessRigidity.BlockGluing
