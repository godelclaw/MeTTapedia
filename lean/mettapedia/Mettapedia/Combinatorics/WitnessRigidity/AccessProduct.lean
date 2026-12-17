import Mettapedia.Combinatorics.WitnessRigidity.AccessPhase

/-!
# Simultaneous agreement on product tests

The agreement set can be arbitrary. The approximants may all depend
on the entire input. Each block gives a separate constraint on each
surviving monomial. The constraints apply simultaneously even for
overlapping blocks, different phase factors and unequal degrees.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Access

open Observation

variable {X I B L K : Type*} [Field K] [Fintype X] [Fintype I] [DecidableEq I]
  [Fintype B] [DecidableEq B] [Fintype L] [DecidableEq L]

def survivors (A : B → Finset I) (d : B → ℕ) :=
  (univ : Finset (Finset I)).filter (fun S => ∀ b, 2*#(S ∩ A b) ≤ #(A b)+d b)

omit [DecidableEq B] in
theorem overlap {A : B → Finset I} {d : B → ℕ} {r : B → I → K} {p : X → Finset I}
    (inj : Function.Injective p)
    (ok : ∀ b i, i ∈ A b → r b i ≠ 0 ∧ r b i ≠ 1)
    (low : ∀ b, (fun x => phase (r b) (A b) (p x)) ∈ power (bits K p) (d b)) :
    Fintype.card X ≤ #(survivors A d) := by
  apply states (K := K) inj
  intro S no
  simp only [survivors,mem_filter,mem_univ,true_and,not_forall,not_le] at no
  obtain ⟨b,hb⟩ := no
  exact phase_excess (ok b) (low b) hb

def row (L : Type*) [Fintype L] (b : B) : Finset (B × L) :=
  univ.map ⟨fun i => (b,i),fun _ _ h => (Prod.mk.inj h).2⟩

omit [Fintype B] [DecidableEq B] [DecidableEq L] in
theorem row_size (b : B) : #(row L b) = Fintype.card L := by simp [row]

def traceRow (S : Finset (B × L)) (b : B) := univ.filter (fun i => (b,i) ∈ S)

omit [Fintype B] in
theorem trace_size (S : Finset (B × L)) (b : B) :
    #(traceRow S b) = #(S ∩ row L b) := by
  let m : L ↪ B × L := ⟨fun i => (b,i),fun _ _ h => (Prod.mk.inj h).2⟩
  have eq : (traceRow S b).map m = S ∩ row L b := by
    ext x
    simp only [traceRow,row,mem_map,mem_filter,mem_univ,true_and,mem_inter]
    constructor
    · rintro ⟨i,h,rfl⟩
      exact ⟨h,i,rfl⟩
    rintro ⟨h,i,rfl⟩
    exact ⟨i,h,rfl⟩
  rw [← eq,card_map]

theorem product_bound {r : B → B × L → K} {p : X → Finset (B × L)} {d : ℕ}
    (inj : Function.Injective p)
    (ok : ∀ b i, i ∈ row L b → r b i ≠ 0 ∧ r b i ≠ 1)
    (low : ∀ b, (fun x => phase (r b) (row L b) (p x)) ∈ power (bits K p) d) :
    Fintype.card X ≤ volume L ((Fintype.card L+d)/2) ^ Fintype.card B := by
  let U := survivors (row (B := B) L) (fun _ => d)
  let V := (univ : Finset (Finset L)).filter (fun s => #s ≤ (Fintype.card L+d)/2)
  have good (S : U) (b : B) : traceRow S.val b ∈ V := by
    have m := S.property
    simp only [U,survivors,mem_filter,mem_univ,true_and,row_size] at m
    simp only [V,mem_filter,mem_univ,true_and,trace_size]
    have := m b
    omega
  let f (S : U) (b : B) : V := ⟨traceRow S.val b,good S b⟩
  have hi : Function.Injective f := by
    intro S T h
    ext ⟨b,i⟩
    have eq : traceRow S.val b = traceRow T.val b := congrArg Subtype.val (congrFun h b)
    simpa [traceRow] using (congrArg (fun t => i ∈ t) eq).to_iff
  have le := Fintype.card_le_of_injective f hi
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe] at le
  refine (overlap (d := fun _ => d) inj ok low).trans ?_
  simpa [V,volume] using le

end Mettapedia.Combinatorics.WitnessRigidity.Access
