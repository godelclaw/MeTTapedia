import Mettapedia.Combinatorics.WitnessRigidity.ChordProjection

/-!
# A symmetric-square identity for every pair of sites
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Chord
open scoped Classical
open Finset Module Cross Cross.Ternary Turn
variable {I J : Type*} [DecidableEq I] {B : Word I →ₗ[F] Word I →ₗ[F] (J → F)}
  {d : J → F} {i j : I}

def transport (B : Word I →ₗ[F] Word I →ₗ[F] (J → F)) :
    Locus.Quad (Trace.Word I) (J → F) where
  toFun x := (B (Trace.original I x)).comp (Trace.original I).toLinearMap
  map_add' x y := by ext z j; simp
  map_smul' t x := by ext z j; simp

theorem to_horizontal (i : I) : Trace.original I (Moment.e i) = horizontal i := by
  ext j <;> by_cases n : j = i <;> simp [Trace.original,Moment.e,Trace.basis,horizontal,n]

theorem to_upright (i : I) : Trace.original I (Moment.v i) = upright i := by
  ext j <;> by_cases n : j = i <;> simp [Trace.original,Moment.v,Trace.basis,upright,n]

variable [Fintype I]

theorem read_entry (B : Word I →ₗ[F] Word I →ₗ[F] (J → F))
    (μ : Form (J → F)) (i j : I) :
    Moment.mix (Moment.reading (transport B) μ) (Moment.e i) (Moment.v j) =
    μ (crossTerm B (horizontal i) (upright j)) := by
  simp [Moment.mix,Moment.reading,transport,to_horizontal,to_upright,crossTerm]

theorem read_vertical (B : Word I →ₗ[F] Word I →ₗ[F] (J → F))
    (μ : Form (J → F)) (i j : I) :
    Moment.mix (Moment.reading (transport B) μ) (Moment.v i) (Moment.v j) =
    μ (crossTerm B (upright i) (upright j)) := by
  simp [Moment.mix,Moment.reading,transport,to_upright,crossTerm]

omit [DecidableEq I] in
theorem separated (p : Test d 0 B) :
    Trace.Separated (Locus.value 0 0 (transport B)) := by
  intro x y g
  have e : eval d 0 B (Trace.original I x) = eval d 0 B (Trace.original I y) := by
    simp only [Locus.value,LinearMap.zero_apply,zero_add] at g
    exact congrArg (fun u => d + (0 : J → F) + u) g
  rw [Trace.letter_equiv,Trace.letter_equiv]
  split <;> split
  · rfl
  next a n => exact (p.sep _ a _ n e).elim
  next n a => exact (p.sep _ a _ n e.symm).elim
  rfl

variable [Fintype J] [DecidableEq J]

theorem symmetric_square (small : Fintype.card J ≤ Fintype.card I) (p : Test d 0 B)
    (i j : I) (μ : Form (J → F)) :
    μ (square B i) * μ (crossTerm B (horizontal i) (upright j)) +
    μ (crossTerm B (horizontal i) (upright i)) * μ (crossTerm B (upright i) (upright j)) = 0 := by
  by_cases n : j = i
  · subst j
    rw [diagonal_value,map_neg]
    ring
  obtain ⟨a,w,g,h⟩ := Moment.projection small (separated p) n
  have b : Blind w B :=
    ⟨fun k l => (read_vertical B w k l).symm.trans (h.yy k l),
     fun k => (read_entry B w k k).symm.trans (h.ty k)⟩
  let R := Moment.reading (transport B) μ
  have z := h.silent (fun k l => (read_entry B w k l).trans (b.mixed p k l)) R
  have t := (Moment.ty_square n R).symm.trans ((g (fun y => (μ y)^2)).trans z)
  have e : R (Moment.v i) (Moment.v i) = μ (square B i) := by
    simp [R,Moment.reading,transport,to_upright,square]
  rw [e] at t
  unfold R at t
  rw [read_entry,read_entry,read_vertical] at t
  exact (mul_eq_zero.mp t).resolve_left (by decide)

end Mettapedia.Combinatorics.WitnessRigidity.Chord
