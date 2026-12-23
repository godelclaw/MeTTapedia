import Mettapedia.Combinatorics.WitnessRigidity.ChordLine

/-!
# The three derivative matchings occupy the same affine line
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Chord
open scoped Classical
open Finset Module Cross Cross.Ternary Turn
variable {I Y : Type*} [AddCommGroup Y] [Module F Y]

variable {a v : I → Y} {μ : Form Y} {u C : Y} {S : Set I}

theorem frame (h : Pattern a v) (p : Probes a v) (m : ∀ i, i ∈ S ↔ On μ u C (v i)) :
    Frame C (fun i : S => point μ (v i)) (fun i : S => a i) := by
  have loc (i : S) := (m i).mp i.property
  have link {i j : S} (n : j ≠ i) (e : point μ (v i) = point μ (v j)) : Link v i j :=
    ⟨fun g => n (Subtype.ext g),fun g => (loc i).1 (by rw [g,map_zero]),
      ((point_eq (loc i).1 (loc j).1).mp e).symm⟩
  refine ⟨fun i j k => two_values p (loc i) (loc j) (loc k),?_,?_,?_,?_⟩
  · intro i n
    obtain ⟨j,l⟩ := h.match_of_both i (fun g => (loc i).1 (by rw [g,map_zero])) n
    have q := (loc i).transfer l.rel
    exact ⟨⟨j,(m j).mpr q⟩,fun g => l.diff (congrArg Subtype.val g),
      (point_eq (loc i).1 q.1).mpr l.rel.symm⟩
  · intro i j e
    by_cases n : j = i
    · rw [n]
    exact h.same (link n e)
  · exact fun _ _ _ n t e f => Subtype.ext (h.unique (link n e) (link t f))
  · exact fun i j k n e d => disjoint p (loc i) (loc k) d (h.active (link n e))

theorem line_sum {v w : Y} (z : μ C = 0) (e : ∃ t : F, w = t • C) :
    point μ v + point μ (v+w) + point μ (v+(-1 : F) • w) = 0 := by
  obtain ⟨t,h⟩ := e
  have g : (-1 : F) • w = (-t) • C := by rw [h,neg_smul,one_smul,neg_smul]
  rw [shifted z t h,shifted z (-t) g,mul_neg,neg_smul]
  linear_combination (norm := abel) third (point μ v)

variable [DecidableEq I] [Fintype I] {d : Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {c : Word I} {i : I}

def square (B : Word I →ₗ[F] Word I →ₗ[F] Y) (i : I) := B (upright i) (upright i)

def narrow (B : Word I →ₗ[F] Word I →ₗ[F] Y) (i : I) :=
  ∀ k, ∃ t : F, crossTerm B (upright i) (upright k) = t • square B i

omit [Fintype I] in
theorem diagonal_value (B : Word I →ₗ[F] Word I →ₗ[F] Y) (i : I) :
    crossTerm B (upright i) (upright i) = -square B i := twice _

theorem confined (p : Test d 0 B) (s : signs c) (l : narrow B i)
    (z : μ (square B i) = 0) : μ (D 0 B c i) = 0 := by
  by_contra n
  let C := square B i
  let u := point μ (D 0 B c i)
  let H := {k | On μ u C (D 0 B c k)}
  let j : H := ⟨i,n,0,by simp [u]⟩
  have hz : C ≠ 0 := by
    have t := square_ne p i
    rw [diagonal_value,neg_ne_zero] at t
    exact t
  have f (t : F) : Frame C (fun k : H => point μ (D 0 B (rise c i t) k))
      (fun k : H => A 0 B (rise c i t) k) := by
    apply frame (p.pattern (rise_signs s i t)) (probes p (rise_signs s i t)) (u := u)
    intro k
    obtain ⟨m,e⟩ := l k
    rw [rise_D,On.shift z (t*m) (by rw [e,mul_smul])]
    exact Iff.rfl
  have g : Frame C (fun k : H => point μ (D 0 B c k)) (fun k : H => A 0 B c k) :=
    frame (p.pattern s) (probes p s) (u := u) (fun _ => Iff.rfl)
  refine g.line (f 1) (f (-1)) ?_ hz (i := j) ?_ ?_
  · intro k
    rw [rise_D,rise_D,one_smul]
    exact line_sum z (l k)
  · change A 0 B c i + A 0 B (rise c i 1) i + A 0 B (rise c i (-1)) i = C
    rw [radial_sum,diagonal_value,neg_neg]
  · intro k nk
    exact neighbor_sum 0 B c (fun e => nk (Subtype.ext e))

end Mettapedia.Combinatorics.WitnessRigidity.Chord
