import Mettapedia.Combinatorics.WitnessRigidity.PrefixRankRegular

/-!
# Boundary cases for ordered products

An empty product can only return an entry of the identity. A program
of width zero has no start state. A coefficient test outside its promised
box can discard an entire nonzero polynomial.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixRank
open Matrix Finset
open scoped Classical
open MvPolynomial

namespace Controls

theorem empty_word :
    let f : Word Unit 0 → ℚ := fun _ => 2
    Bounded f 1 ∧ ∀ w, ¬ Realizes f w := by
  intro f
  constructor
  · intro m _
    exact (rank_le_card_width _).trans (by simp [Word])
  · rintro w ⟨M,i,j,e⟩
    have eq := e (fun _ => ())
    simp [f,run,Matrix.one_apply] at eq
    split at eq <;> norm_num at eq

theorem zero_width :
    let f : Word Bool 1 → ℚ := fun _ => 0
    Bounded f 0 ∧ ¬Realizes f 0 := by
  intro f
  constructor
  · intro m _
    have zero : cut f m = 0 := rfl
    simp [zero]
  · rintro ⟨_,i,_⟩
    exact Fin.elim0 i

noncomputable def high (D : ℕ) : MvPolynomial (Fin 1) ℚ :=
  monomial (Finsupp.single 0 (D+1)) 1

theorem outside (D : ℕ) :
    table D (high D) = (fun _ => 0) ∧ high D ≠ 0 ∧
      (∀ w, ¬ ProductForm D (high D) w) ∧ AnyDegree (high D) 1 := by
  let t : Fin 1 →₀ ℕ := Finsupp.single 0 (D+1)
  have read : (high D).coeff t = 1 := by simp [high,t]
  have atZero : t 0 = D+1 := by simp [t]
  have ne : (high D).coeff t ≠ 0 := read.trans_ne one_ne_zero
  refine ⟨?_,fun e => ne (by simp [e]),?_,?_⟩
  · funext x
    have other : t ≠ exponent x := by
      intro e
      have q := (x 0).isLt
      rw [e,exponent_apply] at atZero
      omega
    exact (coeff_monomial _ _ _).trans (ite_eq_right other)
  · intro w h
    have le := ((product_iff _ _).mp h).1 t ne 0
    omega
  · obtain ⟨d,hd⟩ := inBox_exists (high D)
    apply (any_iff hd).mpr
    let M : Layers (Powers d) ℚ 1 1 :=
      fun _ a => Matrix.of fun _ _ => table d (high D) (fun _ => a)
    refine ⟨M,0,0,fun x => ?_⟩
    have same : (fun _ : Fin 1 => x 0) = x := by funext l; rw [Subsingleton.elim l 0]
    simp [run,M,same]

theorem specialization_drop :
    ∃ M : Matrix Unit Unit (Polynomial ℚ),
      (M.map (algebraMap (Polynomial ℚ) (RatFunc ℚ))).rank = 1 ∧
      (M.map (Polynomial.eval 0)).rank = 0 := by
  let M : Matrix Unit Unit (Polynomial ℚ) := Matrix.of fun _ _ => Polynomial.X
  refine ⟨M,?_,?_⟩
  · have ne : (M.map (algebraMap (Polynomial ℚ) (RatFunc ℚ))).det ≠ 0 := by
      rw [det_unique]
      exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ))).mpr
        Polynomial.X_ne_zero
    simpa using rank_of_det_ne_zero ne
  · have e : M.map (Polynomial.eval 0) = 0 := by ext; simp [M]
    simp [e]

end Controls

end Mettapedia.Combinatorics.WitnessRigidity.PrefixRank
