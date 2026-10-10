import Mettapedia.GraphTheory.FourColor.TriangularRefinementFaces

/-!
# Exact face lengths under triangular refinement

Original corner faces retain their coarse orbit lengths. Every other face
is hexagonal. The classification uses only the literal cell constructor,
edge mates and their involution; no spherical or colouring input is used.
-/

namespace Mettapedia.GraphTheory.FourColor.TriangularRefinementFaceLengths

open TriangularRefinement TriangularCellSubdivision TriangularRefinementFaces
open GoertzelV24HexFaceRungType
open Mettapedia.GraphTheory.EquivPermSameCycle

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {C : Type} [Fintype C] [DecidableEq C]
variable (A : Coarse C) {k : ℕ} [NeZero k]

theorem face_card_phi (d : TriangularRefinement.Dart C k) :
    ((map A).faceOrbit ((map A).phi d)).card = ((map A).faceOrbit d).card := by
  exact congrArg Finset.card ((map A).faceOrbit_of_mem
    ((map A).phi_mem_faceOrbit ((map A).mem_faceOrbit_self d)))

theorem six_card (d : TriangularRefinement.Dart C k)
    (closed : ((map A).phi ^ 6) d = d)
    (two : ((map A).phi ^ 2) d ≠ d) (three : ((map A).phi ^ 3) d ≠ d) :
    ((map A).faceOrbit d).card = 6 := by
  have cycle := faceOrbit_isCycleOn (map A) d
  have mem := (map A).mem_faceOrbit_self d
  have divides := (cycle.pow_apply_eq mem).mp closed
  have pos : 0 < ((map A).faceOrbit d).card := Finset.card_pos.mpr ⟨d,mem⟩
  have bounded : ((map A).faceOrbit d).card ≤ 6 := Nat.le_of_dvd (by decide) divides
  have notTwo : ¬ ((map A).faceOrbit d).card ∣ 2 :=
    fun h => two ((cycle.pow_apply_eq mem).mpr h)
  have notThree : ¬ ((map A).faceOrbit d).card ∣ 3 :=
    fun h => three ((cycle.pow_apply_eq mem).mpr h)
  interval_cases h : ((map A).faceOrbit d).card
  · exact False.elim (notTwo (by simp))
  · exact False.elim (notTwo (by simp))
  · exact False.elim (notThree (by simp))
  · norm_num [h] at divides
  · norm_num [h] at divides
  · rfl

def coarseFace (q : C × Fin 3) : Finset (C × Fin 3) :=
  Finset.univ.filter (fun x => (coarsePhi A).SameCycle q x)

@[simp] theorem mem_coarseFace (q x : C × Fin 3) :
    x ∈ coarseFace A q ↔ (coarsePhi A).SameCycle q x := by simp [coarseFace]

theorem coarseFace_cycle (q : C × Fin 3) :
    (coarsePhi A).IsCycleOn (coarseFace A q) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x hx
    exact (mem_coarseFace A _ _).mpr
      (((mem_coarseFace A _ _).mp hx).trans (step_right _ x))
  · intro x hx y hy eq
    exact (coarsePhi A).injective eq
  · intro x hx
    refine ⟨(coarsePhi A).symm x,?_,by simp⟩
    exact (mem_coarseFace A _ _).mpr
      (((mem_coarseFace A _ _).mp hx).trans (step_right_inv _ x))
  · intro x hx y hy
    exact ((mem_coarseFace A _ _).mp hx).symm.trans ((mem_coarseFace A _ _).mp hy)

omit [Fintype C] [DecidableEq C] in
theorem corner_injective : Function.Injective (corner (C := C) (k := k)) := by
  intro q r eq
  apply Prod.ext
  · exact congrArg (fun d : TriangularRefinement.Dart C k => d.1) eq
  · have same := congrArg (fun d : TriangularRefinement.Dart C k => d.2.2) eq
    simpa only [corner,boundaryDart_side] using same

/-- The refinement retains the whole original corner orbit, including its
length, rather than merely bounding it by a coarse period. -/
theorem corner_card (q : C × Fin 3) :
    ((map A).faceOrbit (corner (k := k) q)).card = (coarseFace A q).card := by
  have fine := faceOrbit_isCycleOn (map A) (corner (k := k) q)
  have coarse := coarseFace_cycle A q
  have fm := (map A).mem_faceOrbit_self (corner (k := k) q)
  have cm : q ∈ coarseFace A q :=
    (mem_coarseFace A q q).mpr (Equiv.Perm.SameCycle.refl _ _)
  have fp : ((map A).phi ^ (coarseFace A q).card) (corner (k := k) q) = corner q := by
    rw [corner_pow,coarse.pow_card_apply cm]
  have cp : (coarsePhi A ^ ((map A).faceOrbit (corner (k := k) q)).card) q = q := by
    apply corner_injective (k := k)
    rw [← corner_pow]
    exact fine.pow_card_apply fm
  exact Nat.dvd_antisymm ((fine.pow_apply_eq fm).mp fp) ((coarse.pow_apply_eq cm).mp cp)

set_option maxHeartbeats 600000 in
theorem half_step_down (c : C) (s : Fin 3) (t : Fin k) (ht : 0 < t.val) :
    ((map A).phi (c,turn (boundaryDart s (reverse t)))).2.1.1.1 = true := by
  fin_cases s
  · change ((map A).phi (c,turn (boundaryDart (0 : Fin 3) (reverse t)))).2.1.1.1 = true
    simp only [boundaryDart_zero,turn]
    change ((map A).phi (c,(up k (reverse t).val 0 (by omega),1))).2.1.1.1 = true
    rw [phi_up_one A c _ _ _ (by dsimp [reverse]; omega)]
    rfl
  · change ((map A).phi (c,turn (boundaryDart (1 : Fin 3) (reverse t)))).2.1.1.1 = true
    simp only [boundaryDart_one,reverse_reverse,turn]
    change ((map A).phi (c,(up k t.val (reverse t).val (by dsimp [reverse]; omega),2))).2.1.1.1 = true
    rw [phi_up_two A c _ _ _ ht]
    rfl
  · change ((map A).phi (c,turn (boundaryDart (2 : Fin 3) (reverse t)))).2.1.1.1 = true
    simp only [boundaryDart_two,reverse_reverse,turn]
    change ((map A).phi (c,(up k 0 t.val (by omega),0))).2.1.1.1 = true
    rw [phi_up_zero A c _ _ _ ht]
    rfl

theorem boundary_six (c : C) (s : Fin 3) (t : Fin k) (ht : 0 < t.val) :
    ((map A).faceOrbit (c,boundaryDart s t)).card = 6 := by
  apply six_card A
  · rw [show (map A).phi ^ 6 = (map A).phi ^ 3 * (map A).phi ^ 3 by group]
    simp only [Equiv.Perm.mul_apply]
    rw [boundary_three A c s t ht,
      boundary_three A _ _ _ (complement_positive t ht),complement_twice]
    exact congrArg (fun q : C × Fin 3 => (q.1,boundaryDart q.2 t)) (A.involutive (c,s))
  · intro eq
    have same := congrArg (fun d : TriangularRefinement.Dart C k => d.2.1.1.1) eq
    have second : (((map A).phi ^ 2) (c,boundaryDart s t)).2.1.1.1 = true := by
      simp only [pow_two,Equiv.Perm.mul_apply,phi_boundary]
      exact half_step_down A _ _ t ht
    have original : (boundaryDart s t).1.1.1 = false := by
      fin_cases s <;> simp [boundaryDart,up]
    rw [second,original] at same
    contradiction
  · intro eq
    rw [boundary_three A c s t ht] at eq
    exact A.separate (c,s) (congrArg (fun d : TriangularRefinement.Dart C k => d.1) eq)

set_option maxHeartbeats 800000 in
theorem down_six (c : C) (i j : ℕ) (h : i+j+1 < k) (s : Fin 3) :
    ((map A).faceOrbit (c,(down k i j h,s))).card = 6 := by
  fin_cases s
  · change ((map A).faceOrbit (c,(down k i j h,0))).card = 6
    by_cases hj : 0 < j
    · apply six_card A
      · simp only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply]
        rw [phi_down_zero,phi_up_zero A c _ _ _ hj,phi_down_two,
          phi_up_two A c _ _ _ (by omega)]
        simp only [Nat.add_sub_cancel]
        rw [phi_down_one]
        simp only [show j-1+1 = j by omega]
        rw [phi_up_one A c _ _ _ h]
      · intro eq
        simp only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] at eq
        rw [phi_down_zero,phi_up_zero A c _ _ _ hj] at eq
        have same := congrArg (fun d : TriangularRefinement.Dart C k => d.2.2) eq
        exact (by decide : (2 : Fin 3) ≠ 0) same
      · intro eq
        simp only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] at eq
        rw [phi_down_zero,phi_up_zero A c _ _ _ hj,phi_down_two] at eq
        have same := congrArg (fun d : TriangularRefinement.Dart C k => d.2.1.1.1) eq
        contradiction
    · have zero : j = 0 := by omega
      subst j
      rw [← face_card_phi A,phi_down_zero]
      have same : (up k (i+1) 0 (by omega), (0 : Fin 3)) =
          boundaryDart 0 (⟨i+1,by omega⟩ : Fin k) := by simp
      rw [same]
      exact boundary_six A c 0 _ (by simp)
  · change ((map A).faceOrbit (c,(down k i j h,1))).card = 6
    by_cases hi : i+j+2 < k
    · apply six_card A
      · simp only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply]
        rw [phi_down_one,phi_up_one A c _ _ _ (by omega),phi_down_zero,
          phi_up_zero A c _ _ _ (by omega)]
        simp only [Nat.add_sub_cancel]
        rw [phi_down_two,phi_up_two A c _ _ _ (by omega)]
        simp
      · intro eq
        simp only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] at eq
        rw [phi_down_one,phi_up_one A c _ _ _ (by omega)] at eq
        have same := congrArg (fun d : TriangularRefinement.Dart C k => d.2.2) eq
        exact (by decide : (0 : Fin 3) ≠ 1) same
      · intro eq
        simp only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] at eq
        rw [phi_down_one,phi_up_one A c _ _ _ (by omega),phi_down_zero] at eq
        have same := congrArg (fun d : TriangularRefinement.Dart C k => d.2.1.1.1) eq
        contradiction
    · have edge : i+j+2 = k := by omega
      rw [← face_card_phi A,phi_down_one]
      have same : (up k i (j+1) (by omega), (1 : Fin 3)) =
          boundaryDart 1 (⟨j+1,by omega⟩ : Fin k) := by
        simp only [boundaryDart_one]
        have value : (reverse (⟨j+1,by omega⟩ : Fin k)).val = i := by
          dsimp [reverse]
          omega
        simp only [value]
      rw [same]
      exact boundary_six A c 1 _ (by simp)
  · change ((map A).faceOrbit (c,(down k i j h,2))).card = 6
    by_cases hi : 0 < i
    · apply six_card A
      · simp only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply]
        rw [phi_down_two,phi_up_two A c _ _ _ hi,phi_down_one,
          phi_up_one A c _ _ _ (by omega),phi_down_zero]
        simp only [show i-1+1 = i by omega]
        rw [phi_up_zero A c _ _ _ (by omega)]
        simp
      · intro eq
        simp only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] at eq
        rw [phi_down_two,phi_up_two A c _ _ _ hi] at eq
        have same := congrArg (fun d : TriangularRefinement.Dart C k => d.2.2) eq
        exact (by decide : (1 : Fin 3) ≠ 2) same
      · intro eq
        simp only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] at eq
        rw [phi_down_two,phi_up_two A c _ _ _ hi,phi_down_one] at eq
        have same := congrArg (fun d : TriangularRefinement.Dart C k => d.2.1.1.1) eq
        contradiction
    · have zero : i = 0 := by omega
      subst i
      rw [← face_card_phi A,phi_down_two]
      have same : (up k 0 j (by omega), (2 : Fin 3)) =
          boundaryDart 2 (⟨k-1-j,by omega⟩ : Fin k) := by
        simp only [boundaryDart_two]
        have value : (reverse (⟨k-1-j,by omega⟩ : Fin k)).val = j := by
          dsimp [reverse]
          omega
        simp only [value]
      rw [same]
      exact boundary_six A c 2 _ (by dsimp; omega)

theorem boundary_cases
    (short : ∀ q, (coarseFace A q).card = 5 ∨ (coarseFace A q).card = 6)
    (c : C) (s : Fin 3) (t : Fin k) :
    ((map A).faceOrbit (c,boundaryDart s t)).card = 5 ∨
      ((map A).faceOrbit (c,boundaryDart s t)).card = 6 := by
  by_cases ht : t.val = 0
  · have zero : t = 0 := Fin.ext (by simpa using ht)
    rw [zero]
    change ((map A).faceOrbit (corner (k := k) (c,s))).card = 5 ∨
      ((map A).faceOrbit (corner (k := k) (c,s))).card = 6
    rw [corner_card]
    exact short (c,s)
  · exact Or.inr (boundary_six A c s t (by omega))

set_option maxHeartbeats 600000 in
theorem up_cases
    (short : ∀ q, (coarseFace A q).card = 5 ∨ (coarseFace A q).card = 6)
    (c : C) (i j : ℕ) (h : i+j < k) (s : Fin 3) :
    ((map A).faceOrbit (c,(up k i j h,s))).card = 5 ∨
      ((map A).faceOrbit (c,(up k i j h,s))).card = 6 := by
  by_cases boundary : Boundary (up k i j h,s)
  · have eq := boundaryDart_segment (up k i j h,s) boundary
    rw [← eq]
    exact boundary_cases A short c s _
  · fin_cases s
    · change ((map A).faceOrbit (c,(up k i j h,0))).card = 5 ∨
        ((map A).faceOrbit (c,(up k i j h,0))).card = 6
      have positive : 0 < j := by simp [Boundary,up] at boundary; omega
      right
      rw [← face_card_phi A,phi_up_zero A c i j h positive]
      exact down_six A c i (j-1) _ 2
    · change ((map A).faceOrbit (c,(up k i j h,1))).card = 5 ∨
        ((map A).faceOrbit (c,(up k i j h,1))).card = 6
      have interior : i+j+1 < k := by simp [Boundary,up] at boundary; omega
      right
      rw [← face_card_phi A,phi_up_one A c i j h interior]
      exact down_six A c i j interior 0
    · change ((map A).faceOrbit (c,(up k i j h,2))).card = 5 ∨
        ((map A).faceOrbit (c,(up k i j h,2))).card = 6
      have positive : 0 < i := by simp [Boundary,up] at boundary; omega
      right
      rw [← face_card_phi A,phi_up_two A c i j h positive]
      exact down_six A c (i-1) j _ 1

/-- Coarse five/six-face geometry supplies the corresponding global fine
guard at every positive frequency. All new face orbits are accounted for. -/
theorem short_faces_of_coarse
    (short : ∀ q, (coarseFace A q).card = 5 ∨ (coarseFace A q).card = 6) :
    ∀ d : (map (k := k) A).D,
      ((map A).faceOrbit d).card = 5 ∨ ((map A).faceOrbit d).card = 6 := by
  rintro ⟨c,⟨⟨⟨b,i,j⟩,bound⟩,s⟩⟩
  cases b
  · have h : i.val+j.val < k := by simpa using bound
    change ((map A).faceOrbit (c,(up k i.val j.val h,s))).card = 5 ∨
      ((map A).faceOrbit (c,(up k i.val j.val h,s))).card = 6
    exact up_cases A short c i.val j.val h s
  · have h : i.val+j.val+1 < k := by simpa using bound
    change ((map A).faceOrbit (c,(down k i.val j.val h,s))).card = 5 ∨
      ((map A).faceOrbit (c,(down k i.val j.val h,s))).card = 6
    exact Or.inr (down_six A c i.val j.val h s)

end
end Mettapedia.GraphTheory.FourColor.TriangularRefinementFaceLengths
