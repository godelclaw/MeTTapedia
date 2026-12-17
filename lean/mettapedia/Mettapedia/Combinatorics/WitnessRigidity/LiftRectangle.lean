import Mettapedia.Combinatorics.WitnessRigidity.LiftCharge

/-!
# Translating a common correction into polar tests

Only four single letters and their sixteen doubles per pair of sites
are needed. The correction scalar can vary with the two sites. A
forbidden value remains forbidden in the presence of either one or
two unrelated nonzero letters.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Lift

variable {I X Y Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z] {q : X → Y}

structure Rectangle (I Z : Type*) [AddCommGroup Z] [Module F Z] (q : X → Y) where
  quad : Quadratic q
  zero : q 0 = 0
  up : Z →ₗ[F] X
  E : Z
  f : I → Four X
  label : I → I → F
  sym : ∀ i j, label i j = label j i
  vert : ∀ i, ∃ a b, up a = (f i).s ∧ up b = (f i).r
  single : ∀ i x, (f i).mem x → q x = 0
  pair : ∀ i j, i ≠ j → ∀ x, (f i).mem x → ∀ y, (f j).mem y →
    q (x+y+label i j • up E) = 0
  reject : ∀ i, q (f i).v ≠ 0
  reject_one : ∀ i j, i ≠ j → q ((f j).a + (f i).v) ≠ 0
  reject_two : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    q ((f j).a+(f k).a+label j k • up E + (f i).v) ≠ 0

namespace Rectangle

variable (R : Rectangle I Z q) {i j : I}

omit [Module F Y] in
theorem flat (ne : i ≠ j) {y : X} (hy : (R.f j).mem y) {x : X} (hx : (R.f i).mem x) :
    polar q (y + R.label i j • R.up R.E) x = -q (y + R.label i j • R.up R.E) := by
  rw [← zero_sub,R.zero.symm,← increment (R.single i x hx),← add_assoc]
  exact R.pair i j ne _ hx y hy

theorem differences (ne : i ≠ j) {y : X} (hy : (R.f j).mem y) :
    let a := R.label i j
    polar q (R.f i).v y = -(a • polar q (R.f i).v (R.up R.E)) ∧
    polar q (R.f i).w y = -(a • polar q (R.f i).w (R.up R.E)) := by
  have t := (R.f i).differences R.quad (y + R.label i j • R.up R.E)
    (fun x hx => (R.flat ne hy hx).trans (R.flat ne hy (.inl rfl)).symm)
  have f (u : X) (p : polar q (y + R.label i j • R.up R.E) u = 0) :
      polar q u y = -(R.label i j • polar q u (R.up R.E)) := by
    rw [symmetric,R.quad,trit_scale (R.quad u)] at p
    exact eq_neg_of_add_eq_zero_left p
  exact ⟨f _ t.1,f _ t.2.2.1⟩

theorem columns (ne : i ≠ j) :
    polar q (R.f i).v (R.f j).r = 0 ∧ polar q (R.f i).w (R.f j).r = 0 ∧
    polar q (R.f i).v (R.f j).s =
      -(R.label i j • polar q (R.f i).v (R.up R.E)) := by
  have a := R.differences ne (y := (R.f j).a) (.inl rfl)
  have v := (R.f j).differences R.quad (R.f i).v
    (fun y hy => (R.differences ne hy).1.trans a.1.symm)
  have w := (R.f j).differences R.quad (R.f i).w
    (fun y hy => (R.differences ne hy).2.trans a.2.symm)
  exact ⟨v.2.1,w.2.1,v.2.2.2.trans a.1⟩

def tests : Tests I Y where
  diag i := q (R.f i).v
  dir i := polar q (R.f i).v (R.up R.E)
  label := R.label
  sym := R.sym
  nz := R.reject
  edge i j ne h := by
    apply R.reject_one i j ne
    rw [increment (R.single j _ (.inl rfl)),R.zero,zero_sub,h]
    exact (R.differences ne (.inl rfl)).1
  face i j k a b c h := by
    apply R.reject_two i j k a b c
    rw [increment (R.pair j k c _ (.inl rfl) _ (.inl rfl)), R.zero,zero_sub,h,
      R.quad,R.quad,trit_scale (R.quad _),(R.differences a (.inl rfl)).1,
      (R.differences b (.inl rfl)).1,sub_smul,add_smul]
    abel

theorem bound [Fintype I] [Module.Finite F Z] (R : Rectangle I Z q) :
    Fintype.card I ≤ Module.finrank F Z + 1 := by
  classical
  choose s r hs hr using R.vert
  let C := Finset.univ.filter fun i => polar q (R.f i).r (R.f i).w = 0
  have mem (i) : i ∈ C ↔ polar q (R.f i).r (R.f i).w = 0 := by simp [C]
  let z (i) := if i ∈ C then s i else r i
  let row (i) := (R.quad.lin (if i ∈ C then (R.f i).v else (R.f i).w)).comp R.up
  suffices Nonempty (Charge R.tests Z) by
    obtain ⟨A⟩ := this
    exact A.bound
  refine ⟨⟨C,z,R.E,row,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i hi
    have d := (R.f i).value R.quad R.zero (R.single i)
    rw [(mem i).mp hi,add_zero] at d
    simp [row,z,hi,hs,tests,d]
  · intro i hi j hj ne
    simpa [row,z,hi,hj,hs,tests] using (R.columns ne).2.2
  · intro i hi
    simp [row,hi,tests]
  · intro i hi j hj
    have ne : i ≠ j := by rintro rfl; contradiction
    simpa [row,z,hi,hj,hr] using (R.columns ne).1
  · intro i hi
    simp [row,z,hi,hr,symmetric (R.f i).w,← mem]
  intro i hi j hj ne
  simpa [row,z,hi,hj,hr] using (R.columns ne).2.1

end Rectangle
end Mettapedia.Combinatorics.WitnessRigidity.Lift
