import FourColor.Birkhoff

/-!
# Birkhoff elimination on two explicit complete boundary relations

The trace-elimination argument of Gonthier and Emery is separated from
global colouring minimality. Both relations are Kempe closed, and actual
cap witnesses supply the stated basis condition. The theorem finds one
common complete trace with the opposite orientation on the second side.
Geometric cap colourability is a separate obligation.
-/
namespace FourColor.BirkhoffJointBoundary

open Color

/-- A basis check supplies an actual trace missing from the tested live tree. -/
def BasisWitness (h : ℕ) (checkBasis : Ctree → Bool) (P : List Color → Prop) : Prop :=
  ∀ tree : Ctree, checkBasis tree = true → ∃ et : List Color,
    et.length = h ∧ P (completeTrace et) ∧ Ctree.mem tree (evenize et) = false

private theorem side_false {n : ℕ} {P : List Color → Prop}
    (closed : KempeClosed P) {checkBasis : Ctree → Bool}
    (basis : BasisWitness (n + 1) checkBasis P)
    {tree : Ctree} {gram : Gtree}
    (valid : KempeValid n (fun et => ¬ P et) tree .empty .empty gram)
    {et : List Color} (length : et.length = n + 1) (absent : ¬ P (completeTrace et))
    {next : Ctree → Gtree → Bool}
    (next_false : ∀ t g, KempeValid n (fun es => ¬ P es) t .empty .empty g → next t g = false)
    (checked : doBirkhoffCheck2 (n + 1) checkBasis et tree gram next = true) : False := by
  classical
  rw [doBirkhoffCheck2] at checked
  split_ifs at checked with zero
  simp only [Nat.add_sub_cancel,Bool.and_eq_true,Bool.or_eq_true] at checked
  obtain ⟨empty,choice⟩ := checked
  have proper : (0 : Color) ∉ evenize et := by
    rw [evenize,Hypermap.zero_mem_map_edgePerm]
    exact zero
  have restriction : ∀ es, Ctree.mem (Ctree.ofTrace (evenize et)) es = true →
      (¬ P (completeTrace es)) ∧ es.length = n + 1 := by
    intro es member
    have same : es = evenize et := (Ctree.mem_ofTrace _ proper es).mp member
    subst es
    refine ⟨?_,by rw [evenize,List.length_map]; exact length⟩
    rw [evenize,Hypermap.completeTrace_map]
    intro witness
    apply absent
    have restored := (closed _ witness).1 ((evenPerm et)⁻¹)
    rwa [map_map_edgePerm,inv_mul_cancel,map_one_edgePerm] at restored
  have restricted := kempeValid_restrict restriction valid
  obtain ⟨after,_⟩ := kempeTreeClosure_correct n (fun es => ¬ P es)
    (n + 1) tree (Ctree.ofTrace (evenize et)) gram restricted
  rw [Gtree.isEmpty_eq_true] at empty
  rcases choice with hit | continued
  · obtain ⟨es,size,witness,missing⟩ := basis _ hit
    obtain ⟨_,no,yes⟩ := kempeCoclosure_of_not_mem after size missing P closed witness
    exact no yes
  · rw [next_false _ _ (by rw [← empty]; exact after)] at continued
    simp at continued

private theorem loop_false {n : ℕ} {checkBasis : Ctree → Bool} :
    ∀ rounds (P Q : List Color → Prop), KempeClosed P → KempeClosed Q →
      BasisWitness (n + 1) checkBasis P → BasisWitness (n + 1) checkBasis Q →
      (∀ et, P et → ¬ Q et.reverse) →
      ∀ a ga b gb,
      KempeValid n (fun et => ¬ P et) a .empty .empty ga →
      KempeValid n (fun et => ¬ Q et) b .empty .empty gb →
      birkhoffCheck2 (n + 1) checkBasis rounds a ga b gb = false := by
  intro rounds
  induction rounds with
  | zero => intro P Q cp cq bp bq none a ga b gb va vb; rfl
  | succ rounds ih =>
    intro P Q cp cq bp bq none a ga b gb va vb
    have reverseNone : ∀ et, Q et → ¬ P et.reverse := by
      intro et yes no
      exact none et.reverse no (by simpa using yes)
    simp only [birkhoffCheck2]
    cases picked : ctreePickRev a b with
    | nil => rfl
    | cons e et =>
      have sum : (e :: et).sum = 0 := by
        rw [← picked]
        exact sum_ctreePickRev a b
      have length : et.length = n + 1 := by
        rcases length_ctreePickRev vb.proper a with empty | full
        · rw [picked] at empty
          simp at empty
        · rw [picked] at full
          simp only [List.length_cons] at full
          omega
      have first : completeTrace ((e :: et).dropLast) = e :: et :=
        Hypermap.completeTrace_dropLast (by simp) sum
      have last : et.sum = e := by
        have total : e + et.sum = 0 := by rw [← List.sum_cons]; exact sum
        have cancel : e + (e + et.sum) = e + 0 := by rw [total]
        rw [← add_assoc,Color.add_self,zero_add,add_zero] at cancel
        exact cancel
      have second : completeTrace et.reverse = (e :: et).reverse := by
        rw [completeTrace,List.sum_reverse,last]
        simp
      apply Bool.eq_false_iff.mpr
      intro checked
      rw [Bool.and_eq_true] at checked
      obtain ⟨left,right⟩ := checked
      have yesP : P (e :: et) := by
        by_contra absent
        rw [← first] at absent
        apply side_false cp bp va (by simp; omega) absent _ left
        intro t g valid
        exact ih Q P cq cp bq bp reverseNone b gb t g vb valid
      have yesQ : Q (e :: et).reverse := by
        by_contra absent
        rw [← second] at absent
        apply side_false cq bq vb (by simpa using length) absent _ right
        intro t g valid
        exact ih P Q cp cq bp bq none a ga t g va valid
      exact none _ yesP yesQ

/-- A successful checked elimination supplies one genuinely common complete trace. -/
theorem joint {n : ℕ} {checkBasis : Ctree → Bool} (rounds : ℕ)
    (checked : birkhoffCheck2 (n + 1) checkBasis rounds
      (initTree (n + 1)) (gtreeInitTree (n + 1))
      (initTree (n + 1)) (gtreeInitTree (n + 1)) = true)
    (P Q : List Color → Prop) (closedP : KempeClosed P) (closedQ : KempeClosed Q)
    (basisP : BasisWitness (n + 1) checkBasis P)
    (basisQ : BasisWitness (n + 1) checkBasis Q) : ∃ et, P et ∧ Q et.reverse := by
  classical
  by_contra missing
  have none : ∀ et, P et → ¬ Q et.reverse := by
    intro et a b
    exact missing ⟨et,a,b⟩
  have failed := loop_false rounds P Q closedP closedQ basisP basisQ none
    (initTree (n + 1)) (gtreeInitTree (n + 1))
    (initTree (n + 1)) (gtreeInitTree (n + 1))
    (kempeValid_init n _) (kempeValid_init n _)
  rw [failed] at checked
  contradiction

end FourColor.BirkhoffJointBoundary
