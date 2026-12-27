import Mettapedia.Combinatorics.WitnessRigidity.TightWeightsFrame

/-!
# All maximal Plücker coordinates on the target columns must survive

Any nonzero constant relation can be chosen as a replacement row.
Consequently restriction to any set of sufficiently many target columns
detects it.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TightWeights
open Finset Matrix MvPolynomial PrimitiveRows MonomialChart
open scoped Classical

variable {r : ℕ} {σ K I J : Type*}

open WideMinors

variable [Field K] {A B : Table r J (Poly σ K)} {s : Finset (Fin r)}

theorem replace_relation (big : Large A) {v : J → K} (mem : v ∈ constants A)
    (ne : v ≠ 0) :
    ∃ (s : Finset (Fin r)), ∃ B, Frame A s B ∧ Closed A s B ∧ ∃ i ∈ s, B i = C ∘ v := by
  obtain ⟨s,T,f,sat⟩ := big.close
  have ht := (f.sub.same big f.full).mp (show Member A (C ∘ v) from mem)
  obtain ⟨c,hc⟩ := f.full
  have exists_row : ∃ i, Large (T.updateRow i (C ∘ v)) := by
    by_contra! no
    have zero (i) : minors (T.updateRow i (C ∘ v)) c = 0 := by
      by_contra h
      exact no i ⟨c,h⟩
    have exp := ht.expand c
    simp only [zero,zero_smul,sum_const_zero] at exp
    apply ne
    funext j
    have e := congrFun exp.symm j
    simp only [Pi.smul_apply,Function.comp_apply,smul_eq_mul,Pi.zero_apply,mul_eq_zero,
      hc,false_or] at e
    exact C_injective σ K (by rw [e,Pi.zero_apply,map_zero])
  obtain ⟨i,hi⟩ := exists_row
  have inside : i ∈ s := by
    by_contra out
    exact sat _ ⟨v,rfl⟩ mem i out hi
  have f' := f.replace (v := C ∘ v) ⟨v,rfl⟩ mem hi
  rw [insert_eq_of_mem inside] at f'
  exact ⟨s,_,f',maximal big f' (sat.count big f).symm,i,inside,updateRow_self⟩

variable [Fintype J] {τ : Type*} {φ : Poly σ K →+* Poly τ K} {j : Fin r → J}

theorem Attains.visible (hit : Attains (A.map φ) j) (h : Chart φ) (big : Large A)
    (terms : Monomials (A.map φ)) (dirs : Directions A)
    {v : J → K} (mem : v ∈ constants A) (ne : v ≠ 0)
    {t : Finset (Fin r)} (zero : ∀ l ∉ t, v (j l) = 0) :
    r - WideMinors.count A < t.card := by
  obtain ⟨s,T,f,sat,i,hi,eq⟩ := replace_relation big mem ne
  obtain ⟨desc⟩ := describe h f terms j
  rw [sat.count big f]
  apply (hit.every h big dirs f sat).visible desc hi
  intro l out
  simp only [submatrix_apply,id_eq,Matrix.map_apply,eq,Function.comp_apply,zero l out,map_zero]

theorem Attains.detects (hit : Attains (A.map φ) j) (h : Chart φ) (big : Large A)
    (terms : Monomials (A.map φ)) (dirs : Directions A)
    {v : J → K} (mem : v ∈ constants A)
    {t : Finset (Fin r)} (enoughCols : WideMinors.count A ≤ t.card)
    (zero : ∀ l ∈ t, v (j l) = 0) : v = 0 := by
  by_contra ne
  have le := hit.visible h big terms dirs mem ne (t := tᶜ)
    (fun l out => zero l (by simpa using out))
  rw [card_compl,Fintype.card_fin] at le
  exact (Nat.not_lt_of_le (Nat.sub_le_sub_left enoughCols r)) le

end Mettapedia.Combinatorics.WitnessRigidity.TightWeights
