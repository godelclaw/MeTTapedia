import Mettapedia.Combinatorics.WitnessRigidity.TightWeightsFrame

/-!
# Exposing a row by exchanging retained coordinates

If some column vector annihilates the constant space and sees the
original row, a maximal presentation can retain this row.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TightWeights
open Finset Matrix MvPolynomial PrimitiveRows MonomialChart
open scoped Classical

variable {r : ℕ} {σ K I J : Type*}

open WideMinors

variable [Field K] {A B : Table r J (Poly σ K)} {s : Finset (Fin r)}

theorem trade (f : Frame A s B) {i k : Fin r} (hi : i ∈ s) (hk : k ∉ s)
    (live : Large (B.updateRow k (A i))) :
    ∃ (t : Finset (Fin r)), ∃ T, Frame A t T ∧ t.card = s.card ∧ i ∉ t := by
  let t := insert k (s.erase i)
  let p := Equiv.swap i k
  let T := (B.updateRow k (A i)).submatrix p id
  have ne : i ≠ k := fun e => hk (e ▸ hi)
  have Ti : T i = A i := by
    change (B.updateRow k (A i)) (p i) = _
    rw [show p i = k from Equiv.swap_apply_left _ _,updateRow_self]
  have Tk : T k = B i := by
    change (B.updateRow k (A i)) (p k) = _
    rw [show p k = i from Equiv.swap_apply_right _ _,updateRow_ne ne]
  have other (j : Fin r) (ji : j ≠ i) (jk : j ≠ k) : T j = B j := by
    change (B.updateRow k (A i)) (p j) = _
    rw [show p j = j from Equiv.swap_apply_of_ne_of_ne ji jk,updateRow_ne jk]
  have size : t.card = s.card := by
    rw [show t = insert k (s.erase i) from rfl,card_insert_of_notMem
      (show k ∉ s.erase i from fun h => hk (mem_erase.mp h).2),card_erase_add_one hi]
  refine ⟨t,T,⟨?_,?_,?_,?_⟩,size,by simp [t,ne]⟩
  · obtain ⟨c,hc⟩ := live
    refine ⟨c,?_⟩
    change (((B.updateRow k (A i)).submatrix id c).submatrix p id).det ≠ 0
    rw [det_permute]
    exact mul_ne_zero (((Equiv.Perm.sign p).isUnit.map (Int.castRingHom (Poly σ K))).ne_zero) hc
  · intro j
    by_cases ji : j = i
    · rw [ji,Ti]
      exact reflexive A i
    by_cases jk : j = k
    · rw [jk,Tk]
      exact f.sub _
    rw [other j ji jk]
    exact f.sub _
  · intro j out
    by_cases ji : j = i
    · rw [ji,Ti]
    have jk : j ≠ k := fun e => out (mem_insert.mpr (.inl e))
    rw [other j ji jk,f.keep j (fun h => out (mem_insert_of_mem (mem_erase.mpr ⟨ji,h⟩)))]
  · intro j mem
    rcases mem_insert.mp mem with rfl | old
    · rw [Tk]
      exact f.fixed _ hi
    obtain ⟨ji,hj⟩ := mem_erase.mp old
    rw [other j ji (fun e => hk (e ▸ hj))]
    exact f.fixed _ hj

variable [Fintype J]

def Blind (A : Table r J (Poly σ K)) (y : J → Poly σ K) :=
  ∀ v ∈ constants A, (C ∘ v) ⬝ᵥ y = 0

theorem Blind.fixed {y : J → Poly σ K} (blind : Blind A y) (f : Frame A s B)
    {i : Fin r} (hi : i ∈ s) : B i ⬝ᵥ y = 0 := by
  obtain ⟨v,e⟩ := f.fixed i hi
  rw [e]
  apply blind
  change Member A (C ∘ v)
  rw [← e]
  exact f.sub i

theorem Blind.expose {y : J → Poly σ K} (blind : Blind A y) (big : Large A)
    {i : Fin r} (live : A i ⬝ᵥ y ≠ 0) :
    ∃ (s : Finset (Fin r)), ∃ T, Frame A s T ∧ Closed A s T ∧ i ∉ s := by
  obtain ⟨s,T,f,sat⟩ := big.close
  by_cases hi : i ∈ s
  · have mem := (f.sub.same big f.full).mp (reflexive A i)
    obtain ⟨c,hc⟩ := f.full
    have swap : ∃ k ∉ s, Large (T.updateRow k (A i)) := by
      by_contra! no
      have exp := congrArg (fun w => w ⬝ᵥ y) (mem.expand c)
      simp only [sum_dotProduct,smul_dotProduct,smul_eq_mul] at exp
      apply mul_ne_zero hc live
      rw [← exp]
      apply sum_eq_zero
      intro k _
      by_cases hk : k ∈ s
      · rw [blind.fixed f hk,mul_zero]
      have z : minors (T.updateRow k (A i)) c = 0 := by
        by_contra ne
        exact no k hk ⟨c,ne⟩
      rw [z,zero_mul]
    obtain ⟨k,hk,h⟩ := swap
    obtain ⟨t,M,g,card,out⟩ := trade f hi hk h
    exact ⟨t,M,g,maximal big g (card.trans (sat.count big f).symm),out⟩
  exact ⟨s,T,f,sat,hi⟩

theorem Attains.injective {τ : Type*} {φ : Poly σ K →+* Poly τ K} {j : Fin r → J}
    (hit : Attains (A.map φ) j) (h : Chart φ) (big : Large A)
    (terms : Monomials (A.map φ)) (dirs : Directions A) (pos : 0 < WideMinors.count A)
    {y : J → Poly σ K} (blind : Blind A y) {i : Fin r} (live : A i ⬝ᵥ y ≠ 0)
    (nz : ∀ l, (A.map φ) i (j l) ≠ 0) :
    Function.Injective ((A.map φ) i ∘ j) := by
  obtain ⟨s,T,f,sat,hi⟩ := blind.expose big live
  obtain ⟨desc⟩ := describe h f terms j
  rw [sat.count big f] at pos
  have eq : (A.map φ) i ∘ j = ((T.map φ).submatrix id j) i := by
    funext l
    simp [f.keep i hi]
  rw [eq]
  exact (hit.every h big dirs f sat).separates desc (card_pos.mp pos) hi
    (fun l => by simpa [f.keep i hi] using nz l)

end Mettapedia.Combinatorics.WitnessRigidity.TightWeights
