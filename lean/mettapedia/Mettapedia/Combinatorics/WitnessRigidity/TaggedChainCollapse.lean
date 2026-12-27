import Mettapedia.Combinatorics.WitnessRigidity.TaggedChainRows

/-!
# A price reversal makes localization arbitrarily lossy
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TaggedChain
open Finset Priced TaggedWitness
open scoped Classical

variable {I P : Type*} {k d : ℕ}

def slot (i : I) : Row I k → Fin k ⊕ I
  | .inl j => if h : j.val < k then .inl ⟨j,h⟩ else .inr i
  | .inr z => .inr z.1

theorem slot_mono (i : I) (w v : Row I k) (eq : slot i w = slot i v)
    (le : cost w ≤ cost v) (x : Test I k) (e : hit v x) : hit w x := by
  rcases w with j|z <;> rcases v with l|u
  · by_cases a : j.val < k
    · by_cases b : l.val < k
      · simp [slot,a,b] at eq
        exact (Fin.ext eq : j = l).symm ▸ e
      simp [slot,a,b] at eq
    change x.2 ≤ j
    omega
  · by_cases a : j.val < k
    · simp [slot,a] at eq
    change x.2 ≤ j
    omega
  · simp [cost] at le
    omega
  · simp [slot] at eq
    simp [cost] at le
    refine ⟨e.1.trans eq.symm,e.2.trans ?_⟩
    omega

variable [Fintype I]

theorem global_upper (i : I) :
    width (hit (I := I) (k := k)) (fixed cost) univ ≤ k + Fintype.card I := by
  apply width_le_iff.mpr
  intro s _ h
  have inj : Set.InjOn (slot (k := k) i) s := by
    intro w hw v hv eq
    rcases le_total (cost w) (cost v) with le | le
    · obtain ⟨x,hx,only⟩ := h v hv
      exact only w hw (slot_mono i w v eq le x hx) le
    obtain ⟨x,hx,only⟩ := h w hw
    exact (only v hv (slot_mono i v w eq.symm le x hx) le).symm
  have a := card_le_univ (s.image (slot i))
  rw [card_image_of_injOn inj,Fintype.card_sum,Fintype.card_fin] at a
  exact a

def pick : Fin k ⊕ I → Row I k
  | .inl j => .inl j.castSucc
  | .inr i => .inr (i,Fin.last k)

def see (i : I) : Fin k ⊕ I → Test I k
  | .inl j => (i,j.castSucc)
  | .inr a => (a,Fin.last k)

theorem global_eq (i : I) :
    width (hit (I := I) (k := k)) (fixed cost) univ = k + Fintype.card I := by
  refine le_antisymm (global_upper i) ?_
  have h : Pattern hit (univ : Finset (Row I k)) pick (see i)
      (fun a b => cost (pick a) ≤ cost (pick b)) := by
    refine ⟨?_,fun _ => mem_univ _,?_,?_⟩
    · have inv : Function.LeftInverse (slot i) (pick (I := I) (k := k)) := by
        rintro (j|a) <;> simp [pick,slot]
      exact inv.injective
    · rintro (j|a) <;> simp [pick,see,hit]
    rintro (j|a) (l|b) le e <;> simp [pick,see,hit,cost] at le e ⊢
    · omega
    · omega
    · exact e.symm
  simpa only [Fintype.card_sum,Fintype.card_fin] using h.le_width (p := cost)

theorem loss (d : ℕ) :
    let R := hit (I := Fin (2*d+1)) (k := 2*d)
    d * width R (fixed cost) univ < upperCost R (fixed cost) univ Prod.fst := by
  dsimp only
  rw [global_eq (0 : Fin (2*d+1)),upperCost]
  change _ < ∑ i : Fin (2*d+1), width (localHit (k := 2*d) i) (fixed cost) univ
  simp only [local_eq,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  nlinarith

end Mettapedia.Combinatorics.WitnessRigidity.TaggedChain
