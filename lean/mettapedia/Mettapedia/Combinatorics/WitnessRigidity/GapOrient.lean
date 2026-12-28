import Mettapedia.Combinatorics.WitnessRigidity.CrossReadEdgeBound

/-!
# Reversing occupied edges without changing probability
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RereadGap
open Finset CrossRead CrossMass
open scoped Classical

noncomputable section

variable {I J : Type*} [Fintype I] {m : Bits I → ℝ} {x y z : Bits I}
variable {i j : I} {t : ℝ} {u v : J → I}

theorem point_weight (m : Bits I → ℝ) (x : Bits I) : cyl m x univ = m x := by
  have he (y : Bits I) : Agrees x y univ ↔ y = x := by simp [Agrees,funext_iff]
  simp [cyl,he]

theorem exchange (h : Isolated m i j t)
    (hi : y i = x j) (hj : y j = x i)
    (he : ∀ a, a ≠ i → a ≠ j → y a = x a) : m y = m x := by
  have hm : localMass t y i j univ = localMass t x i j univ := by
    cases hu : x i <;> cases hv : x j <;> simp [localMass,hi,hj,hu,hv]
  have hg (z : Bits I) :
      Agrees y z (univ \ {i,j}) ↔ Agrees x z (univ \ {i,j}) := by
    apply forall_congr'
    intro k
    apply forall_congr'
    intro hk
    have hh := (mem_sdiff.mp hk).2
    simp only [mem_insert,mem_singleton,not_or] at hh
    rw [he _ hh.1 hh.2]
  rw [← point_weight m y,← point_weight m x,h.project,h.project x,hm]
  simp only [cyl,hg]

structure Reversible (m : Bits I → ℝ) (i j : I) (t : ℝ) : Prop where
  vanish : ∀ x, m x ≠ 0 → x i = true → x j ≠ true
  swap : ∀ x y, y i = x j → y j = x i → (∀ a, a ≠ i → a ≠ j → y a = x a) → m y = m x
  chance : Chance m i j t

theorem reversible (hm : Distribution m) (h : Isolated m i j t) (hn : i ≠ j) :
    Reversible m i j (1+t)⁻¹ ∧ Reversible m j i (1+t)⁻¹ := by
  have hu := h.chances hn
  exact ⟨⟨fun _ hx => h.support hm hx,fun _ _ => exchange h,hu.1⟩,
    ⟨fun _ hx hi hj => h.support hm hx hj hi,
      fun _ _ hi hj hh => exchange h hj hi (fun a ha hb => hh a hb ha),hu.2⟩⟩

def Oriented (u v : J → I) (S : Finset J) (x y : Bits I) :=
  (∀ a ∈ S, y (u a) = false ∧ y (v a) = (x (u a) || x (v a))) ∧
  ∀ i, (∀ a ∈ S, i ≠ u a ∧ i ≠ v a) → y i = x i

theorem orient_pair (hr : Reversible m i j t) (hn : i ≠ j) (hx : m x ≠ 0) :
    ∃ y, m y = m x ∧ y i = false ∧ y j = (x i || x j) ∧
      ∀ a, a ≠ i → a ≠ j → y a = x a := by
  cases hi : x i
  · exact ⟨x,rfl,hi,by simp,fun _ _ _ => rfl⟩
  · have hj : x j = false := Bool.eq_false_iff.mpr (hr.vanish x hx hi)
    let y a := if a = i then x j else if a = j then x i else x a
    have he (a) (ha : a ≠ i) (hb : a ≠ j) : y a = x a := by simp [y,ha,hb]
    have hu : y i = x j := by simp [y]
    have hv : y j = x i := by simp [y,Ne.symm hn]
    exact ⟨y,hr.swap x y hu hv he,hu.trans hj,by simp [hv,hi],he⟩

theorem orient (hp : Pairs u v) (hr : ∀ a, Reversible m (u a) (v a) t)
    (hx : m x ≠ 0) (S : Finset J) :
    ∃ y, m y = m x ∧ Oriented u v S x y := by
  induction S using Finset.induction_on with
  | empty => exact ⟨x,rfl,by simp [Oriented]⟩
  | @insert a S ha ih =>
    obtain ⟨z,hz,h₁,h₂⟩ := ih
    obtain ⟨y,hy,hu,hv,he⟩ := orient_pair (hr a) (hp.2.2 _ _) (hz ▸ hx : m z ≠ 0)
    refine ⟨y,hy.trans hz,?_,?_⟩
    · intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · have hk (k) (hh : k ∈ S) : b ≠ k := fun h => ha (h ▸ hh)
        rw [hv,h₂ _ (fun k hh => ⟨hp.1.ne (hk k hh),hp.2.2 _ _⟩),
          h₂ _ (fun k hh => ⟨Ne.symm (hp.2.2 _ _),hp.2.1.ne (hk k hh)⟩)]
        exact ⟨hu,rfl⟩
      · have hn : b ≠ a := fun h => ha (h ▸ hb)
        rw [he _ (hp.1.ne hn) (hp.2.2 _ _),he _ (Ne.symm (hp.2.2 _ _)) (hp.2.1.ne hn)]
        exact h₁ _ hb
    · intro i hi
      have hh := hi a (mem_insert_self _ _)
      exact (he _ hh.1 hh.2).trans (h₂ i (fun b hb => hi b (mem_insert_of_mem hb)))

end

end Mettapedia.Combinatorics.WitnessRigidity.RereadGap
