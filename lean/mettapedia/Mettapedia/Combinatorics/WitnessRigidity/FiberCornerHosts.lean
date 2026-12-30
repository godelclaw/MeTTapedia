import Mettapedia.Combinatorics.WitnessRigidity.FiberCornerRate

/-!
# Linear parity advice with unrestricted retesting at one site per ninety-five
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberCorner
open Finset CrossRead SkipLaw SkipTrace PercentRead FiberMonitor FiberReserve SkipProgram SkipSparse SkipLoad Replication
open scoped Classical

noncomputable section


variable {I A : Type} [Fintype I] {G : I → I → Prop}
variable {V Q : A → Type} [∀ j, AddCancelCommMonoid (V j)]
variable {v : ∀ j, I → V j} {s : ∀ j, V j} {M : ∀ j, Machine I (Q j)}
variable {C : Type} [Fintype C] {side : I → Bool} {paint : I × I → C}
variable {b h r k l D : ℕ}

/-- Control records can choose different machines and observations. -/
def Resistant (D : ℕ) (G : I → I → Prop) :=
  ∀ (A : Type) [Fintype A] (V Q : A → Type) [∀ j, AddCancelCommMonoid (V j)]
    [∀ j, Fintype (Q j)] (v : ∀ j, I → V j) (s : ∀ j, V j) (M : ∀ j, Machine I (Q j)),
    Fintype.card A ≤ 2^limit (Fintype.card I) D →
    (∀ j, Short (v j) (limit (Fintype.card I) D)) →
    Solves G v s M (Fintype.card I / 95) → ∃ j, 2^(Fintype.card I / D) < Fintype.card (Q j)

theorem Resistant.bits (hG : Resistant D G) [Fintype A] [∀ j, Fintype (Q j)]
    (v : A → I → Fin h → ZMod 2) (s : A → Fin h → ZMod 2)
    (hh : h ≤ limit (Fintype.card I) D)
    (ha : Fintype.card A ≤ 2^limit (Fintype.card I) D)
    (hs : Solves G (V := fun _ => Fin h → ZMod 2) v s M (Fintype.card I / 95)) :
    ∃ j, 2^(Fintype.card I / D) < Fintype.card (Q j) := by
  refine hG A (fun _ => Fin h → ZMod 2) Q v s M ha ?_ hs
  intro j T
  obtain ⟨S,ht,hc,he⟩ := short_of_light (Light.bits (v j)) T
  exact ⟨S,ht,hc.trans hh,he⟩

open SkipHosts

theorem all_large :
    ∃ D : ℕ, 0 < D ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∃ (G : Vertex (Fin m) → Vertex (Fin m) → Prop),
        (∀ i, ¬ G i i) ∧ (∀ i j, G i j → G j i) ∧ Across G color ∧
        (∀ i, (nb G i).card ≤ 100) ∧ Resistant D G := by
  obtain ⟨d,hd,hu⟩ : ∃ d : ℕ, 0 < d ∧ dilation * 10101 ≤ d :=
    ⟨_,Nat.succ_pos _,Nat.le_succ _⟩
  let b := 8*d
  let L := PercentRead.divisor b (Fintype.card Dye)
  have hb : 2 ≤ b := by clear hu; unfold b; omega
  have hl : 0 < L := divisor_pos _ _
  refine ⟨2*L,Nat.mul_pos (by decide) hl,d + 400000000000 + L^2 + 8*L,?_⟩
  intro m hm
  obtain ⟨h₁,h₂,h₃⟩ := PercentRead.sizes (t := L^2+8*L)
    (show d + 400000000000 + (L^2+8*L) ≤ m by rwa [← add_assoc])
  have : NeZero m := ⟨(hd.trans_le h₁).ne'⟩
  obtain ⟨hz,hr⟩ := parameters hd hu h₁
  clear hu
  obtain ⟨σ,f,h,hg⟩ := rich_host (Fin m) (k := m/d) (by rw [Fintype.card_fin];exact h₂)
    (by rw [Fintype.card_fin];exact hz)
  refine ⟨adj σ,fun i hi => h.across _ _ hi rfl,h.sym,h.across,h.degree,?_⟩
  intro A _ V Q _ _ v s M ha hv hs
  have he : Fintype.card (Vertex (Fin m)) = m+m := by simp [Vertex]
  apply Solves.large (b := b) h hg hb _ (show L = _ from rfl) _ _ hs hv ha
  · rw [he]; unfold b; omega
  · omega
  · omega

end

end Mettapedia.Combinatorics.WitnessRigidity.FiberCorner
