import Mettapedia.Combinatorics.WitnessRigidity.PublicDepthReverse

/-!
# Balancing a public menu without changing any partner test
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
open Set Interleaving Interleaving.Tree Interleaving.Three
open scoped Classical
variable {m n d : ℕ} {f g : Game}
theorem vector (x : Fin (m+1) → Bool) :
    (Fin.cons (x 0) (fun j => x j.succ) : Fin (m+1) → Bool) = x := by
  funext i
  cases i using Fin.cases <;> simp

theorem balanced (w : (Fin m → Bool) → Game) (h : ∀ i, Fits d (w i)) :
    ∃ g, Fits (d+m) g ∧ ∀ z, g ≤ z ↔ ∀ i, w i ≤ z := by
  induction m with
  | zero =>
    let x := fun _ : Fin 0 => false
    exact ⟨_,h x,fun z => ⟨fun h i => Subsingleton.elim x i ▸ h,fun h => h x⟩⟩
  | succ m ih =>
    have step (b : Bool) := ih (fun i => w (Fin.cons b i)) (fun _ => h _)
    obtain ⟨g,hg,he⟩ := step true
    obtain ⟨f,hf,hu⟩ := step false
    refine ⟨_,bits_either hg hf,fun z => ?_⟩
    rw [either_le,he,hu]
    constructor
    · rintro ⟨a,b⟩ i
      have hh (t) (l : Fin m → Bool) : w (Fin.cons t l) ≤ z := by
        cases t
        · exact b _
        exact a _
      simpa only [vector] using hh (i 0) (fun j => i j.succ)
    exact fun h => ⟨fun _ => h _,fun _ => h _⟩

theorem balance {I : Type} [Fintype I] {a : Nonempty I} (w : I → Game)
    (h : ∀ i, Fits d (w i)) (hm : Fintype.card I ≤ 2^m) :
    Fits (d+m) (choose a w) := by
  let _ := a
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin m → Bool) by simpa using hm)
  let r := Function.invFun e
  have he : Function.LeftInverse r e := Function.leftInverse_invFun e.injective
  obtain ⟨g,hg,hu⟩ := balanced (w ∘ r) (fun _ => h _)
  apply hg.transport
  · apply choose_le.mpr
    intro i
    simpa [he i] using (hu g).mp le_rfl (e i)
  apply (hu _).mpr
  intro i
  exact choose_le.mp (le_refl (choose a w)) (r i)

end Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
