import Mettapedia.Combinatorics.WitnessRigidity.PackingBound

/-!
# A rational orthogonal representation bounds every tensor power
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PackingBound
open Finset
open scoped Classical BigOperators

noncomputable section

variable {F G T Y J : Type*} [Fintype F] [Fintype G] [Fintype Y] [Fintype J]
variable {w : F → ℚ} {h : F → ℚ} {v : T → F → ℚ}
variable {R : T → T → Prop} {u : T → ℚ}

structure Frame (R : T → T → Prop) (w h : F → ℚ) (v : T → F → ℚ) : Prop where
  positive : ∀ i, 0 ≤ w i
  norm : ∀ t, dot w (v t) (v t) ≤ dot w h (v t)
  orthogonal : ∀ s t, R s t → dot w (v s) (v t) = 0

def Covers (R : T → T → Prop) (u : T → ℚ) (r : ℚ) :=
  ∃ (F : Type) (_ : Fintype F) (w h : F → ℚ) (v : T → F → ℚ),
    Frame R w h v ∧ (∀ t, u t ≤ dot w h (v t)) ∧ dot w h h = r

theorem Frame.power_bound (b : Frame R w h v) (hn : ∀ t, 0 ≤ u t)
    (hu : ∀ t, u t ≤ dot w h (v t)) (s : Y → J → T)
    (hs : ∀ x y, x ≠ y → ∃ j, R (s x j) (s y j)) :
    ∑ y, ∏ j, u (s y j) ≤ dot w h h ^ Fintype.card J := by
  let a := power J h
  let f y := productVector v (s y)
  have he (y) : dot (power J w) a (f y) = ∏ j, dot w h (v (s y j)) :=
    dot_power (fun _ => h) v (s y) (s y)
  have hb (y) : dot (power J w) (f y) (f y) ≤ dot (power J w) a (f y) := by
    rw [he,dot_power]
    exact prod_le_prod₀ (fun _ _ => dot_nonneg b.positive _) fun _ _ => b.norm _
  have ho (x y) (e : x ≠ y) : dot (power J w) (f x) (f y) = 0 := by
    obtain ⟨j,hj⟩ := hs x y e
    rw [dot_power]
    exact prod_eq_zero (mem_univ j) (b.orthogonal _ _ hj)
  have hh : dot (power J w) a a = dot w h h ^ Fintype.card J := by
    have e := dot_power (w := w) (fun _ : Unit => h) (fun _ => h)
      (fun _ : J => ()) (fun _ => ())
    rw [prod_const,card_univ] at e
    exact e
  rw [← hh]
  refine le_trans ?_ (packing (w := power J w) (fun _ => prod_nonneg fun _ _ => b.positive _) a f hb ho)
  apply sum_le_sum
  intro y _
  rw [he]
  exact prod_le_prod₀ (fun _ _ => hn _) fun _ _ => hu _

theorem Covers.power_bound {r : ℚ} (b : Covers R u r) (hn : ∀ t, 0 ≤ u t)
    (s : Y → J → T) (hs : ∀ x y, x ≠ y → ∃ j, R (s x j) (s y j)) :
    ∑ y, ∏ j, u (s y j) ≤ r ^ Fintype.card J := by
  obtain ⟨_,_,_,_,_,hf,hu,rfl⟩ := b
  exact hf.power_bound hn hu s hs

end

end Mettapedia.Combinatorics.WitnessRigidity.PackingBound
