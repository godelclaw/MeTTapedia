import Mettapedia.Combinatorics.WitnessRigidity.MomentLiftMaximal

/-!
# A large count restricted to one side forces a minimum length and width
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MomentLift
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
open InspectionLift CompletionMoment MomentPrice
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W] {A : I → Type*}
variable {p : X → ℝ} {q : Y → ℝ} {f : X → ∀ i, A i} {g : Y → ∀ i, A i}
variable {t : (∀ i, A i) → W → Finset I} {w : (∀ i, A i) → W → ℝ}
variable {k r : ℕ}
variable {V : (∀ i, A i) → W → Prop}
variable {m : ℕ}
def levels (m k : ℕ) := insert m (range (k+1))

theorem spec (hk : k < m) : (levels m k).card = k+2 := by
  simp [levels,card_insert_of_notMem,show m ∉ range (k+1) by simp; omega]

theorem ceiling (hk : k < m) {i : ℕ} (hi : i ∈ levels m k) : i ≤ m := by
  simp [levels] at hi
  omega

theorem member : m ∈ levels m k := mem_insert_self ..

theorem origin : 0 ∈ levels m k := by simp [levels]

theorem present {p : X → ℝ} {a : X → ℕ} (hp : Law p) (h : 0 < mass p a m) :
    ∃ x, 0 < p x ∧ a x = m := by
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  by_cases he : a x = m
  · exact ⟨x,(hp.nn x).lt_of_ne (by simpa [he] using Ne.symm hx),he⟩
  simp [he] at hx

theorem bounded {p : X → ℝ} {a : X → ℕ} (hp : Law p)
    (hs : Supported (levels m k) p a) (h : mass p a m = 0) : ∀ x, 0 < p x → a x ≤ k := by
  intro x hx
  have hh := hs x hx
  have he : a x ≠ m := fun e => (hx.trans_le (le_mass hp.nn a x)).ne' (by rwa [e])
  simpa [levels,he] using hh

theorem requires (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (ht : Local t (unit V)) (hn : ¬ Exposes p q f g t (unit V) k)
    (hr : ∀ z a, V z a → (t z a).card ≤ r)
    (hg : Supported (levels m k) q (weak V ∘ g))
    (hk : k < m)
    (h0 : 0 < mass p (weak V ∘ f) m) (h1 : mass q (weak V ∘ g) m = 0) :
    m.choose k ≤ Fintype.card I ∧ (m-1).choose k ≤ r := by
  obtain ⟨x,hx,he⟩ := present hp h0
  change weak V (f x) = m at he
  obtain ⟨hc,hu⟩ := prices hp hq h ht hn hx (hk.trans_eq he.symm) (bounded hq hg h1)
  obtain ⟨a,ha⟩ := (accepts V (f x)).mp (by omega)
  rw [← he]
  exact ⟨hc,(hu a ha).trans (hr _ _ ha)⟩

end Mettapedia.Combinatorics.WitnessRigidity.MomentLift
