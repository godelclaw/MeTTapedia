import Mettapedia.QuantumTheory.YangMills.RepairFlag

/-!
# Local activation choices for the centered kernel

After expanding ordinary cutoffs the unobserved part of a pattern may
have probability zero. The local Bernoulli factors still sum to their
exact marginal, including at the endpoints zero and one. Complete only
the unobserved bits to obtain a positive branch. Its ordered path means
and all large discrepancies on the requested rim are unchanged.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge

open CenteredConnectors CenteredWords SU2CenteredBlock CenteredTileBound
open CenteredTileBound.Exchange
open WilsonPathDispersion (Letter Word)
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas
open CoverBox (box)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)]

namespace Test

variable (T : Test)

def marginal (U : Field (Box n) SU2) (S : Finset (Box n)) (A : Box n → Bool) : ℝ :=
  ∏ x ∈ S, if A x then T.chance U x else 1 - T.chance U x

/-- Summing over all outside choices introduces no cost per exterior site. -/
theorem marginal_eq (U : Field (Box n) SU2) (S : Finset (Box n)) (A : Box n → Bool) :
    T.marginal U S A =
      ∑ B : Box n → Bool, if ∀ x ∈ S, B x = A x then T.prob U B else 0 := by
  let f (x : Box n) (b : Bool) :=
    if x ∈ S → b = A x then (if b then T.chance U x else 1 - T.chance U x) else 0
  have hf (x) : ∑ b, f x b =
      if x ∈ S then (if A x then T.chance U x else 1 - T.chance U x) else 1 := by
    by_cases h : x ∈ S
    · cases e : A x <;> simp [f,h,e]
    · simp [f,h]
  have hs : T.marginal U S A = ∏ x, ∑ b, f x b := by
    simp_rw [hf]
    rw [← prod_filter]
    simp [marginal]
  rw [hs, Fintype.prod_sum f]
  apply sum_congr rfl
  intro B _
  by_cases hb : ∀ x ∈ S, B x = A x
  · rw [ite_eq_left hb]
    exact prod_congr rfl fun x _ => ite_eq_left (hb x)
  · rw [ite_eq_right hb]
    push Not at hb
    obtain ⟨x,hx,he⟩ := hb
    exact prod_eq_zero (mem_univ x) (ite_eq_right (fun h => he (h hx)))

variable {T} {A B : Box n → Bool} {U : Field (Box n) SU2} {S : Finset (Box n)}

theorem complete (h : T.marginal U S A ≠ 0) :
    ∃ B, (∀ x ∈ S, B x = A x) ∧ T.prob U B ≠ 0 := by
  rw [marginal_eq] at h
  obtain ⟨B,_,hb⟩ := exists_ne_zero_of_sum_ne_zero h
  split_ifs at hb with he
  · exact ⟨B,he,hb⟩
  · exact False.elim (hb rfl)

theorem agree_chosen {x : Box n} (rank : Box n ↪ ℕ)
    (h : ∀ y ∈ box T.inner x, B y = A y) :
    x ∈ T.chosen rank A ↔ x ∈ T.chosen rank B := by
  rw [mem_chosen,mem_chosen,h x (CoverBox.center ..)]
  exact and_congr_right fun _ => forall_congr' fun y =>
    forall_congr' fun hy => by rw [h y hy]

/-- At a locally admissible link even an arbitrary completion of the
other bits gives the value from the positive branch. -/
theorem agree_repair {m R : ℕ} {rank : Box n ↪ ℕ} (hm : 2*m ≤ T.outer)
    (hp : T.prob U B ≠ 0) (l : Box n × Axis)
    (h : ∀ y ∈ box (m+T.inner) l.1, B y = A y) :
    replaceAt m R (T.chosen rank A) U l = replaceAt m R (T.chosen rank B) U l := by
  have hi {o} (ho : l.1 ∈ box m o) : o ∈ T.chosen rank A ↔ o ∈ T.chosen rank B :=
    agree_chosen rank fun y hy => h y (CoverBox.add (CoverBox.symm ho) hy)
  by_cases he : ∃ o ∈ T.chosen rank A, l.1 ∈ box m o
  · obtain ⟨ho,hl⟩ := he.choose_spec
    rw [replaceAt, dite_eq_left he]
    exact (agrees hp ((hi hl).mp ho) hm hl).symm
  · have hb : ¬∃ o ∈ T.chosen rank B, l.1 ∈ box m o := by
      rintro ⟨o,ho,hl⟩
      exact he ⟨o,(hi hl).mpr ho,hl⟩
    simp only [replaceAt,dite_eq_right he,dite_eq_right hb]

end Test

omit [∀ i, NeZero (n i)] in
theorem run_on {E : Type*} [Group E] {U V : Field (Box n) E} (x : Box n) (w : Word)
    (h : ∀ y ∈ box w.length x, ∀ i, U (y,i) = V (y,i)) :
    run (unit n) U x w = run (unit n) V x w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    have ha : x + delta (unit n) a ∈ box 1 x :=
      nearby ⟨[a],le_rfl,by simp [lengthVec]⟩
    rw [run,run,ih _ fun y hy =>
      h y (CoverBox.mono (by simp [Nat.add_comm]) _ (CoverBox.add ha hy))]
    congr 1
    unfold CenteredWords.read
    split
    · rename_i he
      simp only [delta,he,ite_eq_left,← sub_eq_add_neg] at ha
      rw [h _ (CoverBox.mono (by simp) _ ha)]
    · rw [h _ (CoverBox.center ..)]

omit [∀ i, NeZero (n i)] in
theorem mean_on {U V : Field (Box n) SU2} {k : ℕ} (x : Box n) (a : Letter)
    (h : ∀ y ∈ box (patchRadius k) x, ∀ i, U (y,i) = V (y,i)) :
    mean (unit n) k U x a = mean (unit n) k V x a := by
  unfold mean WilsonCenteredPaths.average
  refine congrArg (fun z : Quaternion ℝ => (#(paths k) : ℝ)⁻¹ • z) ?_
  apply sum_congr rfl
  intro p hp
  have hh := length_connector hp
  have hl : x + lengthVec (unit n) (connector p) ∈ box (4*k) x :=
    nearby ⟨_,hh,rfl⟩
  have hr : x + vector (unit n) k a ∈ box (2*k+1) x :=
    nearby ⟨cross k a,by simp [cross],by simp [lengthVec,cross,vector]⟩
  have he := run_on x (connector p) (fun y hy =>
    h y (CoverBox.mono (by unfold patchRadius; omega) _ hy))
  have hf := run_on _ (cross k a) (fun y hy =>
    h y (CoverBox.mono (by simp only [patchRadius,cross,List.length_replicate]; omega)
      _ (CoverBox.add hl hy)))
  have hg := run_on _ (connector p) (fun y hy =>
    h y (CoverBox.mono (by unfold patchRadius; omega) _ (CoverBox.add hr hy)))
  simp only [CenteredWords.path,he,hf,hg]

namespace Scheme

variable {k : ℕ} (D : Scheme k)

/-- All bits read by the ordered predictors at the requested bases and
their outgoing neighbours, at fixed priority and fixed frame. -/
def activationReads (G : Finset (Box n)) :=
  (parents k (Excess.rim G)).biUnion (box (D.m + D.T.inner))

omit [∀ i, NeZero (n i)] in
theorem activationReads_card (G : Finset (Box n)) :
    #(D.activationReads G) ≤ 5 * #G * parentCount k * (2*(D.m + D.T.inner)+1)^4 := by
  apply (covered_card (D.m + D.T.inner) (parents k (Excess.rim G))).trans
  exact Nat.mul_le_mul_right _ ((parents_card k _).trans
    (Nat.mul_le_mul_right _ (rim_card G)))

variable {D} [∀ i, NeZero (dilate k n i)]
  {A B : Box (dilate k n) → Bool} {U : Field (Box (dilate k n)) SU2}
  {G : Finset (Box n)}

omit [∀ i, NeZero (n i)] in
theorem center_eq (rank : Box (dilate k n) ↪ ℕ)
    (hp : D.T.prob U B ≠ 0) (h : ∀ y ∈ D.activationReads G, B y = A y)
    {x : Box n} (hx : x ∈ Excess.rim G) (i : Axis) :
    (SU2CenteredBlock.rectangle k n).center (D.replaced rank A U) (x,i) =
      (SU2CenteredBlock.rectangle k n).center (D.replaced rank B U) (x,i) := by
  apply mean_on (anchor k n x) (i,false)
  intro z hz j
  apply Test.agree_repair D.separate hp (z,j)
  exact fun y hy => h y (mem_biUnion.mpr ⟨z,parents_include k _ x hx hz,hy⟩)

omit [∀ i, NeZero (n i)] in
theorem largeNoise_eq (rank : Box (dilate k n) ↪ ℕ)
    (hp : D.T.prob U B ≠ 0) (h : ∀ y ∈ D.activationReads G, B y = A y)
    (V : Field (Box n) SU2) (u : ℝ) :
    largeNoise k n u (D.replaced rank A U) V G =
      largeNoise k n u (D.replaced rank B U) V G := by
  unfold largeNoise
  refine sum_congr rfl fun i _ => sum_congr rfl fun x hx => ?_
  dsimp only [noise]
  rw [center_eq rank hp h hx i]

omit [∀ i, NeZero (n i)] in
/-- Exact cylinder sum of a mark on the measured large noise, also
when the local event itself has probability zero. -/
theorem noise_mark (rank : Box (dilate k n) ↪ ℕ) {S : Finset (Box (dilate k n))}
    (hs : D.activationReads G ⊆ S) (A : Box (dilate k n) → Bool)
    (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2) (u : ℝ) (f : ℝ → ℝ) :
    (∑ B : Box (dilate k n) → Bool, if ∀ y ∈ S, B y = A y then D.T.prob U B *
        f (largeNoise k n u (D.replaced rank B U) V G) else 0) =
      D.T.marginal U S A * f (largeNoise k n u (D.replaced rank A U) V G) := by
  rw [Test.marginal_eq,sum_mul]
  refine sum_congr rfl fun B _ => ?_
  split_ifs with h
  · by_cases hb : D.T.prob U B = 0
    · simp [hb]
    · rw [largeNoise_eq rank hb (fun y hy => h y (hs hy))]
  · rw [zero_mul]

/-- The localized activation hypothesis suffices for the entire
multi-step price argument. It can be imposed on any larger stencil. -/
theorem local_transport {t w : ℝ} (I : Finset (Box (dilate k n)))
    (hn : ∀ i, 2*D.m < dilate k n i) (rank : Box (dilate k n) ↪ ℕ)
    (V : Field (Box n) SU2) {S : Finset (Box (dilate k n))}
    (hs : D.activationReads G ⊆ S) (hp : D.T.marginal U S A ≠ 0)
    (hu : ∀ x ∈ D.incoming G true \ I, ∀ i j, front U x i j ≤ t) :
    D.FlagTransport t w 0 ⟨_,inferInstance,U,I⟩ ⟨_,inferInstance,V,G⟩
      (largeNoise k n (w*t) (D.replaced rank A U) V G) := by
  obtain ⟨B,h,hb⟩ := Test.complete hp
  rw [largeNoise_eq rank hb (fun y hy => h y (hs hy))]
  exact FlagTransport.start _ _ I G hn rank B U V hb hu

end Scheme

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge
