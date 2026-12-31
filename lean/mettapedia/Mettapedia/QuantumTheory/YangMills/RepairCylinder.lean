import Mettapedia.ProbabilityTheory.LocalPriorities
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
open scoped Classical BigOperators

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge

open CenteredConnectors CenteredWords SU2CenteredBlock CenteredTileBound
open CenteredTileBound.Exchange
open WilsonPathDispersion (Letter Word)
open SU2WilsonBlockPilot (SU2)
open V14HypercubicFDCensus (Hypercubic4)
open Mettapedia.Combinatorics.PolymerGas
open CoverBox (box)
open Mettapedia.ProbabilityTheory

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

theorem agree_chosen {x : Box n} {c d : Draw n}
    (h : ∀ y ∈ box T.inner x, B y = A y)
    (hr : ∀ y ∈ box T.inner x, priority c x ≤ priority c y ↔ priority d x ≤ priority d y) :
    x ∈ T.chosen (priority c) A ↔ x ∈ T.chosen (priority d) B := by
  rw [mem_chosen,mem_chosen,h x (CoverBox.center ..)]
  exact and_congr_right fun _ => forall_congr' fun y =>
    forall_congr' fun hy => by rw [h y hy,hr y hy]

/-- The order on the patch is sufficient even when the completed
activation patterns have probability zero. -/
theorem agree_repair {m R : ℕ} {c d : Draw n} (l : Box n × Axis)
    (hs : box (m+T.inner) l.1 ⊆ S) (h : ∀ y ∈ S, B y = A y)
    (hr : LocalPriorities.read (Function.Embedding.subtype (· ∈ S)) c =
      LocalPriorities.read (Function.Embedding.subtype (· ∈ S)) d) :
    LocalAxes.assemble m R (T.chosen (priority c) A) c.2 U l =
      LocalAxes.assemble m R (T.chosen (priority d) B) d.2 U l := by
  let i := Function.Embedding.subtype (· ∈ S)
  have he (z : Box n) :
      LocalAxes.owners m R (T.chosen (priority c) A) l.1 z =
      LocalAxes.owners m R (T.chosen (priority d) B) l.1 z := by
    ext o
    rw [LocalAxes.owners,LocalAxes.owners,mem_filter,mem_filter]
    refine and_congr_left ?_
    intro ht
    have hh (y) (hy : y ∈ box T.inner o) : y ∈ S :=
      hs (CoverBox.add (CoverBox.symm ht.1) hy)
    refine agree_chosen (fun y hy => h y (hh y hy)) ?_
    intro y hy
    let a : S := ⟨o,hh o (CoverBox.center ..)⟩
    let b : S := ⟨y,hh y hy⟩
    change c.1 (i a) ≤ c.1 (i b) ↔ d.1 (i a) ≤ d.1 (i b)
    have h₁ : LocalPriorities.relative i c.1 = LocalPriorities.relative i d.1 :=
      congrArg Prod.fst hr
    rw [← not_lt,← not_lt (a := d.1 (i b)),← LocalPriorities.relative_lt i c.1 b a,
      h₁, LocalPriorities.relative_lt]
  unfold LocalAxes.assemble LocalAxes.edge
  rw [he]
  split
  · rename_i h₀
    obtain ⟨_,hx,_⟩ := mem_filter.mp h₀.choose_spec
    have ho := hs (CoverBox.mono (Nat.le_add_right m T.inner) _ (CoverBox.symm hx))
    have hf : c.2 h₀.choose = d.2 h₀.choose :=
      congrFun (congrArg Prod.snd hr) (⟨_,ho⟩ : S)
    rw [hf]
  · rfl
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
their outgoing neighbours. This also covers the relative order and frames. -/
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
theorem center_eq {choice other : Test.Draw (dilate k n)}
    (hr : LocalPriorities.read (Function.Embedding.subtype (· ∈ D.activationReads G)) choice =
      LocalPriorities.read (Function.Embedding.subtype (· ∈ D.activationReads G)) other)
    (h : ∀ y ∈ D.activationReads G, B y = A y)
    {x : Box n} (hx : x ∈ Excess.rim G) (i : Axis) :
    (SU2CenteredBlock.rectangle k n).center (D.replaced choice A U) (x,i) =
      (SU2CenteredBlock.rectangle k n).center (D.replaced other B U) (x,i) := by
  apply mean_on (anchor k n x) (i,false)
  intro z hz j
  refine Test.agree_repair (z,j) ?_ h hr
  exact fun _ hy => mem_biUnion.mpr ⟨z,parents_include k _ x hx hz,hy⟩

omit [∀ i, NeZero (n i)] in
theorem largeNoise_eq {choice other : Test.Draw (dilate k n)}
    (hr : LocalPriorities.read (Function.Embedding.subtype (· ∈ D.activationReads G)) choice =
      LocalPriorities.read (Function.Embedding.subtype (· ∈ D.activationReads G)) other)
    (h : ∀ y ∈ D.activationReads G, B y = A y)
    (V : Field (Box n) SU2) (u : ℝ) :
    largeNoise k n u (D.replaced choice A U) V G =
      largeNoise k n u (D.replaced other B U) V G := by
  unfold largeNoise
  refine sum_congr rfl fun i _ => sum_congr rfl fun x hx => ?_
  dsimp only [noise]
  rw [center_eq hr h hx i]

omit [∀ i, NeZero (n i)] in
/-- Exact cylinder sum of a mark on the measured large noise, also
when the local event itself has probability zero. -/
theorem noise_mark (choice : Test.Draw (dilate k n)) {S : Finset (Box (dilate k n))}
    (hs : D.activationReads G ⊆ S) (A : Box (dilate k n) → Bool)
    (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2) (u : ℝ) (f : ℝ → ℝ) :
    (∑ B : Box (dilate k n) → Bool, if ∀ y ∈ S, B y = A y then D.T.prob U B *
        f (largeNoise k n u (D.replaced choice B U) V G) else 0) =
      D.T.marginal U S A * f (largeNoise k n u (D.replaced choice A U) V G) := by
  rw [Test.marginal_eq,sum_mul]
  refine sum_congr rfl fun B _ => ?_
  split_ifs with h
  · rw [largeNoise_eq (choice := choice) (other := choice) rfl (fun y hy => h y (hs hy))]
  · rw [zero_mul]

/-- The localized activation hypothesis suffices for the entire
multi-step price argument. It can be imposed on any larger stencil. -/
theorem local_transport {t w : ℝ} (I : Finset (Box (dilate k n)))
    (hn : ∀ i, 2*D.m < dilate k n i) (choice : Test.Draw (dilate k n))
    (V : Field (Box n) SU2) {S : Finset (Box (dilate k n))}
    (hs : D.activationReads G ⊆ S) (hp : D.T.marginal U S A ≠ 0)
    (hu : ∀ x ∈ D.incoming G true \ I, ∀ i j, front U x i j ≤ t) :
    D.FlagTransport t w 0 ⟨_,inferInstance,U,I⟩ ⟨_,inferInstance,V,G⟩
      (largeNoise k n (w*t) (D.replaced choice A U) V G) := by
  obtain ⟨B,h,hb⟩ := Test.complete hp
  rw [largeNoise_eq (choice := choice) (other := choice) rfl (fun y hy => h y (hs hy))]
  exact FlagTransport.start _ _ I G hn choice B U V hb hu

variable {J : Type*}

omit [∀ i, NeZero (n i)] in
/-- Conditional on the original input, scores of the repaired path
means on disjoint read sets factor exactly. The same draw and the same
activation pattern are used throughout the product on the left. -/
theorem predictor_product (D : Scheme k) (s : Finset J) (G : J → Finset (Box n))
    (U : Field (Box (dilate k n)) SU2)
    (F : J → Field (Box (dilate k n)) SU2 → ℝ)
    (hd : ∀ j ∈ s, ∀ l ∈ s, j ≠ l → Disjoint (D.activationReads (G j)) (D.activationReads (G l)))
    (hf : ∀ j ∈ s, ∀ W W', (∀ x ∈ Excess.rim (G j), ∀ i,
      (SU2CenteredBlock.rectangle k n).center W (x,i) =
      (SU2CenteredBlock.rectangle k n).center W' (x,i)) → F j W = F j W') :
    (∑ A, D.T.prob U A * 𝔼 c, ∏ j ∈ s, F j (D.replaced c A U)) =
      ∏ j ∈ s, ∑ A, D.T.prob U A * 𝔼 c, F j (D.replaced c A U) := by
  let _ : Nonempty Hypercubic4 := ⟨Hypercubic4.one⟩
  let e (j) := Function.Embedding.subtype (· ∈ D.activationReads (G j))
  let p (x : Box (dilate k n)) (b : Bool) := if b then D.T.chance U x else 1 - D.T.chance U x
  refine LocalPriorities.factor (E := Hypercubic4) p (by simp [p]) s e
    (fun j A c => F j (D.replaced c A U)) ?_ ?_
  · intro j hj l hl hjl
    apply Set.disjoint_left.mpr
    rintro x ⟨y,rfl⟩ ⟨z,hz⟩
    exact disjoint_left.mp (hd j hj l hl hjl) y.property
      (show e j y ∈ _ from hz ▸ (show e l z ∈ D.activationReads (G l) from z.property))
  · intro j hj A B hab c d hr
    refine hf _ hj _ _ fun x hx i => center_eq (D := D) (A := A) (B := B) (G := G j) hr ?_ hx i
    exact fun y hy => (hab (show y ∈ Set.range (e j) from ⟨⟨y,hy⟩,rfl⟩)).symm

omit [∀ i, NeZero (n i)] in
theorem noise_product (D : Scheme k) (s : Finset J) (G : J → Finset (Box n))
    (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)
    (u : J → ℝ) (F : J → ℝ → ℝ)
    (hd : ∀ j ∈ s, ∀ l ∈ s, j ≠ l → Disjoint (D.activationReads (G j)) (D.activationReads (G l))) :
    (∑ A, D.T.prob U A * 𝔼 c, ∏ j ∈ s, F j (largeNoise k n (u j) (D.replaced c A U) V (G j))) =
      ∏ j ∈ s, ∑ A, D.T.prob U A * 𝔼 c, F j (largeNoise k n (u j) (D.replaced c A U) V (G j)) := by
  apply D.predictor_product s G U (fun j W => F j (largeNoise k n (u j) W V (G j))) hd
  intro j _ W W' h
  apply congrArg
  unfold largeNoise
  refine sum_congr rfl fun i _ => sum_congr rfl fun x hx => ?_
  dsimp only [noise]
  rw [h x hx i]

end Scheme

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge
