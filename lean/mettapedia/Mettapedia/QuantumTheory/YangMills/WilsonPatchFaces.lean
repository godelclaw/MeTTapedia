import Mettapedia.QuantumTheory.YangMills.WilsonPatchComparison

/-!
# Pointwise density penalties on simultaneous Wilson plaquette observations

For vertex-disjoint squares three links per square form a forest.
In this gauge the free link costs are exactly the observed curvature
costs. This gives a pointwise estimate for the actual joint density
without any dependence on the ambient volume.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory Real
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.HaarVolume

open CenteredConnectors CenteredWords
open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential potential_bounds)
open SU2CenteredBlock.Tree (Edge)
open Wall (Config)
open CenteredTileBound.Exchange
open WilsonBianchi (potential_inverse)
open StrongCouplingCrossing (Plane)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)]
  {β γ : ℝ} {k : ℕ} {p : Plane 4} {H : Finset (Box n)}

def corners (p : Plane 4) (x : Box n) : Finset (Box n) :=
  {x,x+unit n p.1.1,x+unit n p.1.2,x+unit n p.1.1+unit n p.1.2}

def branches (p : Plane 4) (x : Box n) : Finset (Edge n) :=
  {(x,p.1.1),(x,p.1.2),(x+unit n p.1.1,p.1.2)}

def opposite (p : Plane 4) (x : Box n) : Edge n := (x+unit n p.1.2,p.1.1)

def squares (p : Plane 4) (H : Finset (Box n)) : Finset (Edge n) :=
  H.biUnion (branches p) ∪ H.image (opposite p)

def squareSum (p : Plane 4) (H : Finset (Box n)) (V : Config n) :=
  ∑ x ∈ H, potential (face (unit n) V x (p.1.1,false) (p.1.2,false))

omit [∀ i, NeZero (n i)] in
theorem fix_branches (p : Plane 4) (x : Box n)
    (hi : 1 < n p.1.1) (hj : 1 < n p.1.2) : CanFix (branches p x) := by
  let i := p.1.1
  let j := p.1.2
  have hij : i ≠ j := ne_of_lt p.2
  have : Fact (1 < n i) := ⟨hi⟩
  have : Fact (1 < n j) := ⟨hj⟩
  have ha : unit n i ≠ 0 := fun h => by simpa [unit] using congrFun h i
  have hb : unit n j ≠ 0 := fun h => by simpa [unit] using congrFun h j
  have hc : unit n j ≠ unit n i := fun h => by simpa [unit,hij] using congrFun h i
  have hd : unit n i + unit n j ≠ 0 := fun h => by simpa [unit,hij] using congrFun h i
  intro U
  let g (y : Box n) := if y = x then (1:SU2) else
    if y = x+unit n i then U (x,i) else
    if y = x+unit n j then U (x,j) else U (x,i) * U (x+unit n i,j)
  refine ⟨g, ?_⟩
  have h0 : g x = 1 := by simp [g]
  have h1 : g (x+unit n i) = U (x,i) := by simp [g,ha]
  have h2 : g (x+unit n j) = U (x,j) := by simp [g,hb,hc]
  have h3 : g (x+unit n i+unit n j) = U (x,i) * U (x+unit n i,j) := by
    simp [g,add_assoc,ha,hb,hd]
  intro l hl
  change l ∈ ({(x,i),(x,j),(x+unit n i,j)} : Finset (Edge n)) at hl
  simp only [mem_insert,mem_singleton] at hl
  rcases hl with rfl|rfl|rfl <;> simp [CenteredWords.gauge,h0,h1,h2,h3]

omit [∀ i, NeZero (n i)] in
theorem fix_family (hi : 1 < n p.1.1) (hj : 1 < n p.1.2)
    (hd : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ corners p x, z ∈ corners p y → x = y) :
    CanFix (H.biUnion (branches p)) := by
  intro U
  choose f hf using fun x => fix_branches p x hi hj U
  let P (z x) := x ∈ H ∧ z ∈ corners p x
  let g (z) := if h : ∃ x, P z x then f h.choose z else 1
  have he (x) (hx : x ∈ H) (z) (hz : z ∈ corners p x) : g z = f x z := by
    have hh : ∃ x, P z x := ⟨x,hx,hz⟩
    rw [show g z = f hh.choose z from dite_eq_left hh]
    rw [hd _ hh.choose_spec.1 x hx z hh.choose_spec.2 hz]
  refine ⟨g, fun l hl => ?_⟩
  obtain ⟨x,hx,hl⟩ := mem_biUnion.mp hl
  have hh : l.1 ∈ corners p x ∧ Tree.tip l ∈ corners p x := by
    simp only [branches,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl <;> simp [Tree.tip,corners]
  unfold Tree.tip at hh
  simpa only [CenteredWords.gauge,he x hx _ hh.1,he x hx _ hh.2] using
    (show CenteredWords.gauge (unit n) (f x) U l = 1 from hf x l hl)

omit [∀ i, NeZero (n i)] in
theorem patch_covers (p : Plane 4) (H : Finset (Box n)) (V : Config n) :
    4 * squareSum p H V ≤ faces V H 2 := by
  rw [local_action]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact sum_le_sum fun x _ => single_le_sum (f := fun q : Plane 4 =>
    potential (face (unit n) V x (q.1.1,false) (q.1.2,false)))
    (fun q _ => (potential_bounds _).1) (mem_univ p)

omit [∀ i, NeZero (n i)] in
theorem free_branches (p : Plane 4) (H : Finset (Box n)) (V : Config n)
    (hv : ∀ l ∈ H.biUnion (branches p), V l = 1) :
    freeCost (squares p H \ H.biUnion (branches p)) V ≤ 1/4 * faces V H 2 := by
  have ha : squares p H \ H.biUnion (branches p) ⊆ H.image (opposite p) := by
    intro l hl
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hl
    exact (mem_union.mp hl).resolve_left hn
  have ht := sum_le_sum_of_subset_of_nonneg (f := fun l => potential (V l)) ha
    (fun _ _ _ => (potential_bounds _).1)
  have hi : Set.InjOn (opposite (n := n) p) H := by
    intro x _ y _ h
    exact add_right_cancel (congrArg Prod.fst h)
  rw [sum_image hi] at ht
  refine ht.trans (le_trans (le_of_eq ?_ : _ ≤ squareSum p H V) ?_)
  · refine sum_congr rfl fun x hx => ?_
    have he (l) (hl : l ∈ branches p x) := hv l (mem_biUnion.mpr ⟨x,hx,hl⟩)
    have h1 := he (x,p.1.1) (by simp [branches])
    have h2 := he (x,p.1.2) (by simp [branches])
    have h3 := he (x+unit n p.1.1,p.1.2) (by simp [branches])
    simp [opposite,face,CenteredWords.read,delta,h1,h2,h3,potential_inverse]
  · linarith only [patch_covers p H V]

omit [∀ i, NeZero (n i)] in
theorem squareSum_local {X U : Config n} (hu : ∀ l ∈ squares p H, X l = U l) :
    squareSum p H X = squareSum p H U := by
  refine sum_congr rfl fun x hx => ?_
  have he (l) (hl : l ∈ branches p x) :=
    hu l (mem_union_left _ (mem_biUnion.mpr ⟨x,hx,hl⟩))
  have h1 := he (x,p.1.1) (by simp [branches])
  have h2 := he (x,p.1.2) (by simp [branches])
  have h3 := he (x+unit n p.1.1,p.1.2) (by simp [branches])
  have h4 := hu (opposite p x) (mem_union_right _ (mem_image_of_mem _ hx))
  unfold opposite at h4
  simp [face,CenteredWords.read,delta,h1,h2,h3,h4]

theorem generated_squares (r : List ℝ)
    (hk : 1 ≤ k) (hγ : 0 < γ) (hβ : γ ≤ β) (hs : ∀ s ∈ r, γ ≤ s)
    (he : ∀ i, Even (periods n (schedule k r) i))
    (hi : 1 < n p.1.1) (hj : 1 < n p.1.2)
    (hd : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ corners p x, z ∈ corners p y → x = y)
    (U : Config n) :
    let M := partialMass (squares p H) (evolve β n (schedule k r))
    let t := rate k * γ
    log (M U) - log (M 1) + 4*t*squareSum p H U ≤
      (97+precisionPatchPrice β r/t)*(ancestry k r.length * H.card) := by
  have hm := generated_patch H r hk hγ hβ hs he (fix_family hi hj hd)
    (T := squares p H) subset_union_left (C := 1/4) (by norm_num)
    (free_branches p H) U (e := 4 * squareSum p H U) (by
      intro X hx
      rw [←squareSum_local hx]
      exact patch_covers p H X)
  have hn := rate_pos k
  dsimp only at hm ⊢
  rw [show 1+4*(precisionPatchPrice β r+96*(rate k*γ))*(1/4)/(rate k*γ) =
      97+precisionPatchPrice β r/(rate k*γ) by field_simp [hn.ne']; ring] at hm
  linarith only [hm]

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.HaarVolume
