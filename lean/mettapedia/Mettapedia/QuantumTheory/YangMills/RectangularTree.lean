import Mettapedia.QuantumTheory.YangMills.SU2CenteredEvolution
import Mettapedia.ProbabilityTheory.TriangularTransport

/-!
# A spanning tree and independent plaquettes on a rectangular torus

For every nonzero vertex choose one incoming tree edge decreasing
the coordinate sum on the way back to zero. Each other incoming
edge at that vertex has a plaquette determined by the two directions.
The two opposite edges in that plaquette start at a lower height.
This also handles links crossing the periodic boundary.

The tree and plaquette changes of variables are triangular for two
different orders. Both preserve the full product Haar measure.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Tree

open CenteredConnectors CenteredWords
open SU2WilsonBlockPilot (SU2)
open Mettapedia.ProbabilityTheory

variable {n : Axis → ℕ} [∀ i, NeZero (n i)]

abbrev Edge (n : Axis → ℕ) := Box n × Axis

def height (x : Box n) := ∑ i, (x i).val

omit [∀ i, NeZero (n i)] in
private lemma some_axis (x : Box n) (hx : x ≠ 0) : ∃ i, x i ≠ 0 := by
  by_contra! h
  exact hx (funext h)

def direction (x : Box n) : Axis :=
  if h : x ≠ 0 then (some_axis x h).choose else 0

omit [∀ i, NeZero (n i)] in
lemma active {x : Box n} (hx : x ≠ 0) : x (direction x) ≠ 0 := by
  rw [direction, dite_eq_left hx]
  exact (some_axis x hx).choose_spec

lemma lower (x : Box n) (i : Axis) (h : x i ≠ 0) :
    height (x - unit n i) < height x := by
  have hh := (ZMod.val_ne_zero _).mpr h
  have he := (x i).val_lt
  have : Fact (1 < n i) := ⟨by omega⟩
  have hs : ∑ j ∈ univ.erase i, ((x - unit n i) j).val =
      ∑ j ∈ univ.erase i, (x j).val := by
    refine sum_congr rfl fun j hj => ?_
    simp only [Pi.sub_apply, unit, ite_eq_right (mem_erase.mp hj).1, sub_zero]
  unfold height
  rw [← sum_erase_add _ _ (mem_univ i), hs,
      ← sum_erase_add _ (fun j => (x j).val) (mem_univ i)]
  simp only [Pi.sub_apply, unit, ite_true]
  rw [ZMod.val_sub (by rw [ZMod.val_one]; omega), ZMod.val_one]
  omega

def tip (l : Edge n) : Box n := l.1 + unit n l.2

def incoming (x : Box n) : Edge n := (x - unit n (direction x), direction x)

omit [∀ i, NeZero (n i)] in
@[simp] theorem tip_incoming (x : Box n) : tip (incoming x) = x := sub_add_cancel _ _

def tree (n : Axis → ℕ) [∀ i, NeZero (n i)] : Finset (Edge n) :=
  (univ.erase 0).image incoming

lemma tree_iff (l : Edge n) :
    l ∈ tree n ↔ tip l ≠ 0 ∧ direction (tip l) = l.2 := by
  constructor
  · intro hl
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    rw [tip_incoming]
    exact ⟨(mem_erase.mp hx).1,rfl⟩
  · rintro ⟨hx,hd⟩
    refine mem_image.mpr ⟨tip l, mem_erase.mpr ⟨hx,mem_univ _⟩,?_⟩
    simp only [incoming,hd]
    simp [tip]

theorem tree_card (n : Axis → ℕ) [∀ i, NeZero (n i)] :
    #(tree n) = Fintype.card (Box n) - 1 := by
  rw [tree,card_image_of_injective _ (Function.LeftInverse.injective tip_incoming),
    card_erase_of_mem (mem_univ _),card_univ]

theorem free_card (n : Axis → ℕ) [∀ i, NeZero (n i)] :
    #(tree n)ᶜ = 3 * Fintype.card (Box n) + 1 := by
  have hh := Fintype.card_pos (α := Box n)
  rw [card_compl,tree_card,Fintype.card_prod,show Fintype.card Axis = 4 from by decide]
  omega

def selected (n : Axis → ℕ) [∀ i, NeZero (n i)] : Finset (Edge n) :=
  (tree n)ᶜ \ (univ.image (fun i : Axis => (-unit n i,i)))

lemma selected_iff (l : Edge n) :
    l ∈ selected n ↔ tip l ≠ 0 ∧ direction (tip l) ≠ l.2 := by
  have hx : l ∈ univ.image (fun i : Axis => (-unit n i,i)) ↔ tip l = 0 := by
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact neg_add_cancel _
    · intro h
      exact mem_image.mpr ⟨l.2,mem_univ _,Prod.ext (eq_neg_of_add_eq_zero_left h).symm rfl⟩
  rw [selected,mem_sdiff,mem_compl,tree_iff,hx]
  tauto

theorem selected_card (n : Axis → ℕ) [∀ i, NeZero (n i)] :
    #(selected n) = 3 * (Fintype.card (Box n) - 1) := by
  have hs : univ.image (fun i : Axis => (-unit n i,i)) ⊆ (tree n)ᶜ := by
    intro l hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    rw [mem_compl,tree_iff]
    simp [tip]
  have hi : Function.Injective (fun i : Axis => (-unit n i,i)) := fun i j h => congrArg Prod.snd h
  rw [selected,card_sdiff_of_subset hs,free_card,card_image_of_injective _ hi,
      card_univ,show Fintype.card Axis = 4 from by decide]
  omega


variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  (μ : Measure G) [SigmaFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

/-- Variables on the tree slots specify the site gauge. -/
def frame (u : Edge n → G) (x : Box n) :=
  if x = 0 then 1 else (u (incoming x))⁻¹

def vary (u U : Edge n → G) (l : Edge n) :=
  if l ∈ tree n then U l else u l * U l

private def depth (l : Edge n) :=
  if l ∈ tree n then height (tip l) else (univ.sup (fun x : Box n => height x)) + 1

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
private lemma frame_eq {x : Box n} {l : Edge n}
    {u v : Edge n → G} (h : ∀ i, depth i < depth l → u i = v i)
    (hx : height x < depth l) : frame u x = frame v x := by
  by_cases hz : x = 0
  · simp [frame,hz]
  have hi : incoming x ∈ tree n := (tree_iff _).mpr (by simp [hz,incoming,tip])
  rw [frame, frame, h (incoming x) (by rwa [depth,ite_eq_left hi,tip_incoming])]

/-- A Haar product chart centered at any prescribed field. Tree variables
act on all incident links, and free variables perturb the other links. -/
theorem chart (U : Edge n → G) :
    MeasurePreserving (fun u => gauge (unit n) (frame u) (vary u U))
      (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  let f (l : Edge n) (u : Edge n → G) (a : G) :=
    if l ∈ tree n then frame u l.1 * U l * a
    else frame u l.1 * (a * U l) * (frame u (tip l))⁻¹
  have he : (fun u => gauge (unit n) (frame u) (vary u U)) =
      (fun u l => f l u (u l)) := by
    funext u l
    by_cases hl : l ∈ tree n
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
      have h0 := (mem_erase.mp hx).1
      change frame u _ * vary u U _ * (frame u (tip (incoming x)))⁻¹ = _
      rw [tip_incoming]
      simp only [vary,f,ite_eq_left hl,frame,ite_eq_right h0,inv_inv]
    · simp [CenteredWords.gauge,vary,f,hl,tip]
  rw [he]
  refine measurePreserving_triangular _ depth f ?_ ?_ ?_
  · intro l
    unfold f frame
    split_ifs <;> fun_prop
  · intro l u v h
    by_cases hl : l ∈ tree n
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
      have h1 : height (incoming x).1 < depth (incoming x) := by
        rw [depth,ite_eq_left hl,tip_incoming]
        exact lower _ _ (active (mem_erase.mp hx).1)
      simp only [f,ite_eq_left hl,frame_eq h h1]
    · have h1 (x : Box n) : height x < depth l := by
        rw [depth,ite_eq_right hl]
        exact Nat.lt_succ_of_le (le_sup (f := height) (mem_univ x))
      simp only [f,ite_eq_right hl,frame_eq h (h1 _)]
  · intro l u
    unfold f
    split
    · exact measurePreserving_mul_left μ _
    · exact (measurePreserving_mul_right μ _).comp
        ((measurePreserving_mul_left μ _).comp (measurePreserving_mul_right μ _))


def side (l : Edge n) : Axis := direction (tip l)
def foot (l : Edge n) : Box n := l.1 - unit n (side l)

omit [∀ i, NeZero (n i)] in
lemma foot_tip (l : Edge n) : foot l + unit n l.2 = (incoming (tip l)).1 := by
  simp only [foot, side, incoming, tip]
  abel

def around (l : Edge n) (U : Edge n → G) (a : G) :=
  U (foot l,side l) * a * (U (incoming (tip l)))⁻¹ * (U (foot l,l.2))⁻¹

/-- Replace a link by its oriented plaquette at every selected position. -/
def coordinates (U : Edge n → G) (l : Edge n) :=
  if l ∈ selected n then around l U (U l) else U l

private def order (l : Edge n) := if l ∈ tree n then 0 else height l.1 + 1

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
private lemma past {l : Edge n} (hl : l ∈ selected n) {U V : Edge n → G}
    (h : ∀ i, order i < order l → U i = V i) : around l U = around l V := by
  obtain ⟨ht,hd⟩ := (selected_iff l).mp hl
  have hn : l ∉ tree n := fun he => hd ((tree_iff _).mp he).2
  have he : l.1 (side l) ≠ 0 := by
    have := active ht
    change (l.1 + unit n l.2) (side l) ≠ 0 at this
    simpa [unit,show side l ≠ l.2 from hd] using this
  have hh := lower l.1 _ he
  have hr (i : Axis) : order (foot l,i) < order l := by
    rw [order,order,ite_eq_right hn]
    split
    · omega
    · exact Nat.succ_lt_succ hh
  have hi : incoming (tip l) ∈ tree n := (tree_iff _).mpr (by rw [tip_incoming]; exact ⟨ht,rfl⟩)
  have hu : order (incoming (tip l)) < order l := by
    rw [order, order, ite_eq_left hi, ite_eq_right hn]
    omega
  funext a
  rw [around, around,h _ (hr _),h _ (hr _),h _ hu]

theorem haar :
    MeasurePreserving (coordinates (n := n) (G := G)) (Measure.pi fun _ => μ)
      (Measure.pi fun _ => μ) := by
  let f (l : Edge n) (U : Edge n → G) (a : G) :=
    if l ∈ selected n then around l U a else a
  refine measurePreserving_triangular _ order f ?_ ?_ ?_
  · intro l
    unfold f around
    split <;> fun_prop
  · intro l u v h
    by_cases hl : l ∈ selected n
    · simp only [f,past hl h]
    · simp [f,hl]
  · intro l u
    unfold f around
    split
    · exact (measurePreserving_mul_right μ _).comp
        ((measurePreserving_mul_right μ _).comp (measurePreserving_mul_left μ _))
    · exact MeasurePreserving.id _


variable (n) in
abbrev Chosen := {l : Edge n // l ∈ selected n}

def pair (x : Chosen n × Bool) : Axis × Axis × Box n :=
  if x.2 then (side x.1.val,x.1.val.2,foot x.1.val)
  else (x.1.val.2,side x.1.val,foot x.1.val)

lemma at_tip (x : Chosen n × Bool) :
    (pair x).2.2 + unit n (pair x).1 + unit n (pair x).2.1 = tip x.1.val := by
  rcases x with ⟨l,_|_⟩ <;> simp [pair,foot,tip]
  abel

theorem pair_injective : Function.Injective (pair (n := n)) := by
  rintro ⟨l,r⟩ ⟨k,s⟩ he
  have ht := (at_tip (l,r)).symm.trans (by rw [he,at_tip])
  change tip l.val = tip k.val at ht
  have hs : side l.val = side k.val := congrArg direction ht
  have hl : side l.val ≠ l.val.2 := ((selected_iff _).mp l.property).2
  have hc : l.val.2 = k.val.2 → l = k := by
    intro hi
    apply Subtype.ext
    apply Prod.ext _ hi
    unfold tip at ht
    rw [hi] at ht
    exact add_right_cancel ht
  cases r <;> cases s <;> simp [pair, ← hs] at he
  · rw [hc he.1]
  · exact (hl he.1.symm).elim
  · exact (((selected_iff _).mp k.property).2 (hs.symm.trans he.1)).elim
  · rw [hc he.1]

theorem oriented (U : Edge n → SU2) (l : Chosen n) :
    coordinates U l.val =
      face (unit n) U (foot l.val) (side l.val,false) (l.val.2,false) := by
  rw [coordinates, ite_eq_left l.property,around]
  simp only [face,CenteredWords.read,delta, Bool.false_eq_true,ite_false,foot_tip]
  simp [foot,side,incoming,tip,sub_add_cancel]


open SU2WilsonBlockIntegration (potential potential_bounds)
open WilsonBianchi (potential_inverse)

/-- All selected contributions are present in the Wilson action with
their original coefficients, even when some periods equal one. -/
theorem subset_action (U : Edge n → SU2) :
    ∑ l ∈ selected n, potential (coordinates U l) ≤ action (unit n) U := by
  let f (z : Axis × Axis × Box n) :=
    potential (face (unit n) U z.2.2 (z.1,false) (z.2.1,false))
  have hl : ∑ x : Chosen n × Bool, f (pair x) ≤ ∑ y, f y := by
    rw [← sum_image (f := f) pair_injective.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (potential_bounds _).1
  have he (l : Chosen n) : ∑ r : Bool, f (pair (l,r)) = 2 * potential (coordinates U l.val) := by
    rw [oriented U l,Fintype.sum_bool]
    simp only [f,pair,ite_true,Bool.false_eq_true,ite_false,two_mul]
    rw [face_swap (unit n) U _ (l.val.2,false),potential_inverse]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [two_action, ← sum_attach, mul_sum]
  rw [Fintype.sum_prod_type] at hl
  simp only [he, Fintype.sum_prod_type] at hl
  exact hl

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Tree
