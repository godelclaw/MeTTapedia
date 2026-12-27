import Mettapedia.Combinatorics.WitnessRigidity.BlockGluingMass

/-!
# Agreement networks of arbitrary overlapping partitions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BlockGluing
open Finset TournamentOrder Quantile
open scoped Classical

variable {A I K M : Type*} {R : A → A → Prop}
variable [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

noncomputable section

variable {E : K → A → A → Prop} {G : I → I → K → Prop}
variable {μ : I → A → M} {m : M}

def Blocks (E : K → A → A → Prop) (B : A → Prop) := ∃ k a, B = E k a

def Agrees (E : K → A → A → Prop) (G : I → I → K → Prop) (x : I → A) :=
  ∀ i j k, G i j k → E k (x i) (x j)

def Coupled (R : A → A → Prop) (u v : A → M) (m : M) :=
  Admits (A := fun _ : Bool => A) (fun x => R (x false) (x true))
    (fun b => if b then v else u) m

def Local (E : K → A → A → Prop) (G : I → I → K → Prop) (μ : I → A → M) (m : M) :=
  ∀ i j k, G i j k → Coupled (E k) (μ i) (μ j) m

def EqualBlocks [Fintype A] (E : K → A → A → Prop) (G : I → I → K → Prop) (μ : I → A → M) :=
  ∀ i j k, G i j k → Balanced (E k) (μ i) (μ j)

theorem local_of_joint (h : Admits (A := fun _ : I => A) (Agrees E G) μ m) :
    Local E G μ m := by
  obtain ⟨s,w,hs,hh⟩ := h
  intro i j k hk
  let ρ (b : Bool) := if b then j else i
  have he : (fun b => if b then μ j else μ i) = (fun b => μ (ρ b)) := by
    funext b
    cases b <;> rfl
  unfold Coupled
  rw [he]
  exact (hs.restrict ρ).admits fun z hz => hh z hz i j k hk

variable [Fintype A]

omit [IsOrderedAddMonoid M] in
theorem Coupled.balanced {u v : A → M} (h : Coupled R u v m) (hr : Equivalence R) :
    Balanced R u v := by
  obtain ⟨s,w,hs,hr'⟩ := h
  intro a
  refine (hs.event false (R a)).trans (Eq.trans ?_ (hs.event true (R a)).symm)
  congr 1
  apply filter_congr
  intro z hz
  exact ⟨fun h => hr.trans h (hr' z hz),fun h => hr.trans h (hr.symm (hr' z hz))⟩

omit [IsOrderedAddMonoid M] in
theorem Local.equal (h : Local E G μ m) (he : ∀ k, Equivalence (E k)) :
    EqualBlocks E G μ := fun i j k hk => (h i j k hk).balanced (he k)

theorem ordered [LinearOrder A] (he : ∀ k, Equivalence (E k))
    (hc : ∀ k a, Consecutive (E k a))
    (hμ : Rows (A := fun _ : I => A) μ m) (hb : EqualBlocks E G μ)
    {t : Finset (I → A)} {w : (I → A) → M} (hs : Sorted (A := fun _ : I => A) t w μ m)
    {x : I → A} (hx : x ∈ t) : Agrees E G x := by
  intro i j k hk
  exact (hb i j k hk).matching (he k) (hc k) (hμ.nn i) (hμ.nn j)
    (hs.endpoint hx i) (hs.endpoint hx j)

variable [Fintype I]

theorem joint_of_equal (he : ∀ k, Equivalence (E k)) (hc : Common (Blocks E))
    (hμ : Rows (A := fun _ : I => A) μ m) (hm : 0 ≤ m) (hb : EqualBlocks E G μ) :
    Admits (A := fun _ : I => A) (Agrees E G) μ m := by
  obtain ⟨ord,h⟩ := hc
  obtain ⟨t,w,hs⟩ := exists_sorted hμ hm
  exact ⟨t,w,hs.toRealizes,fun _ hx => ordered he
    (fun k a => h _ ⟨k,a,rfl⟩) hμ hb hs hx⟩

theorem joint_iff_equal (he : ∀ k, Equivalence (E k)) (hc : Common (Blocks E))
    (hμ : Rows (A := fun _ : I => A) μ m) (hm : 0 ≤ m) :
    Admits (A := fun _ : I => A) (Agrees E G) μ m ↔ EqualBlocks E G μ :=
  ⟨fun h => (local_of_joint h).equal he,joint_of_equal he hc hμ hm⟩

theorem joint_iff_local (he : ∀ k, Equivalence (E k)) (hc : Common (Blocks E))
    (hμ : Rows (A := fun _ : I => A) μ m) (hm : 0 ≤ m) :
    Admits (A := fun _ : I => A) (Agrees E G) μ m ↔ Local E G μ m :=
  ⟨local_of_joint,fun h => joint_of_equal he hc hμ hm (h.equal he)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.BlockGluing
