import Mettapedia.Combinatorics.WitnessRigidity.BlockGluingHierarchy

/-!
# Two crossing partitions with three requests

The first partition observes a bit. The other flips the bit on the last
tag only. Every variable has two answers, equally weighted.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BlockGluing
open Finset TournamentOrder Quantile
open scoped Classical

variable {A I K M : Type*} {R : A → A → Prop}
variable [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

noncomputable section

namespace Crossing

theorem match_two {a b c e : A} (d : M) (hd : 0 ≤ d)
    (h : a ≠ b) (g : c ≠ e) (l : R a c) (r : R b e) :
    Coupled R (two d (node a b h)) (two d (node c e g)) (d+d) := by
  let f (z i : Bool) := if i then sample c e z else sample a b z
  have hr : Realizes (A := fun _ : Bool => A) univ (fun _ => d) f
      (fun i => if i then two d (node c e g) else two d (node a b h)) (d+d) := by
    refine ⟨fun _ _ => hd,by rw [Fintype.sum_bool],?_⟩
    intro i x
    cases i
    · exact sample_two h _ x
    · exact sample_two g _ x
  refine hr.admits ?_
  intro z _
  cases z
  · exact r
  · exact l

abbrev Answer := Fin 3 × Bool

def read (b : Bool) (x : Answer) := if b ∧ x.1 = 2 then !x.2 else x.2

def part (b : Bool) (x y : Answer) := read b x = read b y

def triangle (i j : Fin 3) (b : Bool) :=
  (i = 0 ∧ j = 1 ∧ b = false) ∨ (i = 1 ∧ j = 2 ∧ b = false) ∨
    (i = 0 ∧ j = 2 ∧ b = true)

def options (i : Fin 3) : Node Answer := node (i,false) (i,true) (by simp)

theorem equivalences (b : Bool) : Equivalence (part b) :=
  ⟨fun _ => rfl,fun h => Eq.symm h,fun h g => Eq.trans h g⟩

theorem crossing : ∀ a b : Bool, ∃ z, read false z = a ∧ read true z = b := by
  intro a b
  cases a <;> cases b
  · exact ⟨(0,false),rfl,rfl⟩
  · exact ⟨(2,false),rfl,rfl⟩
  · exact ⟨(2,true),rfl,rfl⟩
  · exact ⟨(0,true),rfl,rfl⟩

theorem pairwise {d : M} (hd : 0 ≤ d) :
    Local part triangle (fun i => two d (options i)) (d+d) := by
  rintro _ _ _ (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
  · exact match_two d hd _ _ rfl rfl
  · exact match_two d hd _ _ rfl rfl
  · dsimp only [options]
    rw [node_swap ((2 : Fin 3),false) (2,true)]
    exact match_two d hd _ _ rfl rfl

omit [IsOrderedAddMonoid M] in
theorem rows {d : M} (hd : 0 ≤ d) :
    Rows (A := fun _ : Fin 3 => Answer) (fun i => two d (options i)) (d+d) :=
  ⟨fun i => (two_rows hd).nn (options i),fun i => (two_rows hd).total (options i)⟩

omit [IsOrderedAddMonoid M] in
theorem impossible {d : M} {x : Fin 3 → Answer} (h : Agrees part triangle x)
    (hs : ∀ i, 0 < two d (options i) (x i)) : False := by
  have tag (i : Fin 3) : (x i).1 = i := by
    have hh : x i ∈ (options i).val := by
      by_contra hn
      simpa [two,hn] using hs i
    rcases node_mem.mp hh with g|g <;> rw [g]
  have h01 : (x 0).2 = (x 1).2 := h 0 1 false (.inl ⟨rfl,rfl,rfl⟩)
  have h12 : (x 1).2 = (x 2).2 := h 1 2 false (.inr (.inl ⟨rfl,rfl,rfl⟩))
  have h02 := h 0 2 true (.inr (.inr ⟨rfl,rfl,rfl⟩))
  simp [part,read,tag,h01,h12] at h02

theorem no_law {d : M} (hd : 0 < d) :
    ¬ Admits (A := fun _ : Fin 3 => Answer) (Agrees part triangle)
      (fun i => two d (options i)) (d+d) := by
  intro h
  obtain ⟨_,hg,hp⟩ := supported (add_pos hd hd) h
  exact impossible hg hp

theorem no_order : ¬ Common (Blocks part) := by
  intro hc
  exact no_law Int.zero_lt_one
    ((joint_iff_local equivalences hc (rows Int.zero_lt_one.le)
      (add_nonneg Int.zero_lt_one.le Int.zero_lt_one.le)).mpr (pairwise Int.zero_lt_one.le))

end Crossing

end

end Mettapedia.Combinatorics.WitnessRigidity.BlockGluing
