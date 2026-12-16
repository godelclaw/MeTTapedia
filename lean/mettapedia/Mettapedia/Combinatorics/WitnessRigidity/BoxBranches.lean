import Mettapedia.Combinatorics.WitnessRigidity.BoxExpansion

/-!
# Composing representations of restriction fibers

Nonabsorbing cells are products. There are two ways to represent
a union of cylinders. Inclusion-exclusion uses the two smaller
representations and their product. Conditioning on one side holds
that side fixed while using the other representation.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {D E : Diagram} {P Q : D.Out → Prop} {R : E.Out → Prop}
  {a : Bool} {i j k l m n : ℕ} {K : Type*} [CommRing K]

def Packed (D : Diagram) (K : Type*) [CommRing K] (m n : ℕ) :=
  ∀ r, D.Small K (D.cell r) m n

theorem Packed.weaken (h : D.Packed K i j) (x : i ≤ m) (y : j ≤ n) : D.Packed K m n :=
  fun r => (h r).weaken x y

theorem Packed.combine (p : D.Packed K i j) (q : E.Packed K k l)
    (x : i*k ≤ m) (y : j*l ≤ n)
    (z : (node a D E).Small K ((node a D E).cell (.inl a)) m n) :
    (node a D E).Packed K m n := by
  have lift (r s) (t : Code (node a D E).Live)
      (e : ∀ (u : Code D.Live) (v : Code E.Live), step a u v = t ↔ u = r ∧ v = s) :
      (node a D E).Small K ((node a D E).cell t) m n :=
    (((p r).prod (q s) a).weaken x y).congr fun w => (e _ _).symm
  rintro (b|d|f|⟨d,f⟩)
  · rcases bool_split a b with eq|eq
    · subst b; exact z
    subst b
    exact lift (.inl (!a)) (.inl (!a)) _ fun _ _ => neutral_iff
  · exact lift (.inr d) (.inl (!a)) _ fun _ _ => left_iff d
  · exact lift (.inl (!a)) (.inr f) _ fun _ _ => right_iff f
  exact lift (.inr d) (.inr f) _ fun _ _ => pair_iff d f

theorem Packed.union (p : D.Packed K i j) (q : E.Packed K k l)
    (t : Formula D) (u : Formula E) (x : i*k ≤ m) (y : j*l ≤ n)
    (s : i+k ≤ m) (b : j+l+j*l ≤ n) (a : Bool) : (node a D E).Packed K m n :=
  p.combine q x y
    (((Small.cylinders t u (p (.inl a)) (q (.inl a)) a).weaken s b).congr
      fun _ => absorb_iff.symm)

theorem volume_add (t : Formula D) (P : D.Out → Prop) :
    D.volume P + D.volume (fun w => ¬ P w) = 2^D.n := by
  classical
  rw [volume_card,volume_card,← env_card t,Fintype.card_subtype_compl,
    Nat.add_sub_of_le (Fintype.card_subtype_le P)]

theorem volume_le (t : Formula D) (P : D.Out → Prop) : D.volume P ≤ 2^D.n := by
  have := volume_add t P
  omega

theorem all_points (K : Type*) [CommRing K] (t : Formula D) :
    D.Packed K (2^D.n) (2^D.n) :=
  fun _ => (points K D _).weaken (volume_le t _) (volume_le t _)

theorem Packed.fix_left (q : E.Packed K m m) (t : Formula D) (u : Formula E)
    (v : 1 ≤ m) (a : Bool) : (node a D E).Packed K (2^D.n*m) (2^D.n*m) := by
  apply (all_points K t).combine q le_rfl le_rfl
  let P := D.cell (.inl a)
  have x := (points K D P).left u a
  have y := (points K D (fun w => ¬P w)).prod (q (.inl a)) a
  have z := x.disjoint y (fun _ i j => j.1 i)
  have b : D.volume P + D.volume (fun w => ¬P w)*m ≤ 2^D.n*m := by
    rw [← volume_add t P,add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ v) _
  apply (z.weaken b b).congr
  rintro ⟨w,r⟩
  change D.cut w = .inl a ∨ (¬D.cut w = .inl a) ∧ E.cut r = .inl a ↔
    step a (D.cut w) (E.cut r) = .inl a
  rw [absorb_iff]
  tauto

theorem Packed.fix_right (p : D.Packed K m m) (t : Formula D) (u : Formula E)
    (v : 1 ≤ m) (a : Bool) : (node a D E).Packed K (m*2^E.n) (m*2^E.n) := by
  apply p.combine (all_points K u) le_rfl le_rfl
  let R := E.cell (.inl a)
  have x := (points K E R).right t a
  have y := (p (.inl a)).prod (points K E (fun w => ¬R w)) a
  have z := x.disjoint y (fun _ i j => j.2 i)
  have b : E.volume R + m*E.volume (fun w => ¬R w) ≤ m*2^E.n := by
    rw [← volume_add u R,mul_add]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ v) _
  apply (z.weaken b b).congr
  rintro ⟨w,r⟩
  change E.cut r = .inl a ∨ D.cut w = .inl a ∧ (¬E.cut r = .inl a) ↔
    step a (D.cut w) (E.cut r) = .inl a
  rw [absorb_iff]
  tauto

theorem Packed.missing_right (p : D.Packed K i j) (q : E.Packed K k l)
    (u : Formula E) (x : 0 < k) (y : 0 < l) (h : ¬ E.Forced a) :
    (node a D E).Packed K (i*k) (j*l) := by
  apply p.combine q le_rfl le_rfl
  apply (((p (.inl a)).left u a).weaken (Nat.le_mul_of_pos_right _ x)
    (Nat.le_mul_of_pos_right _ y)).congr
  intro w
  exact (or_iff_left (fun g => h ⟨w.2,g⟩)).symm.trans absorb_iff.symm

theorem Packed.missing_left (p : D.Packed K i j) (q : E.Packed K k l)
    (t : Formula D) (x : 0 < i) (y : 0 < j) (h : ¬ D.Forced a) :
    (node a D E).Packed K (i*k) (j*l) := by
  apply p.combine q le_rfl le_rfl
  apply (((q (.inl a)).right t a).weaken (Nat.le_mul_of_pos_left _ x)
    (Nat.le_mul_of_pos_left _ y)).congr
  intro w
  exact (or_iff_right (fun g => h ⟨w.1,g⟩)).symm.trans absorb_iff.symm

theorem exterior (K : Type*) [CommRing K] (t : Formula D) (c : D.c = 0) :
    D.Packed K (2^(D.n-1)) (2^(D.n-1)) := by
  induction t with
  | inner s => change 1 = 0 at c; contradiction
  | outer s =>
    rintro (b|i)
    · apply Basic.small
      refine ⟨0,(Box.point (D := outer s) (b ^^ s)).of_iff ?_⟩
      intro w
      change Bool at w
      cases w <;> cases b <;> cases s <;> simp [outer,cell]
    exact (show Empty from i).elim
  | @node a D E t u _ ih =>
    change D.c + E.c = 0 at c
    have := u.nonempty
    have k := (ih (by omega)).fix_left t u (Nat.two_pow_pos _) a
    rw [← pow_add,show D.n + (E.n-1) = (node a D E).n - 1 by
      change _ = D.n + E.n - 1
      omega] at k
    exact k

theorem no_constant (t : Formula D) (g : D.Active) (h : ¬ ∃ b, D.Forced b) : D.c = 1 ∧ D.n = 0 := by
  cases t with
  | inner s => exact ⟨rfl,rfl⟩
  | outer s => exact (h ⟨s,force_guard (Formula.outer s) rfl s⟩).elim
  | @node a D E t u =>
    exfalso
    apply h
    rcases Nat.eq_zero_or_pos D.c with d|d
    · obtain ⟨x,e⟩ := force_guard t d a
      obtain ⟨y,_⟩ := u.both a
      exact ⟨a,(x,y),(absorb_iff (x := D.cut x) (y := E.cut y)).mpr (.inl e)⟩
    rcases Nat.eq_zero_or_pos E.c with r|r
    · obtain ⟨y,e⟩ := force_guard u r a
      obtain ⟨x,_⟩ := t.both a
      exact ⟨a,(x,y),(absorb_iff (x := D.cut x) (y := E.cut y)).mpr (.inr e)⟩
    obtain ⟨x,e⟩ := g.left_forced (u.positive.mpr r)
    obtain ⟨y,f⟩ := g.right_forced (t.positive.mpr d)
    exact ⟨!a,(x,y),(neutral_iff (x := D.cut x) (y := E.cut y)).mpr ⟨e,f⟩⟩

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
