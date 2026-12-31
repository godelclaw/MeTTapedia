import MettapediaFourColor.LocalSignTarget

/-!
# Odd switches require two different kinds of junction
-/
namespace FourColor.Augment.Local.Sign
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open GoertzelV24TwoDefectParity Port Port.Vertex.Tally.Triad
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (g : Geometry G) {A : Chart G} {f : Sym2 V → Trit} {i j k : V}

def pin : Ink := (1,0)

def hit (c a : Trit) : Ink := if a = c then pin else 0

def junctions (A : Chart G) (f : Sym2 V → Trit) (c : Trit) : Finset V :=
  {v | A.row f v = 0 ∧ f s(v,A.a v) = c}

def active (z : V → Trit) : Finset V := {v | z v ≠ 0}

theorem incidence : ∀ a b t c : Trit, a + b + t = 0 →
    hit c a + (hit c b + hit c t) =
      (if b - a ≠ 0 then pin else 0) + (if b - a = 0 ∧ a = c then pin else 0) :=
  by decide +kernel

omit [DecidableEq V] in
include g in
theorem count_colour (A : Chart G) (h : Balanced G f) (c : Trit) :
    (active (A.row f)).card • pin = (junctions A f c).card • pin := by
  classical
  let m := fun e => hit c (f e)
  have both : ∑ v, amount G m v = 0 :=
    sum_vertexKirchhoffSum_on_boundary_eq_zero (G := G) (fun e => m e.val) _
      (fun i a => (a (mem_univ i)).elim)
  have atV (i : V) : amount G m i =
      (if A.row f i ≠ 0 then pin else 0) +
      (if A.row f i = 0 ∧ f s(i, A.a i) = c then pin else 0) := by
    obtain ⟨l,la,lb,m⟩ := last_neighbor g (A.left i) (A.right i) (A.ne i)
    have il := (m l).mpr (.inr (.inl rfl))
    rw [amount_at g (A.left i) (A.right i) il (A.ne i) la.symm lb.symm]
    exact incidence _ _ _ c (h _ _ _ _ (A.left i) (A.right i) il (A.ne i) la.symm lb.symm)
  simp_rw [atV] at both
  rw [sum_add_distrib,← sum_filter,← sum_filter,Finset.sum_const,Finset.sum_const,ink_zero] at both
  exact both

omit [DecidableEq V] in
theorem count_active {x y : V → Trit} (tips : only x i j) (ij : i ≠ j)
    (u : y i ≠ 0) (v : y j ≠ 0) :
    (active y).card = (changed x y).card + 2 := by
  classical
  have eq : active y = changed x y ∪ {i,j} := by
    ext z
    simp [active,changed,tips z]
    grind
  have no : Disjoint (changed x y) ({i,j} : Finset V) := by
    rw [Finset.disjoint_left]
    intro a t r
    exact (mem_filter.mp t).2.1 ((tips a).mpr (by simpa using r))
  rw [eq,card_union_of_disjoint no,card_pair ij]

theorem pin_odd {m : ℕ} : m • pin = pin ↔ Odd m := by
  have twice : pin + pin = 0 := ink_twice _
  constructor
  · intro h
    by_contra even
    obtain ⟨k,rfl⟩ := Nat.not_odd_iff_even.mp even
    rw [add_smul,← smul_add,twice,smul_zero] at h
    exact (by decide +kernel : (0 : Ink) ≠ pin) h
  rintro ⟨k,rfl⟩
  rw [two_mul,add_smul,add_smul,← smul_add,twice,smul_zero,zero_add,one_smul]

omit [DecidableEq V] in
include g in
/-- Each of the two nonzero trit values must occur at an odd number
of branching sites. The repeated zero also has odd multiplicity. -/
theorem junction_law {x : V → Trit} (p : Coherent A) (h : A.image x)
    (e : G.Adj i j) (tips : only x i j) (s : Balanced G f) (q : Pivot x (A.row f))
    (odd : Odd (changed x (A.row f)).card) (c : Trit) :
    Odd (junctions A f c).card := by
  obtain ⟨a,b⟩ := (odd_iff g p h ⟨f,s,rfl⟩ e tips q).mp odd
  rw [← pin_odd,← count_colour g A s c,count_active tips e.ne b (a ▸ b)]
  exact pin_odd.mpr (odd.add_even (by decide))

end
end FourColor.Augment.Local.Sign
