import MettapediaFourColor.LocalPortTurnRoots

/-!
# Curvature left outside a connected set

For each division the two totals sum to the original Euler surplus.
A nonempty connected proper set uses at most six units. Its complement
therefore has at least six, regardless of the number of components there.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

def Together (G : SimpleGraph W) (s : Finset W) :=
  ∀ b : Finset W, (∃ i ∈ s, i ∈ b) →
    (∀ i ∈ b, ∀ j ∈ s, G.Adj i j → j ∈ b) → s ⊆ b

theorem together_of_induce (c : (G.induce (↑s : Set W)).Preconnected) : Together G s := by
  rintro b ⟨i,m,e⟩ step j mj
  have aux (v : (↑s : Set W)) (r : (G.induce (↑s : Set W)).Reachable ⟨i,m⟩ v) :
      v.val ∈ b := by
    rw [reachable_iff_reflTransGen] at r
    induction r with
    | refl => exact e
    | @tail x y _ edge h => exact step _ h _ y.property edge
  exact aux ⟨j,mj⟩ (c _ _)

variable [DecidableEq W]

theorem Together.attach (c : Together G s) (m : y ∈ s) (e : G.Adj x y) :
    Together G (Insert.insert x s) := by
  rintro b ⟨i,h,k⟩ step
  have f : ∃ j ∈ s, j ∈ b := by
    rcases Finset.mem_insert.mp h with rfl|a
    · exact ⟨_,m,step _ k _ (Finset.mem_insert_of_mem m) e⟩
    exact ⟨_,a,k⟩
  have g : s ⊆ b := c b f (fun _ a _ z => step _ a _ (Finset.mem_insert_of_mem z))
  exact Finset.insert_subset (step _ (g m) _ (Finset.mem_insert_self _ _) e.symm) g

variable [Fintype W]

omit [DecidableEq W] in
theorem exposed (c : G.Preconnected) (n : s.Nonempty) (o : s ≠ Finset.univ) :
    ∃ i ∈ s, Border G s i := by
  by_contra h
  obtain ⟨x,m⟩ := n
  apply o
  apply Finset.eq_univ_of_forall
  intro i
  have w := c x i
  rw [reachable_iff_reflTransGen] at w
  induction w with
  | refl => exact m
  | @tail i j _ l k => exact Classical.byContradiction fun v => h ⟨i,k,j,l,v⟩

variable [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
include geo

omit [DecidableEq W] in
theorem Together.six (k : Together G s) (c : G.Preconnected) (n : s.Nonempty)
    (o : s ≠ Finset.univ) : total G s ≤ 6 := by
  classical
  obtain ⟨i,m,l⟩ := exposed c n o
  have z : Roots G s {i} :=
    ⟨Finset.singleton_subset_iff.mpr m,by simpa,fun b e => k b
      ⟨_,m,Finset.singleton_subset_iff.mp e⟩⟩
  simpa using z.bound geo

theorem split (s : Finset W) : total G s + total G sᶜ = total G Finset.univ := by
  induction s using Finset.induction_on with
  | empty => simp [total]
  | @insert x s out ih =>
    have m := add geo (Finset.notMem_erase x sᶜ)
    rw [Finset.insert_erase (Finset.mem_compl.mpr out),runs_erase,← same_runs geo s] at m
    have eq : (Insert.insert x s)ᶜ = sᶜ.erase x := by
      ext
      simp
    rw [eq,add geo out]
    omega

omit [DecidableEq W] in
theorem full (x : W) : weight G Finset.univ x = 6 - (G.degree x : ℤ) := by
  classical
  have e : spokesIn G Finset.univ x = G.neighborFinset x := by ext; simp
  have a : starts R Finset.univ x = ∅ := by ext; simp [mem_starts]
  rw [measure geo,e,a,card_neighborFinset_eq_degree]
  simp

def Euler (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ x, (6 - (G.degree x : ℤ)) = 12

theorem outside (c : G.Preconnected) (balance : Euler G)
    (k : Together G s) (n : s.Nonempty) (o : s ≠ Finset.univ) :
    6 ≤ total G sᶜ := by
  have h := k.six geo c n o
  have all : total G Finset.univ = 12 := by
    unfold total
    simp_rw [full geo]
    exact balance
  have m := split geo s
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature
