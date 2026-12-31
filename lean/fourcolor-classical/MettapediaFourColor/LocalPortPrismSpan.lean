import MettapediaFourColor.LocalPortPrismPin

/-!
# The arc test for indistinguishable boundary vertices

Every selected mask is constant on blocks that are never cut by
a single return interval. To see this, cancel one pair of changes
at a time. In particular two distinct blocks of the permanent
colour partition cannot cross on the rim.
-/
namespace FourColor.Augment.Local.Port.Dual.Prism
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {n : ℕ} [NeZero n]
  {z : Fin n → W} {i j b c d e f : Fin n} {a : Ink}

def cuts (t : Fin n → F2) := Finset.univ.filter fun i => t i ≠ t (i+1)

theorem span {w : Word n} {m} (diag : Diagram w a m)
    (agree : ∀ l, Turn w a l → (between l (m l) i ↔ between l (m l) j))
    (t : Fin n → F2) (sel : Selects m t) : t i = t j := by
  induction t using WellFounded.induction (measure (fun t : Fin n → F2 => (cuts t).card)).wf with
  | _ t ih =>
    by_cases zero : ∀ l, ¬changes t l
    · exact (PlanarCuts.constant zero i).symm.trans (PlanarCuts.constant zero j)
    push Not at zero
    obtain ⟨l,h⟩ := zero
    have ne := (sel l).1 h
    have act := (diag.moved l).mp ne
    let u := arcBit l (m l)
    have jumps (k) : changes u k ↔ k = l ∨ k = m l :=
      shore_jumps ne.symm (t := arcBit l (m l))
        (by intro r; unfold arcBit; split <;> simp [between] <;> omega) k
    have sub : cuts (t+u) ⊂ cuts t := by
      constructor
      · intro k hk
        have diff := (changes_add t u k).mp (Finset.mem_filter.mp hk).2
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        apply Classical.byContradiction
        intro x
        apply diff
        exact iff_of_false x (fun y => by
          rcases (jumps k).mp y with rfl|rfl
          · exact x h
          exact x ((sel l).2.mp h))
      intro bad
      have hl : l ∈ cuts t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      exact (changes_add t u l).mp (Finset.mem_filter.mp (bad hl)).2
        (iff_of_true h ((jumps l).mpr (.inl rfl)))
    have eq := ih (t+u) (Finset.card_lt_card sub) (sel.sum_masks (diag.arc act))
    have same : u i = u j := by
      by_cases yes : between l (m l) i
      · exact (ite_eq_left yes).trans (ite_eq_left ((agree _ act).mp yes)).symm
      exact (ite_eq_right yes).trans (ite_eq_right (mt (agree _ act).mpr yes)).symm
    simp only [Pi.add_apply,same,add_left_inj] at eq
    exact eq

variable [Finite W]

theorem Tied.arc (tie : Tied H p (z i) (z j)) (disk : PlanarCuts H z)
    (ok : Vertex.Proper H p) (path : Vertex.Route H p q)
    (nz : a ≠ 0) {m} (read : PlanarCuts.Reads H q a z m) (l) (act : Turn (q ∘ z) a l) :
    between l (m l) i ↔ between l (m l) j := by
  obtain ⟨r,s,h⟩ := (disk.exact_mask (Vertex.route_proper ok path) nz read).mp (read.1.arc act)
  have old := tie q path
  have new : (r ∘ z) i = (r ∘ z) j := tie r (path.trans (s.route nz))
  rw [h,paint_arc] at new
  have ne := (show ∀ x k : Ink, k ≠ 0 → x+k ≠ x by decide +kernel) (q (z j)) _ nz
  unfold interval at new
  simp only [Function.comp_apply,old] at new
  constructor
  · intro l1
    by_contra r1
    rw [ite_eq_left l1,ite_eq_right r1] at new
    exact ne new
  intro r1
  by_contra l1
  rw [ite_eq_right l1,ite_eq_left r1] at new
  exact ne new.symm

theorem Tied.noncrossing (ac : Tied H p (z b) (z d)) (cf : Tied H p (z c) (z f))
    (disk : PlanarCuts H z) (ok : Vertex.Proper H p) (bc : b < c) (cd : c < d) (df : d < f) :
    Tied H p (z b) (z c) := by
  intro q reach
  by_contra bad
  obtain ⟨a,nz,diff⟩ :=
    (show ∀ x y : Ink, x ≠ y → ∃ k : Ink, k ≠ 0 ∧ bit k x ≠ bit k y
      by decide +kernel) _ _ bad
  obtain ⟨m,read,_⟩ := disk.read (p := q) (a := a)
  have no (l) (act : Turn (q ∘ z) a l) : between l (m l) b ↔ between l (m l) c := by
    have h := ac.arc disk ok reach nz read l act
    have g := cf.arc disk ok reach nz read l act
    unfold between at *
    omega
  have flat : Flat H q a (bit a ∘ q) := fun _ _ _ e => e
  exact diff (span read.1 no _ (read.selects.mpr (disk.restrict flat)))

end
end FourColor.Augment.Local.Port.Dual.Prism
