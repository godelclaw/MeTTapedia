import Mettapedia.Combinatorics.WitnessRigidity.ProfileMarks

/-!
# The cost of marking two incident edges

For each configuration with two given spokes marked, make five copies.
Four independently retain or clear the two marks. The fifth clears
the entire star and changes the centre to one of the other colours,
encoding the old third mark. The first neighbour still carries the
original colour. This injection preserves any prescribed marks off
the star.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Profile.Tree
open DynamicCover Finset
open scoped Classical

variable {R : Type*} {n : ℕ} (T : Tree R n)
variable (x : Root R) (i j : Colour)

abbrev Tag := Option (Bool × Bool)

theorem third (i j : Colour) (ne : i ≠ j) :
    -i-j ≠ i ∧ -i-j ≠ j ∧ ∀ k : Colour, k = i ∨ k = j ∨ k = -i-j := by decide +revert

noncomputable def copyMark (u : Tag) (z : World R) (b : Edge R) : Bool :=
  if b = T.link x b.2 then
    match u with
    | none => false
    | some t => if b.2 = i then t.1 else if b.2 = j then t.2 else z.2 b
  else z.2 b

noncomputable def copy (u : Tag) (z : World R) : World R :=
  (fun y => if y = x then
              match u with
              | none => shade (z.1 x) (z.2 (T.link x (-i-j)))
              | some _ => z.1 x
            else z.1 y, T.copyMark x i j u z)

theorem off_star {b : Edge R} (ne : b ≠ T.link x b.2) (u : Tag) (z : World R) :
    (T.copy x i j u z).2 b = z.2 b := by simp [copy, copyMark, ne]

theorem off_centre {y : Root R} (ne : y ≠ x) (u : Tag) (z : World R) :
    (T.copy x i j u z).1 y = z.1 y := by simp [copy, ne]

theorem stays {s : Finset (Edge R)} {z : World R} (h : T.Legal s z)
    (hi : z.2 (T.link x i) = true) (hj : z.2 (T.link x j) = true) (u : Tag) :
    T.Legal s (T.copy x i j u z) := by
  intro b yes
  by_cases e : b = T.link x b.2
  · have e' : b.2 = i → b = T.link x i := fun a => e.trans (by rw [a])
    have e'' : b.2 = j → b = T.link x j := fun a => e.trans (by rw [a])
    cases u with
    | none => exact False.elim (by simp only [copy, copyMark, ite_eq_left e] at yes; contradiction)
    | some t =>
      have old : z.2 b = true := by
        by_cases a : b.2 = i
        · rw [e' a]; exact hi
        by_cases d : b.2 = j
        · rw [e'' d]; exact hj
        simpa only [copy, copyMark, ite_eq_left e, ite_eq_right a, ite_eq_right d] using yes
      have colors : (T.copy x i j (some t) z).1 = z.1 := by
        funext y
        by_cases a : y = x <;> simp [copy, a]
      exact ⟨(h b old).1, by rw [Mono, colors]; exact (h b old).2⟩
  have far (a : Bool) : T.base b a ≠ x := by
    intro eq
    exact e (by rw [← eq, link_base])
  rw [T.off_star x i j e] at yes
  exact ⟨(h b yes).1, by
    rw [Mono, T.off_centre x i j (far false), T.off_centre x i j (far true)]
    exact (h b yes).2⟩

theorem recover (ne : i ≠ j) {s : Finset (Edge R)}
    (u v : Tag) (z w : World R) (hz : T.Legal s z) (hw : T.Legal s w)
    (zi : z.2 (T.link x i) = true) (zj : z.2 (T.link x j) = true)
    (wi : w.2 (T.link x i) = true) (wj : w.2 (T.link x j) = true)
    (eq : T.copy x i j u z = T.copy x i j v w) : u = v ∧ z = w := by
  have col := congrFun (congrArg Prod.fst eq)
  have old : z.1 x = w.1 x := by
    have e := col (T.hop i x)
    rw [T.off_centre x i j (T.hop_ne i x), T.off_centre x i j (T.hop_ne i x)] at e
    rw [T.mono_link.mp (hz _ zi).2, T.mono_link.mp (hw _ wi).2, e]
  have colors : z.1 = w.1 := by
    funext y
    by_cases h : y = x
    · exact h ▸ old
    have e := col y
    rwa [T.off_centre x i j h, T.off_centre x i j h] at e
  have centre := col x
  have marks := congrFun (congrArg Prod.snd eq)
  obtain ⟨ki, kj, cover⟩ := third i j ne
  have aux : u = v ∧ z.2 (T.link x (-i-j)) = w.2 (T.link x (-i-j)) := by
    cases u <;> cases v
    · simp [copy, old] at centre
      exact ⟨rfl, shade_inj _ centre⟩
    · simp [copy, old] at centre
      exact False.elim ((shade_range _ _).mpr ⟨_, rfl⟩ centre)
    · simp [copy, old] at centre
      exact False.elim ((shade_range _ _).mpr ⟨_, rfl⟩ centre.symm)
    · refine ⟨congrArg some (Prod.ext ?_ ?_), ?_⟩
      · simpa [copy, copyMark, link] using marks (T.link x i)
      · simpa [copy, copyMark, link, Ne.symm ne] using marks (T.link x j)
      · simpa [copy, copyMark, link, ki, kj] using marks (T.link x (-i-j))
  refine ⟨aux.1, Prod.ext colors (funext fun b => ?_)⟩
  by_cases on : b = T.link x b.2
  · rw [on]
    rcases cover b.2 with a | a | a
    · rw [a, zi, wi]
    · rw [a, zj, wj]
    · rw [a, aux.2]
  · have e := marks b
    rwa [T.off_star x i j on, T.off_star x i j on] at e

def Marked (z : World R) (l : List (Edge R)) : Prop := ∀ b ∈ l, z.2 b = true

variable [Fintype R]

theorem star_bound (ne : i ≠ j) (s : Finset (Edge R)) (l : List (Edge R))
    (far : ∀ b ∈ l, b ≠ T.link x b.2) :
    5 * hits (fun z => T.Legal s z ∧ Marked z (T.link x i :: T.link x j :: l)) ≤
      hits (fun z => T.Legal s z ∧ Marked z l) := by
  have count : Fintype.card Tag = 5 := by simp [Tag]
  rw [← count]
  apply hits_copies (T.copy x i j)
  · rintro u z ⟨h, p⟩
    refine ⟨T.stays x i j h (p _ (by simp)) (p _ (by simp)) u, fun b hb => ?_⟩
    rw [T.off_star x i j (far b hb)]
    exact p b (by simp [hb])
  · rintro u v z w ⟨hz, p⟩ ⟨hw, q⟩
    exact T.recover x i j ne u v z w hz hw (p _ (by simp)) (p _ (by simp))
      (q _ (by simp)) (q _ (by simp))

end Mettapedia.Combinatorics.WitnessRigidity.Profile.Tree
