import Mettapedia.Combinatorics.WitnessRigidity.ProfileStar

/-!
# Colour rotations and marked connectivity

The marks determine connected components. Rotating a component
preserves the configuration constraints. If the two ends of a
prospective edge are in different components, at most one third
of the configurations have equal colours there.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Profile.Tree
open DynamicCover Finset
open scoped Classical

variable {R : Type*} {n : ℕ} (T : Tree R n)

def Reach (z : World R) (u x : Root R) :=
  ∃ l, Reduced l ∧ Marked z (T.edges x l) ∧ follow T.hop x l = u

theorem reach_self (z : World R) (x : Root R) : T.Reach z x x :=
  ⟨[], .nil, by simp [edges, Marked], rfl⟩

theorem reach_step {z : World R} {u x : Root R} {i : Colour}
    (edge : z.2 (T.link x i) = true) (h : T.Reach z u x) : T.Reach z u (T.hop i x) := by
  obtain ⟨l, r, m, e⟩ := h
  by_cases a : Starts i l
  · cases l with
    | nil => exact False.elim a
    | cons j l =>
      change i = j at a
      subst j
      exact ⟨l, (reduced_cons.mp r).2, fun b hb => m b (by simp [edges, hb]), e⟩
  refine ⟨i :: l, reduced_cons.mpr ⟨a, r⟩, ?_, ?_⟩
  · simpa only [Marked, edges, link_hop, T.hop_inv i x, List.forall_mem_cons, edge, true_and] using m
  · rwa [follow, hop_inv]

theorem reach_iff {z : World R} {b : Edge R} (u : Root R) (h : z.2 b = true) :
    T.Reach z u (T.base b false) ↔ T.Reach z u (T.base b true) := by
  have move (a : Bool) (p : T.Reach z u (T.base b a)) : T.Reach z u (T.base b (!a)) := by
    rw [← T.hop_base]
    exact T.reach_step (by rw [link_base]; exact h) p
  exact ⟨move false, move true⟩

theorem reach_congr {z w : World R} (e : z.2 = w.2) (u x : Root R) :
    T.Reach z u x ↔ T.Reach w u x := by simp only [Reach, Marked, e]

noncomputable def spin (u : Root R) (a : Colour) (z : World R) : World R :=
  (fun x => if T.Reach z u x then z.1 x + a else z.1 x, z.2)

theorem spin_legal {s : Finset (Edge R)} {z : World R} (h : T.Legal s z)
    (u : Root R) (a : Colour) : T.Legal s (T.spin u a z) := by
  intro b g
  obtain ⟨hb, eq⟩ := h b g
  refine ⟨hb, ?_⟩
  unfold Mono at eq ⊢
  simp only [spin, T.reach_iff u (show z.2 b = true from g), eq]

variable [Fintype R]

theorem unconnected (s : Finset (Edge R)) (b : Edge R) :
    3 * hits (fun z => (T.Legal s z ∧ T.Mono z b) ∧
      ¬ T.Reach z (T.base b false) (T.base b true)) ≤ T.Z s := by
  let x := T.base b false
  let y := T.base b true
  suffices Fintype.card Colour * hits (fun z => (T.Legal s z ∧ T.Mono z b) ∧
      ¬ T.Reach z x y) ≤ T.Z s by simpa [x, y] using this
  apply hits_copies (T.spin x)
  · exact fun a z h => T.spin_legal h.1.1 _ _
  · rintro a d z w ⟨⟨_, hz⟩, nz⟩ ⟨⟨_, hw⟩, nw⟩ e
    have marks : z.2 = w.2 := by simpa [spin] using congrArg Prod.snd e
    have c := congrFun (congrArg Prod.fst e)
    have col : z.1 y = w.1 y := by simpa only [spin, ite_eq_right nz, ite_eq_right nw] using c y
    have orig := (show z.1 x = z.1 y from hz).trans (col.trans (show w.1 y = w.1 x from hw.symm))
    have same : a = d := by simpa only [spin, reach_self, ↓reduceIte, orig, add_right_inj] using c x
    refine ⟨same, Prod.ext (funext fun j => ?_) marks⟩
    have h := c j
    simp only [spin, same, T.reach_congr marks] at h
    split_ifs at h <;> simpa using h

end Mettapedia.Combinatorics.WitnessRigidity.Profile.Tree
