import MettapediaFourColor.AugmentStar
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Geometric supply when each strand has one subdivision

A free centre has three distinct mids with distinct outer tips. If none of
the three old mates has an exit to a free vertex outside the tips, the
ten vertices form a closed component. This argument uses neither an
embedding nor a bound on the number of ambient vertices.
-/
namespace FourColor.Augment
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] {G M : SimpleGraph V}
  [DecidableRel G.Adj] {q : V → F2}

structure Geometry (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  cubic : ∀ v, G.degree v = 3
  triangle : ∀ ⦃a b d⦄, G.Adj a b → G.Adj b d → ¬G.Adj d a
  square : ∀ ⦃a b d e⦄, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e a → a ≠ d → b = e
  conn : G.Connected
  large : 10 < Fintype.card V

def Short (G M : SimpleGraph V) :=
  ∀ x y, G.Adj x y → ¬ M.Adj x y → (Free M x ↔ ¬ Free M y)

lemma last_neighbor (g : Geometry G) {v a b : V} (ha : G.Adj v a)
    (hb : G.Adj v b) (ne : a ≠ b) :
    ∃ t, t ≠ a ∧ t ≠ b ∧ ∀ x, G.Adj v x ↔ x = a ∨ x = t ∨ x = b := by
  classical
  let d := ((G.neighborFinset v).erase a).erase b
  have card : d.card = 1 := by
    unfold d
    rw [Finset.card_erase_of_mem (by simp [hb,ne.symm]),
      Finset.card_erase_of_mem (by simp [ha]),card_neighborFinset_eq_degree,g.cubic]
  obtain ⟨t,eq⟩ := Finset.card_eq_one.mp card
  have f (x) : (x ≠ b ∧ x ≠ a ∧ G.Adj v x) ↔ x = t := by
    simpa [d] using (show x ∈ d ↔ x = t by simp [eq])
  obtain ⟨tb,ta,_⟩ := (f t).mpr rfl
  refine ⟨t,ta,tb,fun x => ?_⟩
  rw [← f]
  by_cases xa : x = a
  · simp [xa,ha]
  by_cases xb : x = b
  · simp [xb,hb]
  simp [xa,xb]

private theorem ten (g : Geometry G) (c : V) (x y a : Fin 3 → V)
    (near : ∀ u, G.Adj c u ↔ ∃ i, x i = u)
    (atX : ∀ i u, G.Adj (x i) u ↔ u = c ∨ u = a i ∨ u = y i)
    (atY : ∀ i u, G.Adj (y i) u → u = x i ∨ ∃ j, a j = u)
    (distinct : Function.Injective y) (apart : ∀ i j, y i ≠ x j) : False := by
  classical
  have other (i : Fin 3) : ∃ j k, j ≠ k ∧ ∀ l, l = i ∨ l = j ∨ l = k := by
    revert i
    decide +kernel
  have fill (i j : Fin 3) (ij : i ≠ j) : G.Adj (y i) (a j) := by
    have ban : ¬ G.Adj (y i) (a i) :=
      g.triangle ((atX i _).mpr (.inr (.inl rfl))).symm ((atX i _).mpr (.inr (.inr rfl)))
    obtain ⟨l,k,_,cases⟩ := other i
    have subset : G.neighborFinset (y i) ⊆ {x i,a l,a k} := by
      intro u h
      rcases atY i u (by simpa using h) with e|⟨t,rfl⟩
      · simp [e]
      rcases cases t with e|e|e
      · subst t; exact (ban (by simpa using h)).elim
      · simp [e]
      simp [e]
    have eq := Finset.eq_of_subset_of_card_le subset (by
      rw [card_neighborFinset_eq_degree,g.cubic]
      exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le (a l) ({a k} : Finset V)
        simp only [Finset.card_singleton] at this
        omega))
    rw [← mem_neighborFinset,eq]
    rcases cases j with e|e|e
    · exact (ij e.symm).elim
    · simp [e]
    simp [e]
  let S := insert c (Finset.univ.image x ∪ Finset.univ.image y ∪ Finset.univ.image a)
  have incl (i) : x i ∈ S ∧ y i ∈ S ∧ a i ∈ S := by simp [S]
  have step {u v} (h : G.Adj u v) (e : u ∈ S) : v ∈ S := by
    simp only [S,Finset.mem_insert,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at e
    rcases e with rfl|((⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,rfl⟩)
    · obtain ⟨j,rfl⟩ := (near v).mp h
      exact (incl j).1
    · rcases (atX i v).mp h with rfl|rfl|rfl
      · simp [S]
      · exact (incl i).2.2
      exact (incl i).2.1
    · rcases atY i v h with rfl|⟨j,rfl⟩
      · exact (incl i).1
      exact (incl j).2.2
    obtain ⟨j,k,ne,cases⟩ := other i
    have both : j ≠ i ∧ k ≠ i := by
      have aux : ∀ i j k : Fin 3, (∀ l, l = i ∨ l = j ∨ l = k) → j ≠ i ∧ k ≠ i := by decide +kernel
      exact aux i j k cases
    obtain ⟨t,_,tn,f⟩ := last_neighbor g ((atX i _).mpr (.inr (.inl rfl))).symm
      (fill j i both.1).symm (apart j i).symm
    have tk := (f (y k)).mp (fill k i both.2).symm
    have et := (tk.resolve_left (apart k i)).resolve_right (fun eq => ne (distinct eq.symm))
    rcases (f v).mp h with rfl|rfl|rfl
    · exact (incl i).1
    · rw [← et]; exact (incl k).2.1
    exact (incl j).2.1
  have all (v) : v ∈ S := by
    obtain ⟨p⟩ := g.conn.preconnected v c
    have carry {u w} (r : G.Walk u w) : w ∈ S → u ∈ S := by
      induction r with
      | nil => exact id
      | cons h _ ih => exact fun m => step h.symm (ih m)
    exact carry p (by simp [S])
  have small : S.card ≤ 10 := by
    unfold S
    apply (Finset.card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply (Finset.card_union_le _ _).trans
    have three : (Finset.univ : Finset (Fin 3)).card ≤ 3 := by simp
    exact Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_image_le.trans three)
        (Finset.card_image_le.trans three)))
      (Finset.card_image_le.trans three)
  rw [Finset.eq_univ_of_forall all,Finset.card_univ] at small
  exact g.large.not_ge small

omit [DecidableRel G.Adj] in
theorem three (s : State G M q) {u x y v : V} (hu : Free M u) (hv : Free M v)
    (ux : G.Adj u x) (xy : M.Adj x y) (yv : G.Adj y v)
    (uv : u ≠ v) (d : q x ≠ q y) : ∃ N r, State G N r ∧ rank N < rank M := by
  let l := fun i : Bool => if i then v else u
  let r := fun i : Bool => if i then y else x
  have lf : ∀ i, Free M (l i) := by rintro (_|_) <;> first | exact hu | exact hv
  have rm : ∀ i, M.Adj (r i) (r (!i)) := by rintro (_|_) <;> first | exact xy | exact xy.symm
  let b : Batch G M Bool := {
    l, r
    left := by intro i j; cases i <;> cases j <;> simp [l,uv,uv.symm]
    right := by intro i j; cases i <;> cases j <;> simp [r,xy.ne,xy.ne.symm]
    apart := fun i j eq => lf i _ (eq.symm ▸ rm j)
    edge := by rintro (_|_) <;> first | exact ux | exact yv.symm
    closed := by
      rintro i z (h|h)
      · exact (lf i z h).elim
      exact ⟨!i,.inr (s.unique (rm i) h)⟩
    first := ⟨false,.inl hu⟩ }
  refine ⟨_,_,b.repair s (fun _ => 0) (fun _ _ _ _ h => (h rfl).elim) ?_,b.strict s⟩
  rintro a z ⟨i,rfl|rfl⟩ h
  · exact (lf i z h).elim
  change M.Adj (r i) z at h
  rw [← s.unique (rm i) h]
  change q (r i) + 0 ≠ q (r (!i)) + 0
  cases i <;> simp [r,d,d.symm]

/-- At the specified centre every incident mid and its old mate has
two free neighbours. Nothing is assumed about more distant strands. -/
def Clear (G M : SimpleGraph V) (c : V) :=
  ∀ x y, G.Adj c x → M.Adj x y →
    (∀ a, G.Adj x a → a ≠ y → Free M a) ∧ (∀ b, G.Adj y b → b ≠ x → Free M b)

theorem star_of_clear (g : Geometry G) (s : State G M q) (c : V) (f : Free M c)
    (clear : Clear G M c) (hit : ¬∃ v, G.Adj c v ∧ Free M v) :
    Nonempty (Star G M c (Fin 3)) := by
  let label : Fin 3 ≃ G.neighborSet c :=
    Fintype.equivOfCardEq (by rw [card_neighborSet_eq_degree,g.cubic,Fintype.card_fin])
  let x := fun i => (label i).val
  have atX (i) : G.Adj c (x i) := (label i).property
  have near (u) : G.Adj c u ↔ ∃ i, x i = u := by
    constructor
    · intro h
      exact ⟨label.symm ⟨u,h⟩,by simp [x]⟩
    rintro ⟨i,rfl⟩
    exact atX i
  have xi : Function.Injective x := fun _ _ h => label.injective (Subtype.ext h)
  have ex (i) : ∃ y, M.Adj (x i) y := by
    by_contra! h
    exact hit ⟨_,atX i,h⟩
  choose y old using ex
  have yi : Function.Injective y := by
    intro i j eq
    exact xi (s.unique ((show y i = y j from eq) ▸ (old i).symm) (old j).symm)
  have apart (i j) : y i ≠ x j := fun e =>
    g.triangle (atX i) (s.sub (old i)) (e.symm ▸ (atX j).symm)
  have yc (i) : c ≠ y i := fun e => f _ (e.symm ▸ (old i).symm)
  choose a ac ay nb using fun i => last_neighbor g (atX i).symm (s.sub (old i)) (yc i)
  have ai : Function.Injective a := by
    intro i j eq
    apply xi
    exact g.square (atX i) ((nb i _).mpr (.inr (.inl rfl)))
      ((show a j = a i from eq.symm) ▸ ((nb j _).mpr (.inr (.inl rfl))).symm)
      (atX j).symm (ac i).symm
  have freeA (i) := (clear _ _ (atX i) (old i)).1 _ ((nb i _).mpr (.inr (.inl rfl))) (ay i)
  have freeB (i) := (clear _ _ (atX i) (old i)).2
  have escape : ∃ i z, G.Adj (y i) z ∧ Free M z ∧ ∀ j, z ≠ a j := by
    by_contra h
    apply ten g c x y a near nb _ yi apart
    intro i z e
    by_cases b : z = x i
    · exact .inl b
    right
    by_contra z0
    exact h ⟨i,z,e,freeB i z e b,fun j eq => z0 ⟨j,eq.symm⟩⟩
  let star : Star G M c (Fin 3) := ⟨x,a,y,f,xi,ai,near,nb,freeA,ac,old,apart,escape⟩
  exact ⟨star⟩

theorem supply (g : Geometry G) (s : State G M q) (c : V) (f : Free M c)
    (clear : Clear G M c) :
    ∃ N r, State G N r ∧ rank N < rank M := by
  by_cases hit : ∃ v, G.Adj c v ∧ Free M v
  · obtain ⟨v,e,h⟩ := hit
    obtain ⟨N,m,t⟩ := adjacent s f h e
    exact ⟨N,q,t,descent m.keep m.gain⟩
  obtain ⟨star⟩ := star_of_clear g s c f clear hit
  let x := star.mid
  let y := star.mate
  have atX (i) := (star.atHub (x i)).mpr ⟨i,rfl⟩
  have old := star.old
  have freeB (i) := (clear _ _ (atX i) (old i)).2
  by_cases all : ∀ i, q (x i) = q (y i)
  · exact star.reduce s all
  push Not at all
  obtain ⟨i,d⟩ := all
  have next : ∃ z, G.Adj (y i) z ∧ z ≠ x i := by
    by_contra! h
    have sub : G.neighborFinset (y i) ⊆ {x i} :=
      fun z hz => Finset.mem_singleton.mpr (h z (by simpa using hz))
    have impossible := Finset.card_le_card sub
    rw [card_neighborFinset_eq_degree,g.cubic,Finset.card_singleton] at impossible
    omega
  obtain ⟨z,e,h⟩ := next
  exact three s f (freeB i z e h) (atX i) (old i) e
    (fun eq => g.triangle (atX i) (s.sub (old i)) (eq.symm ▸ e)) d

theorem short_supply (g : Geometry G) (s : State G M q) (c : V) (f : Free M c)
    (short : Short G M) : ∃ N r, State G N r ∧ rank N < rank M := by
  apply supply g s c f
  intro x y _ m
  constructor
  · intro a h ne
    exact (short a x h.symm (fun e => ne (s.unique e.symm m))).mpr (fun k => k _ m)
  intro b h ne
  exact (short b y h.symm (fun e => ne (s.unique e.symm m.symm))).mpr (fun k => k _ m.symm)

end
end FourColor.Augment
