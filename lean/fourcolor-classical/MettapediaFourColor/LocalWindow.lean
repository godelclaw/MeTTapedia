import MettapediaFourColor.LocalShield

/-! # The spatial footprint of a section -/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G M N : SimpleGraph V} {p q r : V → F2}
  {S T : Finset V} {w k : ℕ} {c : V}

def Window (G M N : SimpleGraph V) (w : ℕ) (S : Finset V) (a : Actual G) :=
  ∀ c k, NearSection G S c k → ∀ i j, Change (join M N S) a.val.1 i j →
    G.dist c i ≤ k + 2*w + 2

omit [Fintype V] in
theorem window_same {a : Actual G} (e : join M N S = a.val.1) : Window G M N w S a := by
  intro _ _ _ i j h
  rw [e] at h
  exact (h.elim (fun f => f.2 f.1) (fun f => f.2 f.1)).elim

variable [DecidableRel G.Adj]

theorem Sealed.bound (g : Geometry G) (d : Sealed G N S) (t : State G N q)
    (peak : Peak G p) (seam : Seam G w S) (l : Cool G (splice S q p) r)
    (e : NearSection G S c k) {i j : V} (u : (req G r).Adj i j)
    (h : ¬ (join (req G p) N S).Adj i j) :
    G.dist c i ≤ k + 2*w + 1 := by
  have b := d.localized g t peak seam l e
  by_cases a : r i = splice S q p i
  · by_cases z : r j = splice S q p j
    · have eq := u.2
      rw [a,z] at eq
      by_cases x : i ∈ S <;> by_cases y : j ∈ S
      · exact (h (.inr ⟨forced t ⟨u.1,by simpa [splice,x,y] using eq⟩,x,y⟩)).elim
      · have := next_dist g (e i j u.1 x y) u.1.symm
        omega
      · have := e j i u.1.symm y x
        omega
      exact (h (.inl ⟨⟨u.1,by simpa [splice,x,y] using eq⟩,x,y⟩)).elim
    exact next_dist g (b j z) u.1.symm
  exact (b i a).trans (Nat.le_succ _)

theorem Sealed.stage (g : Geometry G) (d : Sealed G N S) (t : State G N q)
    (f : ∀ i, ¬ Free N i) (peak : Peak G p) (seam : Seam G w S) :
    ∃ a : Actual G, Stage (req G p) N w S a ∧ Window G (req G p) N w S a := by
  have s := base (peak.stable g)
  obtain ⟨E,k,c⟩ := seam.exceptions s t
  let J := join (req G p) N S
  have n : Full G N := ⟨⟨t.sub,t.unique⟩,fun i => not_forall_not.mp (f i)⟩
  have m : PairingChange G J := joined (peak.stable g) n.toPairingChange S
  obtain ⟨z,l⟩ := settle g (splice S q p)
  obtain ⟨F,u,a⟩ := cool_hold g m c l
  obtain ⟨i,j,h⟩ := pad_estimates m a
  obtain ⟨b,v⟩ := seam.rank_bounds (peak.stable g) n
  change pending (req G p) S ≤ rank J at b
  change rank J ≤ _ at v
  refine ⟨now (pad_state z.property m),⟨i.more (by omega),?_,?_⟩,?_⟩
  · exact j.trans (by omega)
  · exact b.trans (h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (u.trans k)) _))
  intro center radius near x y h
  have step {i j : V} (a : (req G z.val).Adj i j) (b : ¬J.Adj i j) :=
    d.bound g t peak seam l near a b
  change Change J (pad (req G z.val) J) x y at h
  rcases h with ⟨e,miss⟩|⟨e|e,old⟩
  · have rej : Reject (req G z.val) x y :=
      Classical.byContradiction fun h => miss (.inr ⟨e,h⟩)
    rcases rej with ⟨u,r,k⟩|⟨u,r,k⟩
    · exact (step r (fun w => k (m.unique w e))).trans (Nat.le_succ _)
    · exact next_dist g (step r (fun w => k (m.unique w e.symm))) (m.sub e).symm
  · exact (step e old).trans (Nat.le_succ _)
  exact (old e.1).elim

theorem joined_radius (g : Geometry G) (m : PairingChange G M) (n : PairingChange G N)
    (st : S ⊆ T) (small : ∀ x ∈ T \ S, G.dist c x ≤ k) :
    ∀ x y, Change (join M N S) (join M N T) x y → G.dist c x ≤ k + 1 := by
  have hit {i j : V} (e : G.Adj i j)
      (z : (i ∈ T ∧ i ∉ S) ∨ (j ∈ T ∧ j ∉ S)) : G.dist c i ≤ k + 1 :=
    z.elim (fun h => (small _ (Finset.mem_sdiff.mpr h)).trans (Nat.le_succ _))
      fun h => next_dist g (small _ (Finset.mem_sdiff.mpr h)) e.symm
  rintro i j (⟨a|a,h⟩|⟨a|a,h⟩)
  · apply hit (m.sub a.1)
    by_cases v : i ∈ T
    · exact .inl ⟨v,a.2.1⟩
    exact .inr ⟨Classical.byContradiction fun u => h (.inl ⟨a.1,v,u⟩),a.2.2⟩
  · exact (h (.inr ⟨a.1,st a.2.1,st a.2.2⟩)).elim
  · exact (h (.inl ⟨a.1,fun v => a.2.1 (st v),fun u => a.2.2 (st u)⟩)).elim
  apply hit (n.sub a.1)
  by_cases v : i ∈ S
  · exact .inr ⟨a.2.2,fun u => h (.inr ⟨a.1,v,u⟩)⟩
  exact .inl ⟨a.2.1,v⟩

end
end FourColor.Augment.Local
