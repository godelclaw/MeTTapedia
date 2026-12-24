import MettapediaFourColor.LocalPortRegionLastComponent

/-!
# Inserting an edge between two open circuits

The six positions in order are x, a, b, c, d, y. Initially x and y
are isolated. Replace ab and cd by ax, xy, yd and bc. This restores
degree two independently of the orders of the old circuits.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {K : SimpleGraph V}
  {Z L M : SimpleGraph V} {x y a b c d : V}
variable {w : Fin 6 ↪ V}

abbrev cut : SimpleGraph (Fin 6) := fromRel fun i j =>
  (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 4)

abbrev add : SimpleGraph (Fin 6) := fromRel fun i j =>
  (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 0)

def join (Z : SimpleGraph V) (w : Fin 6 ↪ V) := (Z \ cut.map w) ⊔ add.map w

structure Opening (K Z : SimpleGraph V) (w : Fin 6 ↪ V) : Prop where
  inside : Z ≤ K
  deg : ∀ i, Z.degree i = if i = w 0 ∨ i = w 5 then 0 else 2
  ab : Z.Adj (w 1) (w 2)
  cd : Z.Adj (w 3) (w 4)
  xa : K.Adj (w 0) (w 1)
  bc : K.Adj (w 2) (w 3)
  dy : K.Adj (w 4) (w 5)
  yx : K.Adj (w 5) (w 0)
  missing : ¬ Z.Adj (w 2) (w 3)

theorem Opening.cuts (o : Opening K Z w) : cut.map w ≤ Z := by
  intro i j h
  obtain ⟨k,l,⟨_,t⟩,rfl,rfl⟩ := (map_adj _ _ _ _).mp h
  rcases t with ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩))
  · exact o.ab
  · exact o.cd
  · exact o.ab.symm
  · exact o.cd.symm

omit [Fintype V] in
theorem added {L : SimpleGraph V} (xa : L.Adj (w 0) (w 1)) (bc : L.Adj (w 2) (w 3))
    (dy : L.Adj (w 4) (w 5)) (yx : L.Adj (w 5) (w 0)) : add.map w ≤ L := by
  intro i j h
  obtain ⟨k,l,⟨_,t⟩,rfl,rfl⟩ := (map_adj _ _ _ _).mp h
  rcases t with ((⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)|
    (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩))
  · exact xa
  · exact bc
  · exact dy
  · exact yx
  · exact xa.symm
  · exact bc.symm
  · exact dy.symm
  · exact yx.symm

theorem Opening.sub (o : Opening K Z w) : join Z w ≤ K :=
  sup_le (fun _ _ h => o.inside h.1) (added o.xa o.bc o.dy o.yx)

theorem Opening.off (o : Opening K Z w) : Disjoint (Z \ cut.map w) (add.map w) := by
  have none (i j) (p : i = w 0 ∨ i = w 5) (e : Z.Adj i j) : False := by
    have pos := (Z.degree_pos_iff_exists_adj i).mpr ⟨j,e⟩
    simp only [o.deg,p,↓reduceIte] at pos
    exact (Nat.lt_irrefl _ pos)
  have no := o.missing
  apply SimpleGraph.disjoint_left.mpr
  rintro i j ⟨e,_⟩ h
  obtain ⟨k,l,⟨_,t⟩,rfl,rfl⟩ := (map_adj _ _ _ _).mp h
  rcases t with ((⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)|
    (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩))
  · exact none _ _ (.inl rfl) e
  · exact no e
  · exact none _ _ (.inr rfl) e.symm
  · exact none _ _ (.inr rfl) e
  · exact none _ _ (.inl rfl) e.symm
  · exact no e.symm
  · exact none _ _ (.inr rfl) e
  · exact none _ _ (.inl rfl) e

private theorem degrees : ∀ j : Fin 6,
    ((if j = 0 ∨ j = 5 then 0 else 2) - cut.degree j) + add.degree j = 2 := by
  have count (T : SimpleGraph (Fin 6)) (j : Fin 6) [Fintype (T.neighborSet j)]
      [DecidablePred (T.Adj j)] :
      T.degree j = (Finset.univ.filter (T.Adj j)).card := by
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext k
    simp
  intro j
  rw [count cut j,count add j]
  revert j
  decide +kernel

private theorem mapped (w : Fin 6 ↪ V) (j : Fin 6) (T : SimpleGraph (Fin 6)) :
    (T.map w).degree (w j) = T.degree j := by
  have eq : (T.map w).neighborFinset (w j) = (T.neighborFinset j).image w := by
    ext v
    simp only [mem_neighborFinset,map_adj,Finset.mem_image,EmbeddingLike.apply_eq_iff_eq]
    exact ⟨fun ⟨_,l,e,h,b⟩ => ⟨l,h ▸ e,b⟩,fun ⟨l,e,h⟩ => ⟨j,l,e,rfl,h⟩⟩
  rw [← card_neighborFinset_eq_degree,eq,Finset.card_image_of_injective _ w.injective,
    card_neighborFinset_eq_degree]

def paths (Z : SimpleGraph V) (w : Fin 6 ↪ V) := Z \ cut.map w

theorem Opening.ends (o : Opening K Z w) (j : Fin 6)
    (h : j ≠ 0) (k : j ≠ 5) : (paths Z w).degree (w j) = 1 := by
  have le : (cut.map w).neighborFinset (w j) ⊆ Z.neighborFinset (w j) :=
    fun i m => (Z.mem_neighborFinset _ i).mpr (o.cuts (((cut.map w).mem_neighborFinset _ i).mp m))
  have one : cut.degree j = 1 := by
    have e : cut.neighborFinset j = Finset.univ.filter (cut.Adj j) := by
      ext v
      simp
    rw [← card_neighborFinset_eq_degree,e]
    revert h k
    clear le e
    revert j
    decide +kernel
  rw [← card_neighborFinset_eq_degree,paths,neighborFinset_sdiff,
    Finset.card_sdiff_of_subset le,card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree,mapped,one,o.deg]
  simp [h,k]

theorem Opening.leaves (o : Opening K Z w)
    (pair : (paths Z w).Reachable (w 2) (w 3)) (j : Fin 6)
    (a : j = 1 ∨ j = 4) : ¬ (paths Z w).Reachable (w 2) (w j) := by
  have cap (u : V) : (paths Z w).degree u ≤ 2 := by
    have sub : paths Z w ≤ Z := fun _ _ e => e.1
    apply ((paths Z w).degree_le_of_le sub).trans
    rw [o.deg]
    split <;> decide
  have unique := Cap.other_leaf (A := paths Z w)
    (fun i => (degree_instance_independent i _ _).trans_le (cap i)) (x := w 2)
    ((degree_instance_independent _ _ _).trans (o.ends 2 (by decide) (by decide)))
  have neq : w 3 ≠ w 2 := w.injective.ne (by decide)
  intro e
  have t : j ≠ 2 ∧ j ≠ 3 ∧ j ≠ 0 ∧ j ≠ 5 := by rcases a with rfl|rfl <;> decide
  have same := unique.unique (y₁ := w 3) (y₂ := w j) ⟨neq,
    (degree_instance_independent _ _ _).trans (o.ends 3 (by decide) (by decide)),pair⟩
    ⟨w.injective.ne t.1,(degree_instance_independent _ _ _).trans (o.ends j t.2.2.1 t.2.2.2),e⟩
  exact t.2.1 (w.injective same.symm)

theorem Opening.two (o : Opening K Z w) (i : V) : (join Z w).degree i = 2 := by
  have le : (cut.map w).neighborFinset i ⊆ Z.neighborFinset i :=
    fun j h => (Z.mem_neighborFinset i j).mpr (o.cuts (((cut.map w).mem_neighborFinset i j).mp h))
  rw [← card_neighborFinset_eq_degree,join,neighborFinset_sup_of_disjoint i o.off,
    Finset.card_disjUnion,neighborFinset_sdiff,Finset.card_sdiff_of_subset le,
    card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree,o.deg]
  by_cases r : ∃ j, w j = i
  · obtain ⟨j,rfl⟩ := r
    rw [mapped,mapped]
    simpa only [EmbeddingLike.apply_eq_iff_eq] using degrees j
  have zero (T : SimpleGraph (Fin 6)) : (T.map w).degree i = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    obtain ⟨j,e⟩ := ((T.map w).degree_pos_iff_exists_adj i).mp h
    obtain ⟨k,_,_,t,_⟩ := (map_adj _ _ _ _).mp e
    exact r ⟨k,t⟩
  have n : ¬(i = w 0 ∨ i = w 5) :=
    fun h => h.elim (fun t => r ⟨0,t.symm⟩) (fun t => r ⟨5,t.symm⟩)
  simp only [zero,n,↓reduceIte]

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice
