import MettapediaFourColor.LocalBridge

/-!
# Where two downhill choices disagree

If improving turns lead to different components, each opposite pair of
choices must be joined by a monochromatic edge. The absence of squares
forces one side to consist of a single vertex. Deleting its two
monochromatic edges leaves a matching.
-/

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V} {p : V → F2} {x y : V}

theorem freeze {c : V} (hot : Hot G p c)
    (cold : ∀ i, i ≠ c → Hot G p i → ¬Hot G (turn p c) i)
    (one : ∃ t, (req G p).Adj c t ∧ ¬Hot G (turn p t) c) :
    ∃ (P : SimpleGraph V) (E : Finset (Sym2 V)),
      PairingChange G P ∧ E.card ≤ 2 ∧ Exceptions P E G p := by
  obtain ⟨t,e,ct⟩ := one
  obtain ⟨a,b,ha,hb,n⟩ := hot
  have other : ∃ z, (req G p).Adj c z ∧ z ≠ t := by
    by_cases h : a = t
    · exact ⟨b,hb,h ▸ n.symm⟩
    exact ⟨a,ha,h⟩
  obtain ⟨z,hz,nz⟩ := other
  have keep {r i j : V} (l : (req G p).Adj i j) (u : i ≠ r) (v : j ≠ r) :
      (req G (turn p r)).Adj i j := ⟨l.1,by rw [turn_off p u,turn_off p v,l.2]⟩
  have two {j : V} (l : (req G p).Adj c j) : j = t ∨ j = z := by
    by_cases h : j = t
    · exact .inl h
    exact .inr (Classical.byContradiction fun d =>
      ct ⟨j,z,keep l e.ne h,keep hz e.ne nz,d⟩)
  let P : SimpleGraph V := {
    Adj := fun i j => (req G p).Adj i j ∧ i ≠ c ∧ j ≠ c
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  let E := ({s(c,t),s(c,z)} : Finset (Sym2 V))
  refine ⟨P,E,⟨fun _ _ k => k.1.1,?_⟩,?_,?_⟩
  · intro i j k l r
    by_contra ne
    exact cold i l.2.1 ⟨j,k,l.1,r.1,ne⟩
      ⟨j,k,keep l.1 l.2.1 l.2.2,keep r.1 r.2.1 r.2.2,ne⟩
  · exact (Finset.card_insert_le _ _).trans (by simp)
  have covers {j : V} (l : (req G p).Adj c j) : s(c,j) ∈ E := by
    rcases two l with rfl|rfl <;> simp [E]
  intro i j l
  by_cases hi : i = c
  · subst i
    exact .inr (covers l)
  by_cases hj : j = c
  · subst j
    exact .inr (by rw [Sym2.eq_swap]; exact covers l.symm)
  exact .inl ⟨l,hi,hj⟩

variable [Fintype V] [DecidableRel G.Adj]

theorem alternative (g : Geometry G) (p : V → F2) (x : V) :
    Hot G p x ∨ Hot G (turn p x) x := by
  obtain ⟨a,b,c,ab,ac,bc,e⟩ := Finset.card_eq_three.mp
    ((G.card_neighborFinset_eq_degree x).trans (g.cubic x))
  have side (y : V) (m : y ∈ G.neighborFinset x) :
      (req G p).Adj x y ∨ (req G (turn p x)).Adj x y := by
    have h := (G.mem_neighborFinset _ _).mp m
    by_cases t : p x = p y
    · exact .inl ⟨h,t⟩
    have bits : ∀ r s : F2, r ≠ s → r + 1 = s := by decide +kernel
    exact .inr ⟨h,by rw [turn_off p h.ne.symm]; simp [turn,bits _ _ t]⟩
  rcases side a (by simp [e]) with i|i <;> rcases side b (by simp [e]) with j|j
  · exact .inl ⟨a,b,i,j,ab⟩
  · exact (side c (by simp [e])).imp (fun l => ⟨a,c,i,l,ac⟩) (fun l => ⟨b,c,j,l,bc⟩)
  · exact (side c (by simp [e])).imp (fun l => ⟨b,c,j,l,bc⟩) (fun l => ⟨a,c,i,l,ac⟩)
  · exact .inr ⟨a,b,i,j,ab⟩

theorem saddle (g : Geometry G) (side : V → Prop)
    (red : Hot G p x) (sx : side x) (blue : Hot G p y) (sy : ¬side y)
    (crossing : ∀ i j, Hot G p i → Hot G p j → ¬(side i ↔ side j) →
      ¬Hot G (turn p i) j) :
    ∃ (P : SimpleGraph V) (E : Finset (Sym2 V)),
      PairingChange G P ∧ E.card ≤ 2 ∧ Exceptions P E G p := by
  have adj {i j} (u : Hot G p i) (v : Hot G p j) (n : ¬(side i ↔ side j)) :
      (req G p).Adj i j := by
    have ne : j ≠ i := by rintro rfl; exact n Iff.rfl
    by_contra no
    exact crossing i j u v n (untouched v ne no)
  have xy : ¬ (side x ↔ side y) := fun h => sy (h.mp sx)
  have yx : ¬ (side y ↔ side x) := fun h => xy h.symm
  have e := adj red blue xy
  by_cases first : ∀ i, i ≠ x → Hot G p i → ¬side i
  · refine freeze red (fun i n h => crossing x i red h fun k => first i n h (k.mp sx))
      ⟨y,e,crossing y x blue red yx⟩
  push Not at first
  obtain ⟨z,nz,hz,sz⟩ := first
  refine freeze blue ?_ ⟨x,e.symm,crossing x y red blue xy⟩
  intro i ni hi
  apply crossing y i blue hi
  intro same
  have si : ¬side i := fun t => sy (same.mpr t)
  have iz := adj hi hz fun k => si (k.mpr sz)
  have zy := adj hz blue fun k => sy (k.mp sz)
  have xi := adj red hi fun k => si (k.mp sx)
  exact ni (g.square xi.1 iz.1 zy.1 e.1.symm nz.symm)

end
end FourColor.Augment.Local
