import MettapediaFourColor.LocalLadderCheckerboard

/-! # Optimality by packing disjoint odd cycles

Pair slots 0 and 1, 2 and 3, and so on. The first inner rung connects
each pair via a path of length three. The two sockets coincide at
the ends of the rail and otherwise have a common tie. Closing across
the rail therefore gives a pentagon or a heptagon. The block label
below witnesses disjointness, even at the two folds. -/
namespace FourColor.Augment.Local.Ladder.Best
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

abbrev Block := Bool × Bool × ℕ

def northOrSouth (t : Row k) : Bool := decide (k+6 < t.val)

def block : V k → Block
  | .inl (t,j) =>
    let b := northOrSouth t
    let a := localAt b j
    (b,splitAt a,(foldAt a).val/2)
  | .inr (.inl (b,q,x)) => (b,q,(x.val+1)/2)
  | .inr (.inr (b,q,y)) => (b,q,(y.val+1)/2)

def one (k : ℕ) : Row k := ⟨1,by unfold h; omega⟩
def two (k : ℕ) : Row k := ⟨2,by unfold h; omega⟩

theorem side (b : Bool) (t : Row k) (a : t.val ≤ 2) :
    northOrSouth (index b t) = b := by
  cases b <;> simp [northOrSouth,index,h] <;> omega

theorem end_side (b : Bool) : northOrSouth (endAt k b) = b := by
  cases b <;> simp [northOrSouth,endAt,h] ; omega

@[simp] theorem foot_block (b q : Bool) (i : J k) :
    block (foot b q i) = (b,q,i.val/2) := by
  simp [foot,bar,block,end_side]

@[simp] theorem inner_block (b q : Bool) (i : J k) :
    block (line b (one k) (col b q i)) = (b,q,i.val/2) := by
  simp [line,bar,block,side b (one k) (by exact Nat.le_succ 1)]

@[simp] theorem socket_block (b q : Bool) (i : J k) :
    block (post b q (socket i)) = (b,q,i.val/2) := by
  have := wide k
  have := even k
  simp only [block,post,socket,Prod.mk.injEq,true_and]
  omega

theorem adjacent_slots (b q : Bool) {i j : J k} (a : i.val % 2 = 0)
    (e : i.val + 1 = j.val) :
    mate 1 (col b q i) = col b q j := by
  have d : mate 1 (ray q i) = ray q j := by
    apply Fin.ext
    cases q <;> simp only [mate,east,ray,next,prev] <;> split_ifs <;> simp only <;> omega
  cases b <;> simp [col,localAt,mate_flip,d]

theorem inner_edge (b q : Bool) (i : J k) :
    (graph k).Adj (foot b q i) (line b (one k) (col b q i)) := by
  simpa only [line,index_end,foot] using
    edge_line b (t := endAt k false) (u := one k) rfl (col b q i)

theorem odd_cycle (r : V k → F2) (b q : Bool) (i : J k) (a : i.val % 2 = 0) :
    ∃ e ∈ edges (graph k) r, Sym2.map block e = Sym2.map block (spoke b q i) := by
  have width := wide k
  have par := even k
  let j : J k := ⟨i.val+1,by omega⟩
  have eq : j.val/2 = i.val/2 := by simp only [j]; omega
  let c : Block := (b,q,i.val/2)
  by_contra! no
  have diff {u v : V k} (e : (graph k).Adj u v) (l : block u = c) (d : block v = c) :
      r u ≠ r v := by
    intro sameSign
    exact no s(u,v) (mem.mpr ⟨e,sameSign⟩) (by simp [spoke,l,d,c])
  have link (w : J k) (s : w.val/2 = i.val/2) :
      r (post b q (socket w)) = r (line b (one k) (col b q w)) := by
    have d := diff (show (graph k).Adj (post b q (socket w)) (foot b q w) from
      ⟨_,attach b q w⟩) (by simp [c,s]) (by simp [c,s])
    have f := diff (inner_edge b q w) (by simp [c,s]) (by simp [c,s])
    exact (show ∀ x y z : F2, x ≠ y → y ≠ z → x = z by decide +kernel) _ _ _ d f
  have rungEdge := rung_line b (one k) (col b q i)
  rw [show mate (one k).val (col b q i) = col b q j from adjacent_slots b q a rfl] at rungEdge
  have d := diff rungEdge (by simp [c]) (by simp [c,eq])
  rw [← link i rfl,← link j eq] at d
  by_cases samePost : socket i = socket j
  · exact d (by rw [samePost])
  have s : (socket i).val ≠ (socket j).val := fun e => samePost (Fin.ext e)
  simp only [socket,j] at s
  let y : Y k := ⟨i.val-1,by omega⟩
  have yl : lo y = socket i := Fin.ext (by simp only [lo,y,socket]; omega)
  have yr : hi y = socket j := Fin.ext (by simp only [hi,y,socket,j]; omega)
  have tag : block (tie b q y) = c := by simp only [tie,block,c,y]; congr 2; omega
  have l := near_lo b q y
  have u := near_hi b q y
  rw [yl] at l
  rw [yr] at u
  exact d ((show ∀ x y z : F2, x ≠ y → x ≠ z → y = z by decide +kernel) _ _ _
    (diff l tag (by simp [c])) (diff u tag (by simp [c,eq])))

theorem peak (k : ℕ) : Peak (graph k) signs := by
  intro r
  have inj : Set.InjOn (Sym2.map (block (k := k))) (edges (graph k) signs : Set (Sym2 (V k))) := by
    rintro ⟨v,w⟩ p ⟨x,y⟩ t h
    obtain ⟨b,q,i,a,f⟩ := mandatory (mem.mp p)
    obtain ⟨d,l,j,e,g⟩ := mandatory (mem.mp t)
    change Sym2.map block s(v,w) = Sym2.map block s(x,y) at h
    change s(v,w) = s(x,y)
    rw [f,g] at h ⊢
    obtain ⟨rfl,rfl,z⟩ : b = d ∧ q = l ∧ i.val / 2 = j.val / 2 := by
      simpa [spoke] using h
    rw [show i = j from Fin.ext (by omega)]
  have sub : (edges (graph k) signs).image (Sym2.map block) ⊆
      (edges (graph k) r).image (Sym2.map block) := by
    intro _ w
    obtain ⟨⟨v,t⟩,s,rfl⟩ := Finset.mem_image.mp w
    obtain ⟨b,q,i,a,f⟩ := mandatory (mem.mp s)
    change Sym2.map block s(v,t) ∈ (edges (graph k) r).image (Sym2.map block)
    rw [f]
    exact Finset.mem_image.mpr (odd_cycle r b q i a)
  exact (Finset.card_image_of_injOn inj).symm.le.trans
    ((Finset.card_le_card sub).trans Finset.card_image_le)

end
end FourColor.Augment.Local.Ladder.Best
