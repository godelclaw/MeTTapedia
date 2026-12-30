import MettapediaFourColor.HexTurnFork

/-!
# Recognition from degrees and common neighbours
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V} {D : V → Prop}
  {x y z a b c i j k : V}

/-- Every edge at x has exactly two common neighbours of its ends. -/
def Link (G : SimpleGraph V) (x : V) :=
  ∀ ⦃y⦄, G.Adj x y → ∃ z k, z ≠ k ∧
    ∀ w, G.Adj x w ∧ G.Adj y w ↔ w = z ∨ w = k

/-- Each marked vertex has two marked neighbours and they are adjacent. -/
def Triples (G : SimpleGraph V) (D : V → Prop) :=
  ∀ x, D x → ∃ y z, G.Adj y z ∧ ∀ w, G.Adj x w ∧ D w ↔ w = y ∨ w = z

def Other (G : SimpleGraph V) (x y z k : V) :=
  k ≠ z ∧ G.Adj x k ∧ G.Adj y k ∧ ∀ w, G.Adj x w → G.Adj y w → w = z ∨ w = k

theorem Other.rev (h : Other G x y z k) : Other G y x z k :=
  ⟨h.1,h.2.2.1,h.2.1,fun u p q => h.2.2.2 u q p⟩

theorem Link.opposite (h : Link G x) (xy : G.Adj x y) (xz : G.Adj x z)
    (yz : G.Adj y z) : ∃ k, Other G x y z k := by
  obtain ⟨i,j,d,s⟩ := h xy
  rcases (s z).mp ⟨xz,yz⟩ with rfl|rfl
  · obtain ⟨p,q⟩ := (s j).mpr (.inr rfl)
    exact ⟨j,d.symm,p,q,fun u t v => (s u).mp ⟨t,v⟩⟩
  obtain ⟨p,q⟩ := (s i).mpr (.inl rfl)
  exact ⟨i,d,p,q,fun u t v => ((s u).mp ⟨t,v⟩).symm⟩

theorem Link.two (h : Link G x) (xy : G.Adj x y) (xa : G.Adj x a)
    (ya : G.Adj y a) (xb : G.Adj x b) (yb : G.Adj y b) (ab : a ≠ b)
    (xc : G.Adj x c) (yc : G.Adj y c) : c = a ∨ c = b := by
  obtain ⟨u,v,_,f⟩ := h xy
  have := (f a).mp ⟨xa,ya⟩
  have := (f b).mp ⟨xb,yb⟩
  have := (f c).mp ⟨xc,yc⟩
  grind

theorem Triples.two (h : Triples G D) (dx : D x) (xy : G.Adj x y)
    (xz : G.Adj x z) (yz : G.Adj y z) (dy : D y) (dz : D z) (xk : G.Adj x k)
    (yk : G.Adj y k) (nk : k ≠ z) : ¬ D k := by
  intro dk
  obtain ⟨u,v,_,f⟩ := h _ dx
  have := (f y).mp ⟨xy,dy⟩
  have := (f z).mp ⟨xz,dz⟩
  have := (f k).mp ⟨xk,dk⟩
  have := yz.ne
  have := yk.ne
  grind

section Five
variable [G.LocallyFinite]

private theorem spare (deg : G.degree x = 5) (y z j k : V) :
    ∃ a, G.Adj x a ∧ a ≠ y ∧ a ≠ z ∧ a ≠ j ∧ a ≠ k := by
  classical
  by_contra! h
  have sub : G.neighborFinset x ⊆ {y,z,j,k} := by
    intro w hw
    have := h w ((mem_neighborFinset G x w).mp hw)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have bound : ({y,z,j,k} : Finset V).card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))))
  have bad := (Finset.card_le_card sub).trans bound
  simp [deg] at bad

private theorem no_four (deg : G.degree x = 5) (h : Link G x)
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z)
    (xk : G.Adj x k) (yk : G.Adj y k) (zk : G.Adj z k) : False := by
  classical
  obtain ⟨a,xa,ay,az,ak,_⟩ := spare deg y z k k
  obtain ⟨b,c,bc,f⟩ := h xa
  have outside (w) (m : G.Adj x w ∧ G.Adj a w) : w ≠ y ∧ w ≠ z ∧ w ≠ k ∧ w ≠ a := by
    refine ⟨?_,?_,?_,m.2.ne.symm⟩
    · rintro rfl
      exact (h.two xy xz yz xk yk zk.ne xa m.2.symm).elim az ak
    · rintro rfl
      exact (h.two xz xy yz.symm xk zk yk.ne xa m.2.symm).elim ay ak
    · rintro rfl
      exact (h.two xk xy yk.symm xz zk.symm yz.ne xa m.2.symm).elim ay az
  have mb := (f b).mpr (.inl rfl)
  have mc := (f c).mpr (.inr rfl)
  obtain ⟨by',bz,bk,ba⟩ := outside b mb
  obtain ⟨cy,cz,ck,ca⟩ := outside c mc
  have sub : ({b,c,a,y,z,k} : Finset V) ⊆ G.neighborFinset x := by
    intro w hw
    rw [mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    grind
  have bad := Finset.card_le_card sub
  simp [bc,by',bz,bk,ba,cy,cz,ck,ca,ay,az,ak,yz.ne,yk.ne,zk.ne,deg] at bad

private theorem corner (deg : G.degree x = 5) (h : Link G x)
    (dx : D x) (dy : D y) (dz : D z) (tr : Triples G D)
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z)
    (p : Other G x y z k) (q : Other G x z y j) :
    ∃ a, Corner G D x y z a j k := by
  classical
  obtain ⟨a,xa,ay,az,aj,ak⟩ := spare deg y z j k
  obtain ⟨kz,xk,yk,fb⟩ := p
  obtain ⟨jy,xj,zj,fc⟩ := q
  have jk : j ≠ k := fun e => no_four deg h xy xz yz xk yk (e ▸ zj)
  have rim : ({a,j,k,y,z} : Finset V) = G.neighborFinset x := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      rw [mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      grind
    simp [deg,aj,ak,ay,az,jk,jy,zj.ne.symm,yk.ne.symm,kz,yz.ne]
  have gap : ¬ G.Adj j k := by
    intro g
    obtain ⟨u,v,_,f⟩ := h xa
    have ⟨xu,au⟩ := (f u).mpr (.inl rfl)
    have mem : u ∈ ({a,j,k,y,z} : Finset V) := rim.symm ▸ (mem_neighborFinset G x u).mpr xu
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact au.ne rfl
    · exact (h.two xj xz zj.symm xk g kz.symm xa au.symm).elim az ak
    · exact (h.two xk xy yk.symm xj g.symm jy.symm xa au.symm).elim ay aj
    · exact (fb _ xa au.symm).elim az ak
    exact (fc _ xa au.symm).elim ay aj
  have da : ¬ D a := by
    intro d
    obtain ⟨u,v,_,eq⟩ := tr x dx
    have := (eq a).mp ⟨xa,d⟩
    have := (eq y).mp ⟨xy,dy⟩
    have := (eq z).mp ⟨xz,dz⟩
    have := yz.ne
    grind
  refine ⟨a,dx,da,tr.two dx xz xy yz.symm dz dy xj zj jy,
    tr.two dx xy xz yz dy dz xk yk kz,?_,fun ya => (fb _ xa ya).elim az ak,
    fun za => (fc _ xa za).elim ay aj,gap⟩
  intro w
  rw [← mem_neighborFinset,← rim]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem packed_of_triples (deg : ∀ x, D x → G.degree x = 5)
    (link : ∀ x, D x → Link G x) (tr : Triples G D) : Packed G D := by
  intro x dx
  obtain ⟨y,z,yz,n⟩ := tr x dx
  obtain ⟨xy,dy⟩ := (n y).mpr (.inl rfl)
  obtain ⟨xz,dz⟩ := (n z).mpr (.inr rfl)
  obtain ⟨k,p⟩ := (link x dx).opposite xy xz yz
  obtain ⟨j,q⟩ := (link x dx).opposite xz xy yz.symm
  obtain ⟨i,r⟩ := (link y dy).opposite yz xy.symm xz.symm
  obtain ⟨a,ha⟩ := corner (deg _ dx) (link _ dx) dx dy dz tr xy xz yz p q
  obtain ⟨b,hb⟩ := corner (deg _ dy) (link _ dy) dy dz dx tr yz xy.symm xz.symm r p.rev
  obtain ⟨c,hc⟩ := corner (deg _ dz) (link _ dz) dz dx dy tr xz.symm yz.symm xy q.rev r.rev
  exact ⟨y,z,a,b,c,i,j,k,ha,hb,hc⟩
end Five

/-- Seen from x, the neighbour with no common marked neighbour borders
a different marked pair. -/
def Reaches (G : SimpleGraph V) (D : V → Prop) (x : V) :=
  ∃ a, G.Adj x a ∧ ¬ D a ∧ ¬ Cross G D x a ∧ Fork G D a

theorem Tile.reaches (h : Tile G D x y z a b c i j k) : Reaches G D x ↔ Fork G D a := by
  constructor
  · rintro ⟨w,xw,wn,hc,wf⟩
    obtain ⟨_,j0,k0⟩ := h.edges
    have one : tick G D x w = 1 := ite_eq_right hc
    rcases (h.first.rim _).mp xw with e|e|e|e|e
    · exact (wn (e ▸ h.second.inside)).elim
    · exact (wn (e ▸ h.third.inside)).elim
    · exact e ▸ wf
    · simp [e,j0] at one
    simp [e,k0] at one
  exact fun f => ⟨_,h.first.adj.2.2.1,h.first.one,
    fun e => zero_ne_one (α := F2) ((ite_eq_left e).symm.trans h.first.single),f⟩

def VariedTriples (G : SimpleGraph V) (D : V → Prop) :=
  ∀ ⦃x y z⦄, D x → D y → D z → G.Adj x y → G.Adj y z → G.Adj z x →
    Varied (Reaches G D) x y z

theorem VariedTriples.mixed (m : VariedTriples G D) : Mixed G D := by
  intro x y z a b c i j k h
  have t := m h.first.inside h.second.inside h.third.inside
    h.first.adj.1 h.second.adj.1 h.third.adj.1
  simpa only [Varied,h.reaches,h.next.reaches,h.next.next.reaches] using t

theorem of_triples [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (rotation : SimpleGraphDartRotation.Data G)
    (sphere : SphericalSixStarSupply.Sphere G rotation)
    (deg : ∀ x, D x → G.degree x = 5) (link : ∀ x, D x → Link G x)
    (tr : Triples G D) (cov : Covered G D) (m : VariedTriples G D) :
    G.Colorable 4 :=
  colourable rotation sphere (packed_of_triples deg link tr) cov m.mixed

end
end FourColor.HexTurn
