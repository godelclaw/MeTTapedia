import ZeroAlternatives

/-!
# An unpaired wide face would add two odd numbers to an odd number

At two active sites of such a face, the other low words would have to
be singletons. Force the remaining two words to vanish simultaneously
by choosing signs at the two remaining sites. On the other three
corners of this square, the two singleton values add.
-/

namespace SignedFaces.Cube

open Finset Incidence Five

variable {S : Row} {a : Z → ℚ} {i j k l : I} {x y z u v : Z}

theorem odd_sum {b c : ℚ} (p : OddVal b) (q : OddVal c) : ¬ OddVal (b+c) := by
  rcases p with rfl|rfl|rfl|rfl <;> rcases q with rfl|rfl|rfl|rfl <;> norm_num [OddVal]

theorem fourth (i j k : I) : ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  have v : ({i,j,k} : Sites).card < (univ : Sites).card := by
    have := card_insert_le i ({j,k} : Sites)
    have := card_insert_le j ({k} : Sites)
    rw [card_univ,Fintype.card_fin]
    have := card_singleton k
    omega
  obtain ⟨l,_,m⟩ := exists_mem_notMem_of_card_lt_card v
  exact ⟨l,by simpa using m⟩

theorem single_x (m : x ∈ Live S i) (f : supp x = {i}) (X : Point 4) :
    value x X = if X i = readAt x i then 2 else 0 := by
  split_ifs with e
  · have g : wt x = 1 := show (supp x).card = 1 by rw [f,card_singleton]
    rw [value_match (z := x) (x := X) (by simpa [f] using e),g,pow_one]
  exact avoid _ _ (mem_live.mp m).2 e

theorem two_kills (d : i ≠ j) (ki : k ≠ i) (kj : k ≠ j)
    (li : l ≠ i) (lj : l ≠ j) (lk : l ≠ k)
    (zi : z i ≠ 1) (zj : z j ≠ 1) (ul : u l ≠ 1) (vk : v k ≠ 1)
    (mx : x ∈ Live S i) (sx : supp x = {i}) (xn : readAt z i ≠ readAt x i)
    (my : y ∈ Live S j) (sy : supp y = {j}) (yn : readAt z j ≠ readAt y j)
    (T : lower S = {z,x,y,u,v}) :
    ∃ P Q R, low S a P + low S a Q = low S a R := by
  let F (b c : Bool) : Point 4 := fun r =>
    if r = i then b else if r = j then c else if r = k then !readAt v r else !readAt u r
  let P := F (readAt x i) (readAt z j)
  let Q := F (readAt z i) (readAt y j)
  let R := F (readAt x i) (readAt y j)
  have cut (b c : Bool) : value u (F b c) = 0 ∧ value v (F b c) = 0 := by
    exact ⟨avoid _ _ ul (by simp [F,li,lj,lk]),avoid _ _ vk (by simp [F,ki,kj])⟩
  have p : value z P = 0 := avoid _ _ zi (by simpa [P,F] using xn.symm)
  have q : value z Q = 0 := avoid _ _ zj (by simpa [Q,F,d.symm] using yn.symm)
  have r : value z R = 0 := avoid _ _ zi (by simpa [R,F] using xn.symm)
  refine ⟨P,Q,R,?_⟩
  unfold low eval
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t m
  rw [T] at m
  simp only [mem_insert,mem_singleton] at m
  rcases m with e|e|e|e|e <;> subst t <;> simp only [id_eq]
  · simp [p,q,r]
  · simp [single_x mx sx,P,Q,R,F,xn]
  · simp [single_x my sy,P,Q,R,F,yn,d.symm]
  · simp [P,Q,R,(cut _ _).1]
  simp [P,Q,R,(cut _ _).2]

variable (h : Zero S a)
include h

theorem Zero.no_fork (m : z ∈ Live S i) (n : z ∈ Live S j) (d : i ≠ j)
    (mx : x ∈ Live S i) (zx : z ≠ x) (sx : supp x = {i})
    (my : y ∈ Live S j) (zy : z ≠ y) (sy : supp y = {j}) : False := by
  obtain ⟨hz,zi⟩ := mem_live.mp m
  have zj := (mem_live.mp n).2
  obtain ⟨hx,xi⟩ := mem_live.mp mx
  obtain ⟨hy,yj⟩ := mem_live.mp my
  obtain ⟨k,zk⟩ := vanished (mem_filter.mp hz).2
  have ki : k ≠ i := fun e => zi (e ▸ zk)
  have kj : k ≠ j := fun e => zj (e ▸ zk)
  obtain ⟨l,li,lj,lk⟩ := fourth i j k
  obtain ⟨u,mu,pu⟩ := h.cover (fun r => !readAt z r) l
  obtain ⟨hu,ul⟩ := mem_live.mp mu
  have zu : z ≠ u := fun e => bool_opp (readAt z i) (by subst u; exact pu i li.symm zi)
  have xu : x ≠ u := fun e => ul (e ▸ off_one sx li)
  have yu : y ≠ u := fun e => ul (e ▸ off_one sy lj)
  obtain ⟨v,mv,pv⟩ := h.cover (fun r => !readAt u r) k
  obtain ⟨hv,vk⟩ := mem_live.mp mv
  have uv : u ≠ v := fun e => bool_opp (readAt u l) (by subst v; exact pv l lk ul)
  have xv : x ≠ v := fun e => vk (e ▸ off_one sx ki)
  have yv : y ≠ v := fun e => vk (e ▸ off_one sy kj)
  have zv : z ≠ v := fun e => vk (e ▸ zk)
  have xy : x ≠ y := fun e => yj (e ▸ off_one sx d.symm)
  have T : lower S = {z,x,y,u,v} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset hz (insert_subset hx (insert_subset hy (insert_subset hu
        (singleton_subset_iff.mpr hv))))
    rw [h.five]
    simp [zx,zy,zu,zv,xy,xu,xv,yu,yv,uv]
  obtain ⟨P,Q,R,e⟩ := two_kills (a := a) d ki kj li lj lk zi zj ul vk mx sx
    (h.opposite_bit m mx zx) my sy (h.opposite_bit n my zy) T
  exact odd_sum (h.odd P) (h.odd Q) (e.symm ▸ h.odd R)

theorem Zero.mate (m : z ∈ Live S i) (n : z ∈ Live S j) (d : i ≠ j) :
    supp z = {i,j} ∧ ∃ y ∈ Live S i, z ≠ y ∧ supp y = {i,j} := by
  rcases h.alternative m d.symm (mem_live.mp n).2 with q|⟨x,mx,zx,sx⟩
  · exact q
  rcases h.alternative n d (mem_live.mp m).2 with ⟨q,y,my,e,r⟩|⟨y,my,e,r⟩
  · rw [show ({j,i} : Sites) = {i,j} by ext; simp [or_comm]] at q r
    exact ⟨q,y,mem_live.mpr ⟨(mem_live.mp my).1,(mem_supp y i).mp (by simp [r])⟩,e,r⟩
  exact (h.no_fork m n d mx zx sx my e r).elim

end SignedFaces.Cube
