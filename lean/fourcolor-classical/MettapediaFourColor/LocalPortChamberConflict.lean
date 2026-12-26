import MettapediaFourColor.LocalPortChamberReturn

/-!
# An interior point on two competing connections

The two witnesses can agree at every boundary corner. Even then
the first chain from 0 to 2 has to meet the second chain from 1
to 3 strictly off the boundary. Their binary layers differ there.
The separation argument works for arbitrary connected subgraphs.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Six (signature PairAt cuts cuts_valid fixed_pair)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p : W → Ink} {z : Fin 6 → W} {w : Word 6}
  {S : Finset (W → Ink)}


open Crown (ink)

private theorem constant {A : SimpleGraph W} {x y : W} {f : W → F2}
    (path : A.Reachable x y)
    (flat : ∀ i j, A.Reachable x i → A.Adj i j → f i = f j) : f x = f y := by
  rw [reachable_iff_reflTransGen] at path
  induction path with
  | refl => rfl
  | tail h e ih => exact ih.trans (flat _ _ (by rw [reachable_iff_reflTransGen]; exact h) e)

theorem intersect (disk : Divides H z) {A B : SimpleGraph W} (a : A ≤ H) (b : B ≤ H)
    (one : A.Reachable (z 0) (z 2)) (two : B.Reachable (z 1) (z 3)) :
    ∃ x, A.Reachable (z 0) x ∧ B.Reachable (z 1) x := by
  classical
  by_contra! no
  let c (x : W) : Ink := if A.Reachable (z 0) x then 0 else ink 1
  have off (x) (r : B.Reachable (z 1) x) : c x = ink 1 :=
    ite_eq_right (fun h => no x h r)
  have on (x) (r : A.Reachable (z 0) x) : c x = 0 := ite_eq_left r
  have turn : Turn (c ∘ z) (ink 2) 0 := by
    change bit (ink 2) (c (z 0)) ≠ bit (ink 2) (c (z 1))
    rw [on _ .rfl,off _ .rfl]
    decide +kernel
  obtain ⟨j,ne,_,f,flat,read⟩ := disk c _ _ turn
  have u : f (z 0) = f (z 2) := by
    apply constant one
    exact fun _ _ r e => flat (a e) (by rw [on _ r,on _ (r.trans e.reachable)])
  have v : f (z 1) = f (z 3) := by
    apply constant two
    exact fun _ _ r e => flat (b e) (by rw [off _ r,off _ (r.trans e.reachable)])
  have bad : ∀ j : Fin 6, j ≠ 0 → (between 0 j 0 ↔ between 0 j 2) →
      ¬ (between 0 j 1 ↔ between 0 j 3) := by decide
  exact bad j ne (by rw [← read,← read,u]) (by rw [← read,← read,v])

def pivot (H : SimpleGraph W) (z : Fin 6 → W) (q r : W → Ink) (x : W) :=
  x ∉ Set.range z ∧ bit (ink 2) (q x) ≠ bit (ink 2) (r x) ∧
  (Vertex.chains H q (ink 2)).Reachable (z 0) x ∧
  (Vertex.chains H r (ink 2)).Reachable (z 1) x

theorem point {q r : W → Ink} (disk : PlanarCuts H z) (ok : Vertex.Proper H q)
    (ok' : Vertex.Proper H r) (s : q ∘ z = meet) (t : r ∘ z = meet)
    (one : PlanarCuts.Pair H q (ink 2) z 1 0) (two : PlanarCuts.Pair H r (ink 2) z 1 2) :
    ∃ x, pivot H z q r x := by
  have nz : ink 2 ≠ 0 := by decide +kernel
  have left := (disk.strands ok nz one.1 one.2).2.symm
  have right := (disk.strands ok' nz two.1 two.2).1
  obtain ⟨x,a,b⟩ := intersect disk.divides (A := Vertex.chains H q (ink 2))
    (B := Vertex.chains H r (ink 2)) (fun _ _ h => h.1) (fun _ _ h => h.1) left right
  have eq {p : W → Ink} {i j : W} (path : (Vertex.chains H p (ink 2)).Reachable i j) :
      bit (ink 2) (p j) = bit (ink 2) (p i) := by
    rcases Vertex.two_colours path with e|e
    · rw [e]
    rw [e,same_bit]
  have ne : bit (ink 2) (q x) ≠ bit (ink 2) (r x) := by
    rw [eq a,eq b,show q (z 0) = meet 0 from congrFun s 0,
      show r (z 1) = meet 1 from congrFun t 1]
    decide +kernel
  refine ⟨x,?_,ne,a,b⟩
  rintro ⟨i,rfl⟩
  exact ne (congrArg (bit (ink 2)) (congrFun (s.trans t.symm) i))

def exchange (H : SimpleGraph W) (z : Fin 6 → W) (p q r : W → Ink) :=
  Vertex.Route H p q ∧ Vertex.Route H p r ∧ q ∘ z = meet ∧ r ∘ z = meet ∧
  PlanarCuts.Pair H q (ink 2) z 1 0 ∧ PlanarCuts.Pair H r (ink 2) z 1 2 ∧
  ¬PlanarCuts.sweep H (ink 2) q r ∧ ∃ x, pivot H z q r x

theorem conflict [Finite W] (disk : PlanarCuts H z) (ok : Vertex.Proper H p)
    (no : Trapped H z p) : ∃ q r, exchange H z p q r := by
  obtain ⟨q,hq,s,one⟩ := arrive disk ok no false
  obtain ⟨r,hr,t,two⟩ := arrive disk ok no true
  have cq := Vertex.route_proper ok hq
  exact ⟨q,r,hq,hr,s,t,one,two,different disk cq one two,
    point disk cq (Vertex.route_proper ok hr) s t one two⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber
