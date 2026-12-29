import MettapediaFourColor.LocalPortFiveDensity

/-!
# A simultaneous bound on all unfilled spokes

Every hole costs two potential changes at each of its five neighbours.
An even-degree vertex has at least one additional edge of slack, and
the isolated holes themselves contribute two each.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s : Finset W} {h : W} {p q : W → Ink}

def holesAt (G : SimpleGraph W) (t : Finset W) (x : W) := (t.filter (G.Adj x)).card

variable [G.LocallyFinite] [DecidableEq W]

omit [G.LocallyFinite] in
theorem rim_count {n} [NeZero n] {l : Fin n → W} (r : RimAt R h l) :
    (onRim l t).card = holesAt G t h := by
  refine Finset.card_bij (fun i _ => l i) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2,r.spoke i⟩
  · exact fun _ _ _ _ a => r.dist a
  intro v hv
  obtain ⟨e,a⟩ := Finset.mem_filter.mp hv
  obtain ⟨i,rfl⟩ := r.covers a
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩,rfl⟩

theorem limit [Finite W] (d : Triple.Atlas R) (five : ∀ x ∈ t, G.degree x = 5)
    (sep : ∀ x ∈ t, ∀ y ∈ t, ¬G.Adj x y)
    (ok : Vertex.Proper (erase G (· ∈ t)) p) (dead : ¬Fill G t p) (h : W) :
    2 * holesAt G t h + 3 ≤ G.degree h := by
  have b := d.geo.minimum_degree h
  have pos : 0 < G.degree h := by omega
  let : NeZero (G.degree h) := ⟨pos.ne'⟩
  obtain ⟨x,e⟩ := (G.degree_pos_iff_exists_adj h).mp pos
  obtain ⟨l,r,_⟩ := RimAt.around d.geo (k := G.degree h) rfl e
  rw [← rim_count r]
  exact density d r five sep ok dead (by omega)

theorem Best.limit [Finite W] (b : Best G s p t q) (d : Triple.Atlas R)
    (five : ∀ x ∈ s, G.degree x = 5) (sep : ∀ x ∈ s, ∀ y ∈ s, ¬G.Adj x y) (h : W) :
    2 * holesAt G t h + 3 ≤ G.degree h :=
  Pentads.limit d (fun x hx => five x (b.sub hx))
    (fun x hx y hy => sep x (b.sub hx) y (b.sub hy)) b.ok b.stop h

theorem Best.separated_low [Finite W] (b : Best G s p t q) (d : Triple.Atlas R)
    (five : ∀ x ∈ s, G.degree x = 5) (sep : ∀ x ∈ s, ∀ y ∈ s, ¬G.Adj x y)
    {x y : W} (hx : x ∈ t) (hy : y ∈ t) (e : G.Adj h x) (f : G.Adj h y)
    (low : G.degree h ≤ 6) : x = y := by
  have l := b.limit d five sep h
  have bd : holesAt G t h ≤ 1 := by omega
  exact Finset.card_le_one.mp bd x (Finset.mem_filter.mpr ⟨hx,e⟩) y (Finset.mem_filter.mpr ⟨hy,f⟩)

variable [Fintype W]

omit [DecidableEq W] in
theorem incidence (five : ∀ x ∈ t, G.degree x = 5) : (∑ h, holesAt G t h) = 5 * t.card := by
  have total (x) (hx : x ∈ t) : (∑ h, if G.Adj h x then 1 else 0 : ℕ) = 5 := by
    have e : Finset.univ.filter (fun h => G.Adj h x) = G.neighborFinset x := by
      ext h
      rw [Finset.mem_filter,mem_neighborFinset]
      simp only [Finset.mem_univ,true_and,adj_comm]
    rw [← Finset.sum_filter,e,Finset.sum_const,smul_eq_mul,mul_one,
      card_neighborFinset_eq_degree,five x hx]
  have atHub (h : W) : holesAt G t h = ∑ x ∈ t, if G.Adj h x then 1 else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    rfl
  simp_rw [atHub]
  rw [Finset.sum_comm,Finset.sum_congr rfl total,Finset.sum_const,smul_eq_mul,mul_comm]

def evenSites (G : SimpleGraph W) [G.LocallyFinite] :=
  Finset.univ.filter fun x => G.degree x % 2 = 0

theorem Best.global (b : Best G s p t q) (d : Triple.Atlas R)
    (five : ∀ x ∈ s, G.degree x = 5) (sep : ∀ x ∈ s, ∀ y ∈ s, ¬G.Adj x y)
    (euler : (∑ x, G.degree x) + 12 = 6 * Fintype.card W) :
    12 * (t.card + 1) + (evenSites G).card ≤ 3 * Fintype.card W := by
  have step (x : W) (_ : x ∈ Finset.univ) : 2 * holesAt G t x + 3 +
      (if G.degree x % 2 = 0 then 1 else 0) + (if x ∈ t then 2 else 0) ≤ G.degree x := by
    by_cases m : x ∈ t
    · have off : t.filter (G.Adj x) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y my
        obtain ⟨hy,e⟩ := Finset.mem_filter.mp my
        exact sep _ (b.sub m) _ (b.sub hy) e
      simp [holesAt,off,m,five x (b.sub m)]
    have := b.limit d five sep x
    rw [ite_eq_right m]
    split <;> omega
  have sum := Finset.sum_le_sum step
  have inn : Finset.univ.filter (· ∈ t) = t := by ext; simp
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,incidence (t := t) (fun x hx => five x (b.sub hx)),
    ← Finset.sum_filter,← Finset.sum_filter,inn] at sum
  simp only [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ] at sum
  unfold evenSites
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
